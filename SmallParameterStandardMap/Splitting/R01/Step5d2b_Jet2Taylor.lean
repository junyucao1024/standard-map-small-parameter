module

public import SmallParameterStandardMap.Splitting.R01.Step5d2a_Jet2Algebra

@[expose] public section

/-!
# `R01` Stage 5d (Part 2b): `Jet2` Convolution & Taylor Theorems and `opB` Lifting

1. `Jet2Spec.conv_and_taylor`: uniform-in-`(a, b)` preservation of `Jet2Spec` under `opK K`, plus
   1st- and 2nd-order `StarValSpec` Taylor replacement remainders.
2. `opB_jet2_taylor`: lifting `Jet2Spec.conv_and_taylor` to `ZMod 3`-indexed `opB` triples (`projP`
   0th moment, `skewQ eps` 1st moment).
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. `Jet2Spec` convolution and 1st/2nd-order multiplier Taylor theorems -/

theorem Jet2Spec.conv_and_taylor {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Jc : ℝ, 0 ≤ C_Jc ∧ ∀ {a b R_u C : ℝ} {p q : ℂ} {f f' f'' : UJet → ℂ → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 →
      Jet2Spec a b R_u d C p q f f' f'' →
      let m₀ : ℂ := ∫ τ : ℝ, K τ
      let m₁ : ℂ := -(∫ τ : ℝ, (τ : ℂ) * K τ)
      Jet2Spec a b R_u d (C_Jc * C) (m₀ * p) (m₀ * q)
        (fun U t => opK K (f U) t) (fun U t => opK K (f' U) t) (fun U t => opK K (f'' U) t) ∧
      StarValSpec a b R_u (d + 1) (C_Jc * C) (fun U t => opK K (f U) t - m₀ * f U t) ∧
      StarValSpec a b R_u (d + 2) (C_Jc * C) (fun U t => opK K (f' U) t - m₀ * f' U t) ∧
      StarValSpec a b R_u (d + 2) (C_Jc * C) (fun U t => opK K (f U) t - m₀ * f U t - m₁ * f' U t) := by
  obtain ⟨C_v, hCv, hKv⟩ := conv_strip_val_bound hK hd
  obtain ⟨C_e, hCe, hKe⟩ := conv_strip_endpoint_tail hK hd
  obtain ⟨C_s1, hCs1, hKs1⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 1)
  obtain ⟨C_s2, hCs2, hKs2⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 2)
  obtain ⟨C_d0, hCd0, hKd0⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 4 / 3)
  obtain ⟨C_d1, hCd1, hKd1⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 7 / 3)
  obtain ⟨C_d2, hCd2, hKd2⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 10 / 3)
  obtain ⟨C_t1a, hCt1a, hKt1a⟩ := conv_strip_taylor1_bound hK hd
  obtain ⟨C_t1b, hCt1b, hKt1b⟩ := conv_strip_taylor1_bound hK (by linarith : 0 ≤ d + 4 / 3)
  obtain ⟨C_t1c, hCt1c, hKt1c⟩ := conv_strip_taylor1_bound hK (by linarith : 0 ≤ d + 1)
  obtain ⟨C_t1d, hCt1d, hKt1d⟩ := conv_strip_taylor1_bound hK (by linarith : 0 ≤ d + 7 / 3)
  obtain ⟨C_t2a, hCt2a, hKt2a⟩ := conv_strip_taylor2_bound hK hd
  obtain ⟨C_t2b, hCt2b, hKt2b⟩ := conv_strip_taylor2_bound hK (by linarith : 0 ≤ d + 4 / 3)
  let C_m0 : ℝ := ∫ τ : ℝ, ‖K τ‖
  have hCm0 : 0 ≤ C_m0 := integral_nonneg fun _ => norm_nonneg _
  let C_Jc : ℝ := C_m0 + C_v + C_e + C_s1 + C_s2 + C_d0 + C_d1 + C_d2 +
    C_t1a + C_t1b + C_t1c + C_t1d + C_t2a + C_t2b
  refine ⟨C_Jc, by positivity, ?_⟩
  intro a b R_u C p q f f' f'' ha ha1 hb hab hf m₀ m₁
  have hC := hf.hC
  have hKn : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
  have hK_int : Integrable K volume :=
    hKn.mono' hK.1.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
  have hK1_int : Integrable (fun τ : ℝ => (τ : ℂ) * K τ) volume := by
    refine (integrable_rapidKernel_mul_rpow hK zero_le_one).mono'
      ((Complex.continuous_ofReal.mul hK.1).aestronglyMeasurable) (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg τ]) (norm_nonneg _)
  have hbd_unif : ∀ {U}, MemUBall a b R_u U → ∀ z ∈ stripS a b,
      ‖f U z‖ ≤ C ∧ ‖f' U z‖ ≤ C ∧ ‖f'' U z‖ ≤ C := fun hU z hz => by
    have hr1 : 1 ≤ rhoS a z := hb.trans (b_le_rhoS ha hab hz)
    have ht1 := tailL_le_one ha.le z; have ht_nn := (tailL_pos ha.le z).le
    obtain ⟨v0, v1, v2⟩ := hf.val hU z hz
    refine ⟨v0.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hC).trans_eq (by rw [Real.one_rpow, mul_one])),
      v1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (by linarith)) hC) ht1 ht_nn (by positivity)).trans_eq (by rw [Real.one_rpow]; ring)),
      v2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (by linarith)) hC) ht1 ht_nn (by positivity)).trans_eq (by rw [Real.one_rpow]; ring))⟩
  have hint_g : ∀ {g : ℂ → ℂ} {t : ℂ}, ContinuousOn g (stripS a b) →
      (∀ z ∈ stripS a b, ‖g z‖ ≤ C) → t ∈ stripS a b →
      Integrable (fun τ : ℝ => K τ * g (t - (τ : ℂ))) volume := fun hgc hgb ht =>
    (hKn.const_mul C).mono'
      ((hK.1.mul (hgc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
      (Eventually.of_forall fun τ => by
        rw [norm_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hgb _ (sub_real_mem_stripS ht τ)) (norm_nonneg _))
  have hint_diff : ∀ {g₁ g₂ : ℂ → ℂ} {t : ℂ}, ContinuousOn g₁ (stripS a b) → ContinuousOn g₂ (stripS a b) →
      (∀ z ∈ stripS a b, ‖g₁ z‖ ≤ C) → (∀ z ∈ stripS a b, ‖g₂ z‖ ≤ C) → t ∈ stripS a b →
      opK K g₁ t - opK K g₂ t = opK K (fun z => g₁ z - g₂ z) t := fun hc1 hc2 hb1 hb2 ht => by
    unfold opK; rw [← integral_sub (hint_g hc1 hb1 ht) (hint_g hc2 hb2 ht)]
    exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
  have scale_le : ∀ (c : ℝ) {e : ℝ} {t : ℂ}, c ≤ C_Jc → t ∈ stripS a b →
      (c * C) * (rhoS a t) ^ e * tailL a t ≤ (C_Jc * C) * (rhoS a t) ^ e * tailL a t := fun c {_ _} hle ht =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC)
        (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _))
      (tailL_pos ha.le _).le
  have scale_var_le : ∀ (c : ℝ) {M e : ℝ} {t : ℂ}, c ≤ C_Jc → 0 ≤ M → t ∈ stripS a b →
      (c * (C * M)) * (rhoS a t) ^ e * tailL a t ≤ ((C_Jc * C) * M) * (rhoS a t) ^ e * tailL a t :=
    fun c {_ _ _} hle hM ht =>
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (mul_nonneg hC hM))
          (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _))
        (tailL_pos ha.le _).le).trans_eq (by ring)
  have hconv_jet : Jet2Spec a b R_u d (C_Jc * C) (m₀ * p) (m₀ * q)
      (fun U t => opK K (f U) t) (fun U t => opK K (f' U) t) (fun U t => opK K (f'' U) t) := by
    have hm₀_b : ‖m₀ * p‖ ≤ (C_Jc * C) * a ^ d ∧ ‖m₀ * q‖ ≤ (C_Jc * C) * a ^ d := by
      have hm₀_le : ‖m₀‖ ≤ C_m0 := norm_integral_le_integral_norm K
      have hCm0_le : C_m0 ≤ C_Jc := by dsimp [C_Jc]; linarith
      exact ⟨by rw [norm_mul]; exact ((mul_le_mul hm₀_le hf.end_pos (norm_nonneg _) hCm0).trans
        (mul_le_mul_of_nonneg_right hCm0_le (by positivity))).trans_eq (by ring),
        by rw [norm_mul]; exact ((mul_le_mul hm₀_le hf.end_neg (norm_nonneg _) hCm0).trans
          (mul_le_mul_of_nonneg_right hCm0_le (by positivity))).trans_eq (by ring)⟩
    refine ⟨by positivity, hm₀_b.1, hm₀_b.2, fun {U} hU => ?_, fun {U} hU z hz => ?_,
      fun {U} hU t ht => ?_, fun {U} hU t ht hat => ?_, fun {U} hU t ht hat => ?_,
      fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
    · refine ⟨(conv_strip_cont_diff hK ha hab hC (hf.cont hU).1
          (fun z hz => (hf.deriv hU z hz).1.differentiableAt.differentiableWithinAt)
          fun z hz => (hbd_unif hU z hz).1).1,
        (conv_strip_cont_diff hK ha hab hC (hf.cont hU).2.1
          (fun z hz => (hf.deriv hU z hz).2.differentiableAt.differentiableWithinAt)
          fun z hz => (hbd_unif hU z hz).2.1).1, ?_⟩
      intro t₀ ht₀; rw [ContinuousWithinAt]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun τ => C * ‖K τ‖)
        ?_ ?_ (hKn.const_mul C) ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hK.1.mul ((hf.cont hU).2.2.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hbd_unif hU _ (sub_real_mem_stripS ht τ)).2.2 (norm_nonneg _)
      · refine Eventually.of_forall fun τ => ?_
        have hsh : Continuous (fun t : ℂ => t - (τ : ℂ)) := continuous_id.sub continuous_const
        exact (((hf.cont hU).2.2 _ (sub_real_mem_stripS ht₀ τ)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hsh.tendsto t₀ |>.mono_left nhdsWithin_le_nhds)
            (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => sub_real_mem_stripS ht τ))).const_mul (K τ)
    · exact ⟨conv_strip_hasDerivAt hK ha hab (hf.cont hU).1 (hf.cont hU).2.1
          (fun w hw => (hf.deriv hU w hw).1) (fun w hw => (hbd_unif hU w hw).1)
          (fun w hw => (hbd_unif hU w hw).2.1) hz,
        conv_strip_hasDerivAt hK ha hab (hf.cont hU).2.1 (hf.cont hU).2.2
          (fun w hw => (hf.deriv hU w hw).2) (fun w hw => (hbd_unif hU w hw).2.1)
          (fun w hw => (hbd_unif hU w hw).2.2) hz⟩
    · have hr_pos := rhoS_pos ha hb hab ht
      have hCv_le : C_v ≤ C_Jc := by dsimp [C_Jc]; linarith
      refine ⟨(hKv ha hb hab hC ht fun u hu => (hf.val hU u hu).1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCv_le hC)
            (Real.rpow_nonneg hr_pos.le _)),
        (hKs1 ha ha1 hb hab hC ht fun u hu => (hf.val hU u hu).2.1).trans
          (scale_le C_s1 (by dsimp [C_Jc]; linarith) ht),
        (hKs2 ha ha1 hb hab hC ht fun u hu => (hf.val hU u hu).2.2).trans
          (scale_le C_s2 (by dsimp [C_Jc]; linarith) ht)⟩
    · have he := hKe ha ha1 hb hab hC (hf.cont hU).1 (fun z hz => (hf.val hU z hz).1)
        hf.end_pos hf.end_neg (hf.tail_p hU) (hf.tail_n hU)
      have hCe_le : C_e ≤ C_Jc := by dsimp [C_Jc]; linarith
      exact (he.2.2.1 t ht hat).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe_le hC)
            (Real.rpow_nonneg ha.le d))
          (tailL_pos ha.le t).le)
    · have he := hKe ha ha1 hb hab hC (hf.cont hU).1 (fun z hz => (hf.val hU z hz).1)
        hf.end_pos hf.end_neg (hf.tail_p hU) (hf.tail_n hU)
      have hCe_le : C_e ≤ C_Jc := by dsimp [C_Jc]; linarith
      exact (he.2.2.2 t ht hat).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe_le hC)
            (Real.rpow_nonneg ha.le d))
          (tailL_pos ha.le t).le)
    · have hCM : 0 ≤ C * M := mul_nonneg hC hM
      rw [hint_diff (hf.cont hU₁).1 (hf.cont hU₂).1 (fun z hz => (hbd_unif hU₁ z hz).1)
          (fun z hz => (hbd_unif hU₂ z hz).1) ht,
        hint_diff (hf.cont hU₁).2.1 (hf.cont hU₂).2.1 (fun z hz => (hbd_unif hU₁ z hz).2.1)
          (fun z hz => (hbd_unif hU₂ z hz).2.1) ht,
        hint_diff (hf.cont hU₁).2.2 (hf.cont hU₂).2.2 (fun z hz => (hbd_unif hU₁ z hz).2.2)
          (fun z hz => (hbd_unif hU₂ z hz).2.2) ht]
      exact ⟨(hKd0 ha ha1 hb hab hCM ht fun u hu => (hf.var hU₁ hU₂ hM hD u hu).1).trans
          (scale_var_le C_d0 (by dsimp [C_Jc]; linarith) hM ht),
        (hKd1 ha ha1 hb hab hCM ht fun u hu => (hf.var hU₁ hU₂ hM hD u hu).2.1).trans
          (scale_var_le C_d1 (by dsimp [C_Jc]; linarith) hM ht),
        (hKd2 ha ha1 hb hab hCM ht fun u hu => (hf.var hU₁ hU₂ hM hD u hu).2.2).trans
          (scale_var_le C_d2 (by dsimp [C_Jc]; linarith) hM ht)⟩
  have htaylor1_gen : ∀ {d' C_a C_b : ℝ} {g g' : UJet → ℂ → ℂ},
      C_a ≤ C_Jc → C_b ≤ C_Jc →
      (∀ {C_1 : ℝ} {h h' : ℂ → ℂ} {t : ℂ}, 0 ≤ C_1 → t ∈ stripS a b →
        (∀ σ : ℝ, HasDerivAt (fun x : ℝ => h (t - (x : ℂ))) (-h' (t - (σ : ℂ))) σ) →
        (∀ u ∈ stripS a b, ‖h' u‖ ≤ C_1 * (rhoS a u) ^ (-(d' + 1)) * tailL a u) →
        ‖∫ τ : ℝ, K τ * (h (t - (τ : ℂ)) - h t)‖ ≤ (C_a * C_1) * (rhoS a t) ^ (-(d' + 1)) * tailL a t) →
      (∀ {C_1 : ℝ} {h h' : ℂ → ℂ} {t : ℂ}, 0 ≤ C_1 → t ∈ stripS a b →
        (∀ σ : ℝ, HasDerivAt (fun x : ℝ => h (t - (x : ℂ))) (-h' (t - (σ : ℂ))) σ) →
        (∀ u ∈ stripS a b, ‖h' u‖ ≤ C_1 * (rhoS a u) ^ (-(d' + 4 / 3 + 1)) * tailL a u) →
        ‖∫ τ : ℝ, K τ * (h (t - (τ : ℂ)) - h t)‖ ≤ (C_b * C_1) * (rhoS a t) ^ (-(d' + 4 / 3 + 1)) * tailL a t) →
      (∀ {U}, MemUBall a b R_u U → ContinuousOn (g U) (stripS a b) ∧ ContinuousOn (g' U) (stripS a b) ∧
        (∀ z ∈ openStripS a b, HasDerivAt (g U) (g' U z) z) ∧
        (∀ z ∈ stripS a b, ‖g U z‖ ≤ C) ∧
        (∀ u ∈ stripS a b, ‖g' U u‖ ≤ C * (rhoS a u) ^ (-(d' + 1)) * tailL a u)) →
      (∀ {U₁ U₂ M}, MemUBall a b R_u U₁ → MemUBall a b R_u U₂ → 0 ≤ M → HasDiffU a b M U₁ U₂ →
        ∀ u ∈ stripS a b, ‖g' U₁ u - g' U₂ u‖ ≤ (C * M) * (rhoS a u) ^ (-(d' + 4 / 3 + 1)) * tailL a u) →
      StarValSpec a b R_u (d' + 1) (C_Jc * C) (fun U t => opK K (g U) t - m₀ * g U t) := by
    intro d' C_a C_b g g' hCa hCb hKa hKb hg_all hg_var
    have hrho_c : ∀ s : ℝ, ContinuousOn (fun t => (rhoS a t) ^ s * tailL a t) (stripS a b) := fun s => by
      have hc1 : Continuous (rhoS a) :=
        continuous_const.min ((continuous_const.sub (continuous_abs.comp Complex.continuous_im)).add
          (continuous_abs.comp Complex.continuous_re))
      have hc2 : Continuous (tailL a) :=
        ((continuous_const.add (continuous_const.mul (continuous_abs.comp Complex.continuous_re))).pow 8).inv₀
          fun x => by dsimp; have : 0 ≤ a * |x.re| := mul_nonneg ha.le (abs_nonneg _); positivity
      have hc1' : ContinuousOn (fun t => (rhoS a t) ^ s) (stripS a b) := fun t ht =>
        (ContinuousAt.rpow_const hc1.continuousAt (Or.inl (rhoS_pos ha hb hab ht).ne')).continuousWithinAt
      exact hc1'.mul hc2.continuousOn
    refine ⟨by positivity,
      fun {U} hU => ((conv_strip_cont_diff hK ha hab hC (hg_all hU).1
        (fun z hz => ((hg_all hU).2.2.1 z hz).differentiableAt.differentiableWithinAt)
        (hg_all hU).2.2.2.1).1).sub (continuousOn_const.mul (hg_all hU).1),
      fun {U} hU => ((conv_strip_cont_diff hK ha hab hC (hg_all hU).1
        (fun z hz => ((hg_all hU).2.2.1 z hz).differentiableAt.differentiableWithinAt)
        (hg_all hU).2.2.2.1).2).sub
        (fun z hz => (((hg_all hU).2.2.1 z hz).const_mul m₀).differentiableAt.differentiableWithinAt),
      fun {U} hU => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD => ?_⟩
    · have hrc : ContinuousOn (fun t => ‖opK K (g U) t - m₀ * g U t‖) (stripS a b) :=
        continuous_norm.comp_continuousOn (((conv_strip_cont_diff hK ha hab hC (hg_all hU).1
          (fun z hz => ((hg_all hU).2.2.1 z hz).differentiableAt.differentiableWithinAt)
          (hg_all hU).2.2.2.1).1).sub (continuousOn_const.mul (hg_all hU).1))
      refine le_on_stripS_of_openStripS ha hab hrc
        (((continuousOn_const (c := C_Jc * C)).mul (hrho_c (-(d' + 1)))).congr fun t _ => by dsimp; ring)
        fun t ht_o => ?_
      have ht : t ∈ stripS a b := (openStripS_props ha hab).2.2.2.2 ht_o
      have heq : opK K (g U) t - m₀ * g U t = ∫ τ : ℝ, K τ * (g U (t - (τ : ℂ)) - g U t) := by
        unfold opK; dsimp [m₀]; rw [← integral_mul_const,
          ← integral_sub (hint_g (hg_all hU).1 (hg_all hU).2.2.2.1 ht) (hK_int.mul_const _)]
        exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
      rw [heq]
      have h1 := hKa hC ht (fun σ => (((hg_all hU).2.2.1 _ (by rw [mem_openStripS] at ht_o ⊢; simpa using ht_o)).scomp σ
        ((Complex.ofRealCLM.hasDerivAt (x := σ)).const_sub t)).congr_deriv (by simp [smul_eq_mul]))
        (hg_all hU).2.2.2.2
      exact h1.trans (scale_le C_a hCa ht)
    · have hrc1 := ((conv_strip_cont_diff hK ha hab hC (hg_all hU₁).1
        (fun z hz => ((hg_all hU₁).2.2.1 z hz).differentiableAt.differentiableWithinAt)
        (hg_all hU₁).2.2.2.1).1).sub ((continuousOn_const (c := m₀)).mul (hg_all hU₁).1)
      have hrc2 := ((conv_strip_cont_diff hK ha hab hC (hg_all hU₂).1
        (fun z hz => ((hg_all hU₂).2.2.1 z hz).differentiableAt.differentiableWithinAt)
        (hg_all hU₂).2.2.2.1).1).sub ((continuousOn_const (c := m₀)).mul (hg_all hU₂).1)
      refine le_on_stripS_of_openStripS ha hab (continuous_norm.comp_continuousOn (hrc1.sub hrc2))
        (((continuousOn_const (c := (C_Jc * C) * M)).mul (hrho_c (-(d' + 1 + 4 / 3)))).congr
          fun t _ => by dsimp; ring) fun t ht_o => ?_
      have ht : t ∈ stripS a b := (openStripS_props ha hab).2.2.2.2 ht_o
      have heq : (opK K (g U₁) t - m₀ * g U₁ t) - (opK K (g U₂) t - m₀ * g U₂ t) =
          ∫ τ : ℝ, K τ * ((g U₁ (t - (τ : ℂ)) - g U₂ (t - (τ : ℂ))) - (g U₁ t - g U₂ t)) := by
        rw [show (opK K (g U₁) t - m₀ * g U₁ t) - (opK K (g U₂) t - m₀ * g U₂ t) =
          (opK K (g U₁) t - opK K (g U₂) t) - m₀ * (g U₁ t - g U₂ t) by ring,
          hint_diff (hg_all hU₁).1 (hg_all hU₂).1 (hg_all hU₁).2.2.2.1 (hg_all hU₂).2.2.2.1 ht]
        unfold opK; dsimp [m₀]
        have hi1 := (hint_g (hg_all hU₁).1 (hg_all hU₁).2.2.2.1 ht).sub (hint_g (hg_all hU₂).1 (hg_all hU₂).2.2.2.1 ht)
        have hi1' : Integrable (fun τ : ℝ => K τ * (g U₁ (t - (τ : ℂ)) - g U₂ (t - (τ : ℂ)))) volume :=
          hi1.congr (Eventually.of_forall fun τ => by simp only [Pi.sub_apply]; ring)
        rw [← integral_mul_const, ← integral_sub hi1' (hK_int.mul_const _)]
        exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
      rw [heq]
      have h1 := hKb (mul_nonneg hC hM) ht (fun σ => by
          have hz_o : t - (σ : ℂ) ∈ openStripS a b := by rw [mem_openStripS] at ht_o ⊢; simpa using ht_o
          exact ((((hg_all hU₁).2.2.1 _ hz_o).sub ((hg_all hU₂).2.2.1 _ hz_o)).scomp σ
            ((Complex.ofRealCLM.hasDerivAt (x := σ)).const_sub t)).congr_deriv (by simp [smul_eq_mul]))
        (hg_var hU₁ hU₂ hM hD)
      rw [show -(d' + 1 + 4 / 3) = -(d' + 4 / 3 + 1) by ring]
      exact h1.trans (scale_var_le C_b hCb hM ht)
  refine ⟨hconv_jet,
    htaylor1_gen (C_a := C_t1a) (C_b := C_t1b) (by dsimp [C_Jc]; linarith) (by dsimp [C_Jc]; linarith)
      (fun hC1 ht h1 h2 => hKt1a ha ha1 hb hab hC1 ht h1 h2)
      (fun hC1 ht h1 h2 => hKt1b ha ha1 hb hab hC1 ht h1 h2)
      (fun {U} hU => ⟨(hf.cont hU).1, (hf.cont hU).2.1, fun z hz => (hf.deriv hU z hz).1,
        fun z hz => (hbd_unif hU z hz).1, fun u hu => (hf.val hU u hu).2.1⟩)
      (fun {U₁ U₂ M} hU₁ hU₂ hM hD u hu => by
        simpa [show d + 4 / 3 + 1 = d + 7 / 3 by ring] using (hf.var hU₁ hU₂ hM hD u hu).2.1),
    by simpa [show d + 1 + 1 = d + 2 by ring] using
      (htaylor1_gen (d' := d + 1) (C_a := C_t1c) (C_b := C_t1d)
        (by dsimp [C_Jc]; linarith) (by dsimp [C_Jc]; linarith)
        (fun hC1 ht h1 h2 => hKt1c ha ha1 hb hab hC1 ht h1 h2)
        (fun hC1 ht h1 h2 => by
          simpa [show d + 7 / 3 + 1 = d + 1 + 4 / 3 + 1 by ring] using
            (hKt1d ha ha1 hb hab hC1 ht h1 fun u hu => by
              simpa [show d + 7 / 3 + 1 = d + 1 + 4 / 3 + 1 by ring] using h2 u hu))
        (fun {U} hU => ⟨(hf.cont hU).2.1, (hf.cont hU).2.2, fun z hz => (hf.deriv hU z hz).2,
          fun z hz => (hbd_unif hU z hz).2.1, fun u hu => by
            simpa [show d + 1 + 1 = d + 2 by ring] using (hf.val hU u hu).2.2⟩)
        (fun {U₁ U₂ M} hU₁ hU₂ hM hD u hu => by
          simpa [show d + 1 + 4 / 3 + 1 = d + 10 / 3 by ring] using (hf.var hU₁ hU₂ hM hD u hu).2.2)),
    ?_⟩
  refine ⟨by positivity,
    fun {U} hU => (((hconv_jet.cont hU).1.sub (continuousOn_const.mul (hf.cont hU).1)).sub
      (continuousOn_const.mul (hf.cont hU).2.1)),
    fun {U} hU => (((conv_strip_cont_diff hK ha hab hC (hf.cont hU).1
      (fun z hz => (hf.deriv hU z hz).1.differentiableAt.differentiableWithinAt)
      fun z hz => (hbd_unif hU z hz).1).2).sub
      (fun z hz => ((hf.deriv hU z hz).1.const_mul m₀).differentiableAt.differentiableWithinAt)).sub
      (fun z hz => ((hf.deriv hU z hz).2.const_mul m₁).differentiableAt.differentiableWithinAt),
    fun {U} hU t ht => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have heq : opK K (f U) t - m₀ * f U t - m₁ * f' U t =
        ∫ τ : ℝ, K τ * (f U (t - (τ : ℂ)) - f U t + (τ : ℂ) * f' U t) := by
      unfold opK; dsimp [m₀, m₁]; rw [neg_mul, sub_neg_eq_add]
      have hi_f := hint_g (hf.cont hU).1 (fun z hz => (hbd_unif hU z hz).1) ht
      have hi_d : Integrable (fun τ : ℝ => K τ * f U (t - (τ : ℂ)) - K τ * f U t) volume :=
        hi_f.sub (hK_int.mul_const _)
      calc ((∫ τ : ℝ, K τ * f U (t - (τ : ℂ))) - (∫ τ : ℝ, K τ) * f U t) +
            (∫ τ : ℝ, (τ : ℂ) * K τ) * f' U t
          = ((∫ τ : ℝ, K τ * f U (t - (τ : ℂ))) - ∫ τ : ℝ, K τ * f U t) +
              ∫ τ : ℝ, ((τ : ℂ) * K τ) * f' U t := by
            rw [integral_mul_const, integral_mul_const]
        _ = (∫ τ : ℝ, (K τ * f U (t - (τ : ℂ)) - K τ * f U t)) +
              ∫ τ : ℝ, ((τ : ℂ) * K τ) * f' U t := by
            rw [← integral_sub hi_f (hK_int.mul_const _)]
        _ = ∫ τ : ℝ, ((K τ * f U (t - (τ : ℂ)) - K τ * f U t) + ((τ : ℂ) * K τ) * f' U t) := by
            rw [← integral_add hi_d (hK1_int.mul_const _)]
        _ = _ := integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
    rw [heq]
    have h1 := hKt2a ha ha1 hb hab hC (hf.cont hU).1 (hf.cont hU).2.1 (hf.cont hU).2.2
      (hf.deriv hU) (fun u hu => (hf.val hU u hu).2.2) t ht
    exact h1.trans (scale_le C_t2a (by dsimp [C_Jc]; linarith) ht)
  · have heq : (opK K (f U₁) t - m₀ * f U₁ t - m₁ * f' U₁ t) -
        (opK K (f U₂) t - m₀ * f U₂ t - m₁ * f' U₂ t) =
        ∫ τ : ℝ, K τ * (((f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ))) - (f U₁ t - f U₂ t)) +
          (τ : ℂ) * (f' U₁ t - f' U₂ t)) := by
      rw [show (opK K (f U₁) t - m₀ * f U₁ t - m₁ * f' U₁ t) -
          (opK K (f U₂) t - m₀ * f U₂ t - m₁ * f' U₂ t) =
        (opK K (f U₁) t - opK K (f U₂) t) - m₀ * (f U₁ t - f U₂ t) - m₁ * (f' U₁ t - f' U₂ t) by ring,
        hint_diff (hf.cont hU₁).1 (hf.cont hU₂).1 (fun z hz => (hbd_unif hU₁ z hz).1)
          (fun z hz => (hbd_unif hU₂ z hz).1) ht]
      unfold opK; dsimp [m₀, m₁]; rw [neg_mul, sub_neg_eq_add]
      have hi1 : Integrable (fun τ : ℝ => K τ * (f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ)))) volume :=
        ((hint_g (hf.cont hU₁).1 (fun z hz => (hbd_unif hU₁ z hz).1) ht).sub
          (hint_g (hf.cont hU₂).1 (fun z hz => (hbd_unif hU₂ z hz).1) ht)).congr
          (Eventually.of_forall fun τ => by simp only [Pi.sub_apply]; ring)
      have hi1_d : Integrable (fun τ : ℝ => K τ * (f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ))) -
          K τ * (f U₁ t - f U₂ t)) volume := hi1.sub (hK_int.mul_const _)
      calc ((∫ τ : ℝ, K τ * (f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ)))) -
              (∫ τ : ℝ, K τ) * (f U₁ t - f U₂ t)) +
            (∫ τ : ℝ, (τ : ℂ) * K τ) * (f' U₁ t - f' U₂ t)
          = ((∫ τ : ℝ, K τ * (f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ)))) -
              ∫ τ : ℝ, K τ * (f U₁ t - f U₂ t)) +
            ∫ τ : ℝ, ((τ : ℂ) * K τ) * (f' U₁ t - f' U₂ t) := by
            rw [integral_mul_const, integral_mul_const]
        _ = (∫ τ : ℝ, (K τ * (f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ))) - K τ * (f U₁ t - f U₂ t))) +
              ∫ τ : ℝ, ((τ : ℂ) * K τ) * (f' U₁ t - f' U₂ t) := by
            rw [← integral_sub hi1 (hK_int.mul_const _)]
        _ = ∫ τ : ℝ, ((K τ * (f U₁ (t - (τ : ℂ)) - f U₂ (t - (τ : ℂ))) - K τ * (f U₁ t - f U₂ t)) +
              ((τ : ℂ) * K τ) * (f' U₁ t - f' U₂ t)) := by
            rw [← integral_add hi1_d (hK1_int.mul_const _)]
        _ = _ := integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
    rw [heq]
    have h1 := hKt2b ha ha1 hb hab (mul_nonneg hC hM)
      ((hf.cont hU₁).1.sub (hf.cont hU₂).1) ((hf.cont hU₁).2.1.sub (hf.cont hU₂).2.1)
      ((hf.cont hU₁).2.2.sub (hf.cont hU₂).2.2)
      (fun z hz => ⟨(hf.deriv hU₁ z hz).1.sub (hf.deriv hU₂ z hz).1,
        (hf.deriv hU₁ z hz).2.sub (hf.deriv hU₂ z hz).2⟩)
      (fun u hu => by
        simpa [show d + 4 / 3 + 2 = d + 10 / 3 by ring] using (hf.var hU₁ hU₂ hM hD u hu).2.2) t ht
    rw [show -(d + 2 + 4 / 3) = -(d + 4 / 3 + 2) by ring]
    exact h1.trans (scale_var_le C_t2b (by dsimp [C_Jc]; linarith) hM ht)

/-! ## 2. `ZMod 3`-indexed `opB` lifting (`projP` 0th moment, `skewQ eps` 1st moment) -/

theorem opB_jet2_taylor {eps : ℝ} (P : ModifiedKernelPack eps) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Bc : ℝ, 0 ≤ C_Bc ∧ ∀ {a b R_u C : ℝ} {p q : ZMod 3 → ℂ}
      {f f' f'' : UJet → ℂ → ZMod 3 → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 →
      (∀ r : ZMod 3, Jet2Spec a b R_u d C (p r) (q r)
        (fun U t => f U t r) (fun U t => f' U t r) (fun U t => f'' U t r)) →
      ∀ r : ZMod 3,
        Jet2Spec a b R_u d (C_Bc * C) (projP p r) (projP q r)
          (fun U t => opB P (f U) t r) (fun U t => opB P (f' U) t r) (fun U t => opB P (f'' U) t r) ∧
        StarValSpec a b R_u (d + 1) (C_Bc * C)
          (fun U t => opB P (f U) t r - projP (f U t) r) ∧
        StarValSpec a b R_u (d + 2) (C_Bc * C)
          (fun U t => opB P (f' U) t r - projP (f' U t) r) ∧
        StarValSpec a b R_u (d + 2) (C_Bc * C)
          (fun U t => opB P (f U) t r - projP (f U t) r - skewQ eps (f' U t) r) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := Jet2Spec.conv_and_taylor (P.rapid_B 0) hd
  obtain ⟨C₁, hC₁, hB₁⟩ := Jet2Spec.conv_and_taylor (P.rapid_B 1) hd
  obtain ⟨C₂, hC₂, hB₂⟩ := Jet2Spec.conv_and_taylor (P.rapid_B 2) hd
  refine ⟨C₀ + C₁ + C₂, by positivity, ?_⟩
  intro a b R_u C p q f f' f'' ha ha1 hb hab hf r
  have hm_jet : ∀ l : ZMod 3, Jet2Spec a b R_u d C (mode3 p l) (mode3 q l)
      (fun U t => mode3 (f U t) l) (fun U t => mode3 (f' U t) l) (fun U t => mode3 (f'' U t) l) := by
    intro l
    have h0 := (hf 0).const_mul (eMode3 (-(l * 0)) / 3)
    have h1 := (hf 1).const_mul (eMode3 (-(l * 1)) / 3)
    have h2 := (hf 2).const_mul (eMode3 (-(l * 2)) / 3)
    have hsum := (h0.add h1).add h2
    have hnorm : ∀ k : ZMod 3, ‖eMode3 k / 3‖ = 1 / 3 := fun k => by
      rw [norm_div, norm_eMode3, show ‖(3 : ℂ)‖ = 3 by norm_num]
    rw [hnorm, hnorm, hnorm, show (1 / 3 : ℝ) * C + 1 / 3 * C + 1 / 3 * C = C by ring] at hsum
    refine ⟨hsum.hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [mode3, add_div, mul_div_right_comm] using hsum.end_pos
    · simpa [mode3, add_div, mul_div_right_comm] using hsum.end_neg
    · intro U hU; simpa [mode3, add_div, mul_div_right_comm] using hsum.cont hU
    · intro U hU z hz; simpa [mode3, add_div, mul_div_right_comm] using hsum.deriv hU z hz
    · intro U hU t ht; simpa [mode3, add_div, mul_div_right_comm] using hsum.val hU t ht
    · intro U hU t ht hat; simpa [mode3, add_div, mul_div_right_comm] using hsum.tail_p hU t ht hat
    · intro U hU t ht hat; simpa [mode3, add_div, mul_div_right_comm] using hsum.tail_n hU t ht hat
    · intro U₁ U₂ M hU₁ hU₂ hM hD t ht; simpa [mode3, add_div, mul_div_right_comm] using hsum.var hU₁ hU₂ hM hD t ht
  have s0 := hB₀ ha ha1 hb hab (hm_jet 0)
  have s1 := hB₁ ha ha1 hb hab (hm_jet 1)
  have s2 := hB₂ ha ha1 hb hab (hm_jet 2)
  dsimp only at s0 s1 s2
  rw [P.int_K_B 0, P.moment1_K_B 0] at s0
  rw [P.int_K_B 1, P.moment1_K_B 1] at s1
  rw [P.int_K_B 2, P.moment1_K_B 2] at s2
  have j0 := s0.1.const_mul (eMode3 (0 * r)); rw [norm_eMode3, one_mul] at j0
  have j1 := s1.1.const_mul (eMode3 (1 * r)); rw [norm_eMode3, one_mul] at j1
  have j2 := s2.1.const_mul (eMode3 (2 * r)); rw [norm_eMode3, one_mul] at j2
  have jsum := (j0.add j1).add j2
  rw [show C₀ * C + C₁ * C + C₂ * C = (C₀ + C₁ + C₂) * C by ring] at jsum
  have hp_id : ∀ v : ZMod 3 → ℂ, eMode3 (0 * r) * (pCoeff 0 * mode3 v 0) +
      eMode3 (1 * r) * (pCoeff 1 * mode3 v 1) + eMode3 (2 * r) * (pCoeff 2 * mode3 v 2) = projP v r :=
    fun v => congrFun (mode3_synth3_identities eps v 0).2.2.2.1 r
  have hq_id : ∀ v : ZMod 3 → ℂ, eMode3 (0 * r) * (qCoeff eps 0 * mode3 v 0) +
      eMode3 (1 * r) * (qCoeff eps 1 * mode3 v 1) + eMode3 (2 * r) * (qCoeff eps 2 * mode3 v 2) = skewQ eps v r :=
    fun v => congrFun (mode3_synth3_identities eps v 0).2.2.2.2.1 r
  rw [hp_id p, hp_id q] at jsum
  have mk_star : ∀ {d' : ℝ} {r₀ r₁ r₂ : UJet → ℂ → ℂ},
      StarValSpec a b R_u d' (C₀ * C) r₀ → StarValSpec a b R_u d' (C₁ * C) r₁ →
      StarValSpec a b R_u d' (C₂ * C) r₂ →
      StarValSpec a b R_u d' ((C₀ + C₁ + C₂) * C)
        (fun U t => eMode3 (0 * r) * r₀ U t + eMode3 (1 * r) * r₁ U t + eMode3 (2 * r) * r₂ U t) := by
    intro d' r₀ r₁ r₂ h0 h1 h2
    have a0 := h0.const_mul (eMode3 (0 * r)); rw [norm_eMode3, one_mul] at a0
    have a1 := h1.const_mul (eMode3 (1 * r)); rw [norm_eMode3, one_mul] at a1
    have a2 := h2.const_mul (eMode3 (2 * r)); rw [norm_eMode3, one_mul] at a2
    have asum := (a0.add a1).add a2
    rwa [show C₀ * C + C₁ * C + C₂ * C = (C₀ + C₁ + C₂) * C by ring] at asum
  have t1 := mk_star s0.2.1 s1.2.1 s2.2.1
  have t1d := mk_star s0.2.2.1 s1.2.2.1 s2.2.2.1
  have t2 := mk_star s0.2.2.2 s1.2.2.2 s2.2.2.2
  have heq1 : (fun U t => eMode3 (0 * r) * (opK (P.K_B 0) (fun z => mode3 (f U z) 0) t - pCoeff 0 * mode3 (f U t) 0) +
      eMode3 (1 * r) * (opK (P.K_B 1) (fun z => mode3 (f U z) 1) t - pCoeff 1 * mode3 (f U t) 1) +
      eMode3 (2 * r) * (opK (P.K_B 2) (fun z => mode3 (f U z) 2) t - pCoeff 2 * mode3 (f U t) 2)) =
      (fun U t => opB P (f U) t r - projP (f U t) r) := by
    ext U t; rw [← hp_id (f U t)]; dsimp [opB, synth3]; ring
  have heq1d : (fun U t => eMode3 (0 * r) * (opK (P.K_B 0) (fun z => mode3 (f' U z) 0) t - pCoeff 0 * mode3 (f' U t) 0) +
      eMode3 (1 * r) * (opK (P.K_B 1) (fun z => mode3 (f' U z) 1) t - pCoeff 1 * mode3 (f' U t) 1) +
      eMode3 (2 * r) * (opK (P.K_B 2) (fun z => mode3 (f' U z) 2) t - pCoeff 2 * mode3 (f' U t) 2)) =
      (fun U t => opB P (f' U) t r - projP (f' U t) r) := by
    ext U t; rw [← hp_id (f' U t)]; dsimp [opB, synth3]; ring
  have heq2 : (fun U t => eMode3 (0 * r) * (opK (P.K_B 0) (fun z => mode3 (f U z) 0) t - pCoeff 0 * mode3 (f U t) 0 - qCoeff eps 0 * mode3 (f' U t) 0) +
      eMode3 (1 * r) * (opK (P.K_B 1) (fun z => mode3 (f U z) 1) t - pCoeff 1 * mode3 (f U t) 1 - qCoeff eps 1 * mode3 (f' U t) 1) +
      eMode3 (2 * r) * (opK (P.K_B 2) (fun z => mode3 (f U z) 2) t - pCoeff 2 * mode3 (f U t) 2 - qCoeff eps 2 * mode3 (f' U t) 2)) =
      (fun U t => opB P (f U) t r - projP (f U t) r - skewQ eps (f' U t) r) := by
    ext U t; rw [← hp_id (f U t), ← hq_id (f' U t)]; dsimp [opB, synth3]; ring
  rw [heq1] at t1; rw [heq1d] at t1d; rw [heq2] at t2
  exact ⟨jsum, t1, t1d, t2⟩

end R01
end Splitting
end SmallParameterStandardMap
