module

public import SmallParameterStandardMap.Splitting.R01.Step5c_StripInnerGreen
public import SmallParameterStandardMap.Splitting.R01.Step5d1a_ModeKernels
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# `R01` Stage 5d (Part 1b): Strip Convolution Holomorphicity, Endpoint Tails, and 2nd-Order Taylor

Establishes strip convolution regularity and uniform-in-`(a, b)` estimates for `opK K`:
1. `le_on_stripS_of_openStripS`: extension of continuous inequalities from `openStripS a b` to
   `stripS a b`.
2. `conv_strip_cont_diff` and `conv_strip_hasDerivAt`: continuity on `stripS a b`, holomorphicity
   on `openStripS a b`, and derivative commutation `(opK K g)' = opK K g'`.
3. `conv_strip_val_bound`, `conv_strip_endpoint_tail`, and `conv_strip_taylor2_bound`: `O_d` value
   preservation, `±∞` endpoint tail preservation (`1 ≤ ± a * t.re`), and `O^*_{d+2}` 2nd-order
   multiplier Taylor remainder across the full strip `stripS a b`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

lemma le_on_stripS_of_openStripS {a b : ℝ} {L R : ℂ → ℝ} (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hL : ContinuousOn L (stripS a b)) (hR : ContinuousOn R (stripS a b))
    (hopen : ∀ t ∈ openStripS a b, L t ≤ R t) :
    ∀ t ∈ stripS a b, L t ≤ R t := by
  have hH_pos := (openStripS_props ha hab).1
  intro t ht
  let seq : ℕ → ℂ := fun n =>
    (t.re : ℂ) + (((1 - ((n : ℝ) + 2)⁻¹) * t.im : ℝ) : ℂ) * Complex.I
  have hseq_open : ∀ n : ℕ, seq n ∈ openStripS a b := fun n => by
    rw [mem_openStripS]; dsimp [seq]
    have h0 : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
      have : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hlt1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
      have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, abs_mul, abs_of_nonneg h0]
    by_cases him0 : t.im = 0
    · simp [him0, hH_pos]
    · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (abs_pos.mpr him0) hlt1) ht
  have hseq_lim : Tendsto seq atTop (𝓝 t) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n => ?_
      dsimp [Function.comp]; push_cast; ring
    have hc : Tendsto seq atTop (𝓝 ((t.re : ℂ) + (((1 - 0) * t.im : ℝ) : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp
        (((tendsto_const_nhds.sub hinv).mul_const t.im)) |>.mul_const Complex.I)
    simpa [Complex.re_add_im] using hc
  have hnhds : Tendsto seq atTop (𝓝[stripS a b] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
      (Eventually.of_forall fun n => (openStripS_props ha hab).2.2.2.2 (hseq_open n))
  exact le_of_tendsto_of_tendsto ((hL t ht).tendsto.comp hnhds) ((hR t ht).tendsto.comp hnhds)
    (Eventually.of_forall fun n => hopen (seq n) (hseq_open n))

theorem conv_strip_cont_diff {K : ℝ → ℂ} {a b B : ℝ} {g : ℂ → ℂ}
    (hK : RapidKernel K) (ha : 0 < a) (hab : a * b ≤ 1 / 2) (_hB : 0 ≤ B)
    (hg_c : ContinuousOn g (stripS a b)) (hg_d : DifferentiableOn ℂ g (openStripS a b))
    (hg_b : ∀ z ∈ stripS a b, ‖g z‖ ≤ B) :
    ContinuousOn (opK K g) (stripS a b) ∧ DifferentiableOn ℂ (opK K g) (openStripS a b) := by
  have hK_int : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
  obtain ⟨hH_pos, hU_open, _, _, hU_sub⟩ := openStripS_props ha hab
  refine ⟨fun t₀ ht₀ => ?_, fun t₀ ht₀ => ?_⟩
  · rw [ContinuousWithinAt]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun τ => B * ‖K τ‖)
      ?_ ?_ (hK_int.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun τ => by
        rw [norm_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hg_b _ (sub_real_mem_stripS ht τ)) (norm_nonneg _)
    · refine Eventually.of_forall fun τ => ?_
      have hsh : Continuous (fun t : ℂ => t - (τ : ℂ)) := continuous_id.sub continuous_const
      exact ((hg_c _ (sub_real_mem_stripS ht₀ τ)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hsh.tendsto t₀ |>.mono_left nhdsWithin_le_nhds)
          (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => sub_real_mem_stripS ht τ))).const_mul (K τ)
  · set H := Real.pi / (2 * a) - b
    have ht₀_im : |t₀.im| < H := ht₀
    set r := (H - |t₀.im|) / 3
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hball_sub : ∀ x ∈ ball t₀ r, ∀ τ : ℝ, closedBall (x - (τ : ℂ)) r ⊆ openStripS a b := by
      intro x hx τ w hw
      rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall, dist_eq_norm] at hw
      have h1 : |x.im - t₀.im| < r := lt_of_le_of_lt (Complex.abs_im_le_norm (x - t₀)) hx
      have h2 : |w.im - x.im| ≤ r := by simpa using (Complex.abs_im_le_norm (w - (x - (τ : ℂ)))).trans hw
      rw [mem_openStripS]
      have h1a := abs_add_le (w.im - x.im) (x.im - t₀.im)
      rw [show w.im - x.im + (x.im - t₀.im) = w.im - t₀.im by ring] at h1a
      have h2a := abs_add_le (w.im - t₀.im) t₀.im
      rw [show w.im - t₀.im + t₀.im = w.im by ring] at h2a
      dsimp [r] at h1 h2; linarith
    let F' : ℂ → ℝ → ℂ := fun x τ => K τ * deriv g (x - (τ : ℂ))
    have hd_pt : ∀ τ : ℝ, ∀ x ∈ ball t₀ r, HasDerivAt (fun w => K τ * g (w - (τ : ℂ))) (F' x τ) x := by
      intro τ x hx
      have hmem : x - (τ : ℂ) ∈ openStripS a b := hball_sub x hx τ (mem_closedBall_self hr_pos.le)
      have hga : DifferentiableAt ℂ g (x - (τ : ℂ)) := hg_d.differentiableAt (hU_open.mem_nhds hmem)
      exact ((hga.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (τ : ℂ))).const_mul (K τ)).congr_deriv
        (by dsimp [F']; ring)
    have hbd_pt : ∀ τ : ℝ, ∀ x ∈ ball t₀ r, ‖F' x τ‖ ≤ (B / r) * ‖K τ‖ := fun τ x hx => by
      dsimp [F']; rw [norm_mul, mul_comm (B / r)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← Complex.cderiv_eq_deriv hU_open hg_d hr_pos (hball_sub x hx τ)]
      exact Complex.norm_cderiv_le hr_pos fun w hw =>
        hg_b w (hU_sub (hball_sub x hx τ (sphere_subset_closedBall hw)))
    have hF_meas : ∀ᶠ x in 𝓝 t₀, AEStronglyMeasurable (fun τ : ℝ => K τ * g (x - (τ : ℂ))) volume := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with x hx
      exact (hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => hU_sub (hball_sub x hx τ (mem_closedBall_self hr_pos.le)))).aestronglyMeasurable
    have hF_int : Integrable (fun τ : ℝ => K τ * g (t₀ - (τ : ℂ))) volume :=
      (hK_int.const_mul B).mono'
        ((hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => sub_real_mem_stripS (hU_sub ht₀) τ)).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hg_b _ (sub_real_mem_stripS (hU_sub ht₀) τ)) (norm_nonneg _))
    have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
      let δ : ℕ → ℝ := fun n => r / ((n : ℝ) + 2)
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
      have hδ_lt : ∀ n : ℕ, δ n ≤ r := fun n => by
        dsimp [δ]; exact div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (n : ℕ) (τ : ℝ) => K τ * (((δ n : ℂ))⁻¹ *
          (g (t₀ - (τ : ℂ) + (δ n : ℂ)) - g (t₀ - (τ : ℂ))))) (fun n => ?_) (Eventually.of_forall fun τ => ?_)
      · have hc1 : Continuous (fun τ : ℝ => g (t₀ - (τ : ℂ) + (δ n : ℂ))) :=
          hg_c.comp_continuous ((continuous_const.sub Complex.continuous_ofReal).add continuous_const) fun τ => by
            refine hU_sub (hball_sub t₀ (mem_ball_self hr_pos) τ ?_)
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg (hδ_pos n).le]
            exact hδ_lt n
        have hc0 : Continuous (fun τ : ℝ => g (t₀ - (τ : ℂ))) :=
          hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => sub_real_mem_stripS (hU_sub ht₀) τ
        exact (hK.1.mul (continuous_const.mul (hc1.sub hc0))).aestronglyMeasurable
      · have hmem : t₀ - (τ : ℂ) ∈ openStripS a b :=
          hball_sub t₀ (mem_ball_self hr_pos) τ (mem_closedBall_self hr_pos.le)
        have hda : HasDerivAt g (deriv g (t₀ - (τ : ℂ))) (t₀ - (τ : ℂ)) :=
          (hg_d.differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
        have hδ_lim : Tendsto (fun n : ℕ => (δ n : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
          have h0 : Tendsto δ atTop (𝓝 0) := by
            have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
              refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp
                (tendsto_add_atTop_nat 1)).congr fun n => ?_
              dsimp [Function.comp]; push_cast; ring
            simpa [δ, div_eq_mul_inv] using hinv.const_mul r
          exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Complex.continuous_ofReal.tendsto 0).comp h0)
            (Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (hδ_pos n).ne')
        simpa [F', smul_eq_mul] using (hda.tendsto_slope_zero.comp hδ_lim).const_mul (K τ)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hr_pos)
      hF_meas hF_int hF'_meas (Eventually.of_forall fun τ x hx => hbd_pt τ x hx)
      (hK_int.const_mul (B / r)) (Eventually.of_forall fun τ x hx => hd_pt τ x hx)).2.differentiableAt.differentiableWithinAt

theorem conv_strip_hasDerivAt {K : ℝ → ℂ} {a b B B' : ℝ} {g g' : ℂ → ℂ} {t₀ : ℂ}
    (hK : RapidKernel K) (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hg_c : ContinuousOn g (stripS a b)) (hg'_c : ContinuousOn g' (stripS a b))
    (hgd : ∀ z ∈ openStripS a b, HasDerivAt g (g' z) z)
    (hg_b : ∀ z ∈ stripS a b, ‖g z‖ ≤ B) (hg'_b : ∀ z ∈ stripS a b, ‖g' z‖ ≤ B')
    (ht₀ : t₀ ∈ openStripS a b) :
    HasDerivAt (opK K g) (opK K g' t₀) t₀ := by
  have hK_int : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
  obtain ⟨_, hU_open, _, _, hU_sub⟩ := openStripS_props ha hab
  have hsub_o : ∀ x ∈ openStripS a b, ∀ τ : ℝ, x - (τ : ℂ) ∈ openStripS a b := fun x hx τ => by
    rw [mem_openStripS] at hx ⊢; simpa using hx
  have hF_meas : ∀ᶠ x in 𝓝 t₀, AEStronglyMeasurable (fun τ : ℝ => K τ * g (x - (τ : ℂ))) volume := by
    filter_upwards [hU_open.mem_nhds ht₀] with x hx
    exact (hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
      fun τ => hU_sub (hsub_o x hx τ))).aestronglyMeasurable
  have hF_int : Integrable (fun τ : ℝ => K τ * g (t₀ - (τ : ℂ))) volume :=
    (hK_int.const_mul B).mono'
      ((hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => hU_sub (hsub_o t₀ ht₀ τ))).aestronglyMeasurable)
      (Eventually.of_forall fun τ => by
        rw [norm_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hg_b _ (hU_sub (hsub_o t₀ ht₀ τ))) (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable (fun τ : ℝ => K τ * g' (t₀ - (τ : ℂ))) volume :=
    (hK.1.mul (hg'_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
      fun τ => hU_sub (hsub_o t₀ ht₀ τ))).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU_open.mem_nhds ht₀)
    hF_meas hF_int hF'_meas
    (Eventually.of_forall fun τ x hx => by
      rw [norm_mul, mul_comm B']; exact mul_le_mul_of_nonneg_left (hg'_b _ (hU_sub (hsub_o x hx τ))) (norm_nonneg _))
    (hK_int.const_mul B')
    (Eventually.of_forall fun τ x hx =>
      (((hgd _ (hsub_o x hx τ)).comp x ((hasDerivAt_id x).sub_const (τ : ℂ))).const_mul (K τ)).congr_deriv (by ring))).2

theorem conv_strip_val_bound {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Kv : ℝ, 0 ≤ C_Kv ∧ ∀ {a b C_g : ℝ} {g : ℂ → ℂ} {t : ℂ},
      0 < a → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ C_g → t ∈ stripS a b →
      (∀ u ∈ stripS a b, ‖g u‖ ≤ C_g * (rhoS a u) ^ (-d)) →
      ‖opK K g t‖ ≤ (C_Kv * C_g) * (rhoS a t) ^ (-d) := by
  have hint := integrable_rapidKernel_mul_rpow hK hd
  refine ⟨∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ d,
    integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro a b C_g g t ha hb hab hCg ht hg
  have hr_pos := rhoS_pos ha hb hab ht
  calc ‖opK K g t‖ ≤ ∫ τ : ℝ, ‖K τ * g (t - (τ : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, (C_g * (rhoS a t) ^ (-d)) * (‖K τ‖ * (1 + |τ|) ^ d) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun τ => ?_)
        have h1 : rhoS a t / (1 + |τ|) ≤ rhoS a (t - (τ : ℂ)) :=
          (div_le_iff₀' (by positivity)).mpr (rhoS_translate_le ha hb ht τ)
        have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by positivity)) h1 (neg_nonpos.mpr hd)
        rw [Real.div_rpow hr_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |τ|), neg_neg, mul_comm] at h2
        dsimp only; rw [norm_mul]
        calc ‖K τ‖ * ‖g (t - (τ : ℂ))‖
            ≤ ‖K τ‖ * (C_g * ((1 + |τ|) ^ d * (rhoS a t) ^ (-d))) :=
              mul_le_mul_of_nonneg_left
                ((hg _ (sub_real_mem_stripS ht τ)).trans (mul_le_mul_of_nonneg_left h2 hCg)) (norm_nonneg _)
          _ = _ := by ring
    _ = (∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ d) * C_g * (rhoS a t) ^ (-d) := by rw [integral_const_mul]; ring

theorem conv_strip_endpoint_tail {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Ke : ℝ, 0 ≤ C_Ke ∧ ∀ {a b C_g : ℝ} {g : ℂ → ℂ} {g_pos g_neg : ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ C_g →
      ContinuousOn g (stripS a b) →
      (∀ z ∈ stripS a b, ‖g z‖ ≤ C_g * (rhoS a z) ^ (-d)) →
      ‖g_pos‖ ≤ C_g * a ^ d → ‖g_neg‖ ≤ C_g * a ^ d →
      (∀ z ∈ stripS a b, 1 ≤ a * z.re → ‖g z - g_pos‖ ≤ C_g * a ^ d * tailL a z) →
      (∀ z ∈ stripS a b, 1 ≤ -a * z.re → ‖g z - g_neg‖ ≤ C_g * a ^ d * tailL a z) →
      let m₀ : ℂ := ∫ τ : ℝ, K τ
      ‖m₀ * g_pos‖ ≤ (C_Ke * C_g) * a ^ d ∧
      ‖m₀ * g_neg‖ ≤ (C_Ke * C_g) * a ^ d ∧
      (∀ t ∈ stripS a b, 1 ≤ a * t.re → ‖opK K g t - m₀ * g_pos‖ ≤ (C_Ke * C_g) * a ^ d * tailL a t) ∧
      (∀ t ∈ stripS a b, 1 ≤ -a * t.re → ‖opK K g t - m₀ * g_neg‖ ≤ (C_Ke * C_g) * a ^ d * tailL a t) := by
  obtain ⟨C_Kv, hCKv_nn, hKv⟩ := conv_strip_val_bound hK hd
  set n : ℕ := Nat.ceil d
  have hdn : d ≤ (n : ℝ) := Nat.le_ceil d
  obtain ⟨C_N, hCN_nn, hKN⟩ := hK.2 (n + 10)
  let I_K : ℝ := ∫ τ : ℝ, ‖K τ‖
  have hIK_nn : 0 ≤ I_K := integral_nonneg fun _ => norm_nonneg _
  let I_sq : ℝ := ∫ τ : ℝ, (1 + τ ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := integral_nonneg fun _ => by positivity
  let C_Ke : ℝ := (3 : ℝ) ^ 8 * (C_Kv + I_K) + (2 : ℝ) ^ 8 * I_K + 2 * C_N * (4 : ℝ) ^ (n + 8) * I_sq
  refine ⟨C_Ke, by positivity, ?_⟩
  intro a b C_g g g_pos g_neg ha ha1 hb hab hCg hg_c hg_b hgp hgn htail_p htail_n m₀
  have hm₀_ub : ‖m₀‖ ≤ I_K := norm_integral_le_integral_norm K
  have h38 : (1 : ℝ) ≤ (3 : ℝ) ^ 8 := by norm_num
  have h28 : (0 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
  have h4n : (0 : ℝ) ≤ 2 * C_N * (4 : ℝ) ^ (n + 8) * I_sq := by positivity
  have hIK_le : I_K ≤ C_Ke := by dsimp [C_Ke]; nlinarith [hCKv_nn, hIK_nn]
  have hend_p : ‖m₀ * g_pos‖ ≤ (C_Ke * C_g) * a ^ d := by
    rw [norm_mul]
    calc ‖m₀‖ * ‖g_pos‖ ≤ I_K * (C_g * a ^ d) := mul_le_mul hm₀_ub hgp (norm_nonneg _) hIK_nn
      _ ≤ C_Ke * (C_g * a ^ d) := mul_le_mul_of_nonneg_right hIK_le (by positivity)
      _ = (C_Ke * C_g) * a ^ d := by ring
  have hend_n : ‖m₀ * g_neg‖ ≤ (C_Ke * C_g) * a ^ d := by
    rw [norm_mul]
    calc ‖m₀‖ * ‖g_neg‖ ≤ I_K * (C_g * a ^ d) := mul_le_mul hm₀_ub hgn (norm_nonneg _) hIK_nn
      _ ≤ C_Ke * (C_g * a ^ d) := mul_le_mul_of_nonneg_right hIK_le (by positivity)
      _ = (C_Ke * C_g) * a ^ d := by ring
  have hpos_half : ∀ {G : ℂ → ℂ} {G_p : ℂ},
      ContinuousOn G (stripS a b) →
      (∀ z ∈ stripS a b, ‖G z‖ ≤ C_g * (rhoS a z) ^ (-d)) →
      ‖G_p‖ ≤ C_g * a ^ d →
      (∀ z ∈ stripS a b, 1 ≤ a * z.re → ‖G z - G_p‖ ≤ C_g * a ^ d * tailL a z) →
      ∀ {K' : ℝ → ℂ}, RapidKernel K' → (∫ τ : ℝ, ‖K' τ‖) = I_K →
      (∀ τ, ‖K' τ‖ ≤ C_N / (1 + |τ|) ^ (n + 10)) →
      (∀ {t : ℂ}, t ∈ stripS a b → ‖opK K' G t‖ ≤ (C_Kv * C_g) * (rhoS a t) ^ (-d)) →
      ∀ t ∈ stripS a b, 1 ≤ a * t.re →
        ‖opK K' G t - (∫ τ : ℝ, K' τ) * G_p‖ ≤ (C_Ke * C_g) * a ^ d * tailL a t := by
    intro G G_p hGc hGb hGp hGt K' hK' hIK' hK'N hK'v t ht hat
    have htl_pos := tailL_pos ha.le t
    have htre_pos : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hat) ha.le
    rcases lt_or_ge (a * t.re) 2 with hat2 | hat2
    · have htail_lb : 1 ≤ (3 : ℝ) ^ 8 * tailL a t := by
        unfold tailL; rw [abs_of_pos htre_pos]
        have hp : (1 + a * t.re) ^ 8 ≤ (3 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 8
        exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
      have hrho_t : (rhoS a t) ^ (-d) = a ^ d := by
        rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_pos htre_pos]; exact hat),
          one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      have h1 : ‖opK K' G t - (∫ τ : ℝ, K' τ) * G_p‖ ≤ (C_Kv + I_K) * C_g * a ^ d := by
        calc ‖opK K' G t - (∫ τ : ℝ, K' τ) * G_p‖
            ≤ ‖opK K' G t‖ + ‖(∫ τ : ℝ, K' τ) * G_p‖ := norm_sub_le _ _
          _ ≤ (C_Kv * C_g) * a ^ d + I_K * (C_g * a ^ d) := by
              refine add_le_add ((hK'v ht).trans_eq (by rw [hrho_t])) ?_
              rw [norm_mul]
              exact mul_le_mul ((norm_integral_le_integral_norm K').trans_eq hIK') hGp (norm_nonneg _) hIK_nn
          _ = _ := by ring
      have hle : (3 : ℝ) ^ 8 * (C_Kv + I_K) ≤ C_Ke := by dsimp [C_Ke]; linarith [mul_nonneg h28 hIK_nn]
      calc ‖opK K' G t - (∫ τ : ℝ, K' τ) * G_p‖
          ≤ ((C_Kv + I_K) * C_g * a ^ d) * ((3 : ℝ) ^ 8 * tailL a t) :=
            h1.trans (le_mul_of_one_le_right (by positivity) htail_lb)
        _ = ((3 : ℝ) ^ 8 * (C_Kv + I_K)) * (C_g * a ^ d * tailL a t) := by ring
        _ ≤ C_Ke * (C_g * a ^ d * tailL a t) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (C_Ke * C_g) * a ^ d * tailL a t := by ring
    · have hK'n_int : Integrable (fun τ : ℝ => ‖K' τ‖) volume := by
        simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK' le_rfl
      have hK'_int : Integrable K' volume :=
        hK'n_int.mono' hK'.1.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
      have hG_int : Integrable (fun τ : ℝ => K' τ * G (t - (τ : ℂ))) volume := by
        refine (hK'n_int.const_mul C_g).mono'
          ((hK'.1.mul (hGc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
          (Eventually.of_forall fun τ => ?_)
        have hr1 : 1 ≤ rhoS a (t - (τ : ℂ)) := hb.trans (b_le_rhoS ha hab (sub_real_mem_stripS ht τ))
        rw [norm_mul, mul_comm C_g]
        refine mul_le_mul_of_nonneg_left ((hGb _ (sub_real_mem_stripS ht τ)).trans ?_) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hCg).trans_eq
          (by rw [Real.one_rpow, mul_one])
      have hsub_eq : opK K' G t - (∫ τ : ℝ, K' τ) * G_p =
          ∫ τ : ℝ, K' τ * (G (t - (τ : ℂ)) - G_p) := by
        unfold opK; rw [← integral_mul_const, ← integral_sub hG_int (hK'_int.mul_const G_p)]
        exact integral_congr_ae (Eventually.of_forall fun τ => by ring)
      rw [hsub_eq]
      let maj : ℝ → ℝ := fun τ => (C_g * a ^ d * tailL a t) *
        ((2 : ℝ) ^ 8 * ‖K' τ‖ + 2 * C_N * (4 : ℝ) ^ (n + 8) * (1 + τ ^ 2)⁻¹)
      have hmaj_int : Integrable maj volume :=
        ((hK'n_int.const_mul ((2 : ℝ) ^ 8)).add
          (integrable_inv_one_add_sq.const_mul (2 * C_N * (4 : ℝ) ^ (n + 8)))).const_mul _
      calc ‖∫ τ : ℝ, K' τ * (G (t - (τ : ℂ)) - G_p)‖
          ≤ ∫ τ : ℝ, ‖K' τ * (G (t - (τ : ℂ)) - G_p)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ τ : ℝ, maj τ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hmaj_int
              (Eventually.of_forall fun τ => ?_)
            dsimp [maj]; rw [norm_mul]
            by_cases hτ : |τ| ≤ t.re / 2
            · have hz_re : t.re / 2 ≤ (t - (τ : ℂ)).re := by
                simp only [Complex.sub_re, Complex.ofReal_re]; linarith [(abs_le.mp hτ).2]
              have haz : 1 ≤ a * (t - (τ : ℂ)).re := by nlinarith
              have htail_2 : tailL a (t - (τ : ℂ)) ≤ (2 : ℝ) ^ 8 * tailL a t := by
                unfold tailL
                have hpos_z : 0 < (t - (τ : ℂ)).re := by linarith
                rw [abs_of_pos hpos_z, abs_of_pos htre_pos]
                have hp : (1 + a * t.re) ^ 8 ≤ (2 : ℝ) ^ 8 * (1 + a * (t - (τ : ℂ)).re) ^ 8 :=
                  (pow_le_pow_left₀ (by positivity)
                    (by nlinarith : 1 + a * t.re ≤ 2 * (1 + a * (t - (τ : ℂ)).re)) 8).trans_eq (by ring)
                rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
                  div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
              have h1 := (hGt (t - (τ : ℂ)) (sub_real_mem_stripS ht τ) haz).trans
                (mul_le_mul_of_nonneg_left htail_2 (by positivity))
              have h2 : ‖K' τ‖ * ‖G (t - (τ : ℂ)) - G_p‖ ≤
                  (C_g * a ^ d * tailL a t) * ((2 : ℝ) ^ 8 * ‖K' τ‖) :=
                (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
              exact h2.trans (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right (by positivity)) (by positivity))
            · push Not at hτ
              have hr1 : 1 ≤ rhoS a (t - (τ : ℂ)) := hb.trans (b_le_rhoS ha hab (sub_real_mem_stripS ht τ))
              have hG2 : ‖G (t - (τ : ℂ)) - G_p‖ ≤ 2 * C_g := by
                have h1 : ‖G (t - (τ : ℂ))‖ ≤ C_g :=
                  (hGb _ (sub_real_mem_stripS ht τ)).trans
                    ((mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hCg).trans_eq
                      (by rw [Real.one_rpow, mul_one]))
                have h2 : ‖G_p‖ ≤ C_g :=
                  hGp.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_one ha.le ha1 hd) hCg).trans_eq (mul_one _))
                exact (norm_sub_le _ _).trans (by linarith)
              have hbase : 1 + a * t.re ≤ 4 * a * (1 + |τ|) := by nlinarith [abs_nonneg τ]
              have hp8 : (1 + a * t.re) ^ 8 ≤ (4 : ℝ) ^ (n + 8) * a ^ d * (1 + |τ|) ^ (n + 8) := by
                have h1 : (1 + a * t.re) ^ 8 ≤ (1 + a * t.re) ^ (n + 8) :=
                  pow_le_pow_right₀ (by linarith) (by omega)
                have h2 : (1 + a * t.re) ^ (n + 8) ≤ (4 * a * (1 + |τ|)) ^ (n + 8) :=
                  pow_le_pow_left₀ (by positivity) hbase (n + 8)
                have ha_pow : a ^ (n + 8) ≤ a ^ d := by
                  calc a ^ (n + 8) = a ^ n * a ^ 8 := pow_add a n 8
                    _ ≤ a ^ n * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le ha1) (pow_nonneg ha.le n)
                    _ = a ^ (n : ℝ) := by rw [mul_one, Real.rpow_natCast]
                    _ ≤ a ^ d := Real.rpow_le_rpow_of_exponent_ge ha ha1 hdn
                calc (1 + a * t.re) ^ 8 ≤ (4 * a * (1 + |τ|)) ^ (n + 8) := h1.trans h2
                  _ = (4 : ℝ) ^ (n + 8) * a ^ (n + 8) * (1 + |τ|) ^ (n + 8) := by rw [mul_pow, mul_pow]
                  _ ≤ (4 : ℝ) ^ (n + 8) * a ^ d * (1 + |τ|) ^ (n + 8) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow (by positivity)) (by positivity)
              have hinv_tail : ((1 + |τ|) ^ (n + 8))⁻¹ ≤ (4 : ℝ) ^ (n + 8) * a ^ d * tailL a t := by
                unfold tailL; rw [abs_of_pos htre_pos, inv_eq_one_div, inv_eq_one_div, mul_one_div,
                  div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
              have hsq : 1 + τ ^ 2 ≤ (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ]
              have hK_far : ‖K' τ‖ ≤ C_N * ((4 : ℝ) ^ (n + 8) * a ^ d * tailL a t) * (1 + τ ^ 2)⁻¹ := by
                calc ‖K' τ‖ ≤ C_N / (1 + |τ|) ^ (n + 10) := hK'N τ
                  _ = C_N * ((1 + |τ|) ^ (n + 8))⁻¹ * ((1 + |τ|) ^ 2)⁻¹ := by
                      rw [pow_add (1 + |τ|) (n + 8) 2]; field_simp
                  _ ≤ C_N * ((4 : ℝ) ^ (n + 8) * a ^ d * tailL a t) * (1 + τ ^ 2)⁻¹ :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hinv_tail hCN_nn)
                        (inv_anti₀ (by positivity) hsq) (by positivity) (by positivity)
              have hprod : ‖K' τ‖ * ‖G (t - (τ : ℂ)) - G_p‖ ≤
                  (C_g * a ^ d * tailL a t) * (2 * C_N * (4 : ℝ) ^ (n + 8) * (1 + τ ^ 2)⁻¹) :=
                (mul_le_mul hK_far hG2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
              exact hprod.trans (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_left (by positivity)) (by positivity))
        _ = (C_g * a ^ d * tailL a t) *
              ((2 : ℝ) ^ 8 * I_K + 2 * C_N * (4 : ℝ) ^ (n + 8) * I_sq) := by
            dsimp [maj]
            rw [integral_const_mul, integral_add (hK'n_int.const_mul _)
              (integrable_inv_one_add_sq.const_mul _),
              integral_const_mul, integral_const_mul, hIK']
        _ ≤ (C_Ke * C_g) * a ^ d * tailL a t := by
            have hle : (2 : ℝ) ^ 8 * I_K + 2 * C_N * (4 : ℝ) ^ (n + 8) * I_sq ≤ C_Ke := by
              dsimp [C_Ke]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 8) (add_nonneg hCKv_nn hIK_nn)]
            calc (C_g * a ^ d * tailL a t) * ((2 : ℝ) ^ 8 * I_K + 2 * C_N * (4 : ℝ) ^ (n + 8) * I_sq)
                = ((2 : ℝ) ^ 8 * I_K + 2 * C_N * (4 : ℝ) ^ (n + 8) * I_sq) * (C_g * a ^ d * tailL a t) := by ring
              _ ≤ C_Ke * (C_g * a ^ d * tailL a t) := mul_le_mul_of_nonneg_right hle (by positivity)
              _ = _ := by ring
  refine ⟨hend_p, hend_n, fun t ht hat =>
    hpos_half hg_c hg_b hgp htail_p hK rfl hKN
      (fun hz => hKv ha hb hab hCg hz hg_b) t ht hat, fun t ht hat => ?_⟩
  let K_r : ℝ → ℂ := fun τ => K (-τ)
  let g_r : ℂ → ℂ := fun z => g (-z)
  have hKr : RapidKernel K_r :=
    ⟨hK.1.comp continuous_neg, fun m => by
      obtain ⟨C_m, hCm, hm⟩ := hK.2 m; exact ⟨C_m, hCm, fun τ => by simpa [K_r] using hm (-τ)⟩⟩
  have hIKr : (∫ τ : ℝ, ‖K_r τ‖) = I_K :=
    MeasureTheory.integral_neg_eq_self (fun τ => ‖K τ‖) volume
  have hKr_v : ∀ {w : ℂ}, w ∈ stripS a b → ‖opK K_r g_r w‖ ≤ (C_Kv * C_g) * (rhoS a w) ^ (-d) := by
    intro w hw
    have heq : opK K_r g_r w = opK K g (-w) := by
      unfold opK K_r g_r
      rw [← MeasureTheory.integral_neg_eq_self (fun τ : ℝ => K τ * g (-w - (τ : ℂ))) volume]
      exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; congr 2; push_cast; ring)
    have hrho_neg : rhoS a (-w) = rhoS a w := by unfold rhoS; simp
    rw [heq]; exact (hKv ha hb hab hCg (by simpa [stripS] using hw) hg_b).trans_eq (by rw [hrho_neg])
  have hm₀_r : (∫ τ : ℝ, K_r τ) = m₀ := MeasureTheory.integral_neg_eq_self K volume
  have hop_eq : opK K g t = opK K_r g_r (-t) := by
    unfold opK K_r g_r
    rw [← MeasureTheory.integral_neg_eq_self (fun τ : ℝ => K τ * g (t - (τ : ℂ))) volume]
    exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; congr 2; push_cast; ring)
  have htail_eq : tailL a (-t) = tailL a t := by unfold tailL; simp
  rw [hop_eq, ← hm₀_r, ← htail_eq]
  exact hpos_half (hg_c.comp continuous_neg.continuousOn fun z hz => by simpa [stripS] using hz)
    (fun z hz => (hg_b (-z) (by simpa [stripS] using hz)).trans_eq (by unfold rhoS; simp))
    hgn
    (fun z hz hzr => (htail_n (-z) (by simpa [stripS] using hz) (by simpa using hzr)).trans_eq
      (by unfold tailL; simp))
    hKr hIKr (fun τ => by simpa [K_r] using hKN (-τ)) hKr_v
    (-t) (by simpa [stripS] using ht) (by simpa using hat)

theorem conv_strip_taylor2_bound {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_K2 : ℝ, 0 ≤ C_K2 ∧ ∀ {a b C_2 : ℝ} {g g' g'' : ℂ → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ C_2 →
      ContinuousOn g (stripS a b) → ContinuousOn g' (stripS a b) → ContinuousOn g'' (stripS a b) →
      (∀ z ∈ openStripS a b, HasDerivAt g (g' z) z ∧ HasDerivAt g' (g'' z) z) →
      (∀ u ∈ stripS a b, ‖g'' u‖ ≤ C_2 * (rhoS a u) ^ (-(d + 2)) * tailL a u) →
      ∀ t ∈ stripS a b,
        ‖∫ τ : ℝ, K τ * (g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t)‖ ≤
          (C_K2 * C_2) * (rhoS a t) ^ (-(d + 2)) * tailL a t := by
  have hint := integrable_rapidKernel_mul_rpow hK (by linarith : 0 ≤ d + 12)
  refine ⟨∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 12),
    integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro a b C_2 g g' g'' ha ha1 hb hab hC2 hgc hg'c _ hgd hg''
  have hdiff2_open : ∀ t ∈ openStripS a b, ∀ τ : ℝ,
      ‖g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t‖ ≤
        (C_2 * (rhoS a t) ^ (-(d + 2)) * tailL a t) * (1 + |τ|) ^ (d + 12) := by
    intro t ht_o τ
    have ht : t ∈ stripS a b := (openStripS_props ha hab).2.2.2.2 ht_o
    have hsub_o : ∀ σ : ℝ, t - (σ : ℂ) ∈ openStripS a b := fun σ => by
      rw [mem_openStripS] at ht_o ⊢; simpa using ht_o
    let M : ℝ := C_2 * (rhoS a t) ^ (-(d + 2)) * tailL a t * (1 + |τ|) ^ (d + 10)
    have hM_nn : 0 ≤ M := by
      dsimp [M]; exact mul_nonneg (mul_nonneg (mul_nonneg hC2
        (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le) (by positivity)
    have hM_b : ∀ σ ∈ [[(0 : ℝ), τ]], ‖g'' (t - (σ : ℂ))‖ ≤ M := fun σ hσ => by
      have hσ_abs : |σ| ≤ |τ| := abs_le_of_mem_uIcc_zero hσ
      have htσ := sub_real_mem_stripS ht σ
      have hr_pos := rhoS_pos ha hb hab ht
      have hrho_r : (rhoS a (t - (σ : ℂ))) ^ (-(d + 2)) ≤ (1 + |τ|) ^ (d + 2) * (rhoS a t) ^ (-(d + 2)) := by
        have h1 : rhoS a t / (1 + |σ|) ≤ rhoS a (t - (σ : ℂ)) :=
          (div_le_iff₀' (by positivity)).mpr (rhoS_translate_le ha hb ht σ)
        have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by positivity)) h1 (by linarith : -(d + 2) ≤ 0)
        rw [Real.div_rpow hr_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |σ|), neg_neg, mul_comm] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by positivity))
      have htail_r : tailL a (t - (σ : ℂ)) ≤ (1 + |τ|) ^ 8 * tailL a t :=
        (tailL_translate_le ha.le ha1 t σ).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 8) (tailL_pos ha.le t).le)
      have hp10 : (1 + |τ|) ^ (d + 2) * (1 + |τ|) ^ 8 = (1 + |τ|) ^ (d + 10) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
      calc ‖g'' (t - (σ : ℂ))‖ ≤ C_2 * (rhoS a (t - (σ : ℂ))) ^ (-(d + 2)) * tailL a (t - (σ : ℂ)) := hg'' _ htσ
        _ ≤ C_2 * ((1 + |τ|) ^ (d + 2) * (rhoS a t) ^ (-(d + 2))) * ((1 + |τ|) ^ 8 * tailL a t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrho_r hC2) htail_r (tailL_pos ha.le _).le (by positivity)
        _ = M := by dsimp [M]; rw [← hp10]; ring
    let h : ℝ → ℂ := fun x => g (t - (x : ℂ)) - g t + (x : ℂ) * g' t
    let h' : ℝ → ℂ := fun x => -g' (t - (x : ℂ)) + g' t
    have hdh : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
      have h1 : HasDerivAt (fun s : ℝ => g (t - (s : ℂ))) (-g' (t - (x : ℂ))) x :=
        (((hgd _ (hsub_o x)).1.scomp x ((Complex.ofRealCLM.hasDerivAt (x := x)).const_sub t))).congr_deriv
          (by simp [smul_eq_mul])
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * g' t) (g' t) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (g' t)
      exact ((h1.sub_const (g t)).add h2).congr_deriv (by dsimp [h'])
    have hdh' : ∀ x : ℝ, HasDerivAt h' (g'' (t - (x : ℂ))) x := fun x => by
      have h1 : HasDerivAt (fun s : ℝ => g' (t - (s : ℂ))) (-g'' (t - (x : ℂ))) x :=
        (((hgd _ (hsub_o x)).2.scomp x ((Complex.ofRealCLM.hasDerivAt (x := x)).const_sub t))).congr_deriv
          (by simp [smul_eq_mul])
      exact (h1.neg.add_const (g' t)).congr_deriv (by ring)
    have hb_h' : ∀ x ∈ [[(0 : ℝ), τ]], ‖h' x‖ ≤ M * |τ| := fun x hx => by
      have hsub_u : [[(0 : ℝ), x]] ⊆ [[(0 : ℝ), τ]] := by
        rcases le_total (0 : ℝ) τ with h0 | h0
        · rw [uIcc_of_le h0] at hx ⊢; rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
        · rw [uIcc_of_ge h0] at hx ⊢; rw [uIcc_of_ge hx.2]; exact Icc_subset_Icc hx.1 le_rfl
      have hm1 := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun σ _ => (hdh' σ).hasDerivWithinAt) (fun σ hσ => hM_b σ (hsub_u hσ)) left_mem_uIcc right_mem_uIcc
      rw [show h' 0 = 0 by simp [h'], sub_zero, Real.norm_eq_abs, sub_zero] at hm1
      exact hm1.trans (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero hx) hM_nn)
    have hm2 := (convex_uIcc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hdh x).hasDerivWithinAt) hb_h' left_mem_uIcc right_mem_uIcc
    rw [show h 0 = 0 by simp [h], sub_zero, Real.norm_eq_abs, sub_zero] at hm2
    have hp12 : (1 + |τ|) ^ (d + 10) * (1 + |τ|) ^ 2 = (1 + |τ|) ^ (d + 12) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
    calc ‖h τ‖ ≤ (M * |τ|) * |τ| := hm2
      _ ≤ M * (1 + |τ|) ^ 2 := by
          have : |τ| * |τ| ≤ (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ]
          calc (M * |τ|) * |τ| = M * (|τ| * |τ|) := by ring
            _ ≤ M * (1 + |τ|) ^ 2 := mul_le_mul_of_nonneg_left this hM_nn
      _ = (C_2 * (rhoS a t) ^ (-(d + 2)) * tailL a t) * (1 + |τ|) ^ (d + 12) := by
          dsimp [M]; rw [← hp12]; ring
  have hopen_case : ∀ t ∈ openStripS a b,
      ‖∫ τ : ℝ, K τ * (g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t)‖ ≤
        ((∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 12)) * C_2) * (rhoS a t) ^ (-(d + 2)) * tailL a t := by
    intro t ht_o
    calc ‖∫ τ : ℝ, K τ * (g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t)‖
        ≤ ∫ τ : ℝ, ‖K τ * (g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ : ℝ, (C_2 * (rhoS a t) ^ (-(d + 2)) * tailL a t) * (‖K τ‖ * (1 + |τ|) ^ (d + 12)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hint.const_mul _) (Eventually.of_forall fun τ => ?_)
          dsimp only; rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hdiff2_open t ht_o τ) (norm_nonneg _)).trans_eq (by ring)
      _ = _ := by rw [integral_const_mul]; ring
  have hL_cont : ContinuousOn
      (fun t => ‖∫ τ : ℝ, K τ * (g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t)‖) (stripS a b) := by
    refine continuous_norm.comp_continuousOn fun t₀ ht₀ => ?_
    rw [ContinuousWithinAt]
    have hpt_all : ∀ t ∈ stripS a b, ∀ τ : ℝ,
        ‖g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t‖ ≤ C_2 * (1 + |τ|) ^ (d + 12) := by
      intro t ht τ
      refine le_on_stripS_of_openStripS ha hab
        (continuous_norm.comp_continuousOn (((hgc.comp (continuous_id.sub continuous_const).continuousOn
          fun z hz => sub_real_mem_stripS hz τ).sub hgc).add (hg'c.const_mul (τ : ℂ))))
        continuousOn_const (fun z hz_o => ?_) t ht
      have hz : z ∈ stripS a b := (openStripS_props ha hab).2.2.2.2 hz_o
      have hr1 : 1 ≤ rhoS a z := hb.trans (b_le_rhoS ha hab hz)
      have hf1 : (rhoS a z) ^ (-(d + 2)) * tailL a z ≤ 1 :=
        (mul_le_mul (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (by linarith))
          (tailL_le_one ha.le z) (tailL_pos ha.le z).le (by positivity)).trans_eq (by rw [Real.one_rpow, mul_one])
      refine (hdiff2_open z hz_o τ).trans ?_
      calc (C_2 * (rhoS a z) ^ (-(d + 2)) * tailL a z) * (1 + |τ|) ^ (d + 12)
          = (C_2 * ((rhoS a z) ^ (-(d + 2)) * tailL a z)) * (1 + |τ|) ^ (d + 12) := by ring
        _ ≤ (C_2 * 1) * (1 + |τ|) ^ (d + 12) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 hC2) (by positivity)
        _ = C_2 * (1 + |τ|) ^ (d + 12) := by ring
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun τ => C_2 * (‖K τ‖ * (1 + |τ|) ^ (d + 12))) ?_ ?_ (hint.const_mul C_2) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hc1 : Continuous (fun τ : ℝ => g (t - (τ : ℂ)) - g t + (τ : ℂ) * g' t) :=
        ((hgc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => sub_real_mem_stripS ht τ).sub continuous_const).add
          (Complex.continuous_ofReal.mul continuous_const)
      exact (hK.1.mul hc1).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun τ => by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hpt_all t ht τ) (norm_nonneg _)).trans_eq (by ring)
    · refine Eventually.of_forall fun τ => ?_
      have hsh : Continuous (fun t : ℂ => t - (τ : ℂ)) := continuous_id.sub continuous_const
      have h1 : Tendsto (fun t : ℂ => g (t - (τ : ℂ))) (𝓝[stripS a b] t₀) (𝓝 (g (t₀ - (τ : ℂ)))) :=
        (hgc _ (sub_real_mem_stripS ht₀ τ)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hsh.tendsto t₀).mono_left nhdsWithin_le_nhds)
            (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => sub_real_mem_stripS ht τ))
      exact (((h1.sub (hgc t₀ ht₀).tendsto).add ((hg'c t₀ ht₀).tendsto.const_mul (τ : ℂ)))).const_mul (K τ)
  have hR_cont : ContinuousOn
      (fun t => ((∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 12)) * C_2) * (rhoS a t) ^ (-(d + 2)) * tailL a t)
      (stripS a b) := by
    have hrho_c : Continuous (rhoS a) :=
      continuous_const.min ((continuous_const.sub (continuous_abs.comp Complex.continuous_im)).add
        (continuous_abs.comp Complex.continuous_re))
    have htail_c : Continuous (tailL a) :=
      ((continuous_const.add (continuous_const.mul (continuous_abs.comp Complex.continuous_re))).pow 8).inv₀
        fun x => by dsimp; have : 0 ≤ a * |x.re| := mul_nonneg ha.le (abs_nonneg _); positivity
    refine ((continuousOn_const.mul ?_).mul htail_c.continuousOn)
    exact fun t ht => (ContinuousAt.rpow_const hrho_c.continuousAt
      (Or.inl (rhoS_pos ha hb hab ht).ne')).continuousWithinAt
  exact le_on_stripS_of_openStripS ha hab hL_cont hR_cont hopen_case

end R01
end Splitting
end SmallParameterStandardMap
