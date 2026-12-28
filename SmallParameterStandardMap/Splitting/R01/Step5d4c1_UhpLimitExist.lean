module

public import SmallParameterStandardMap.Splitting.R01.Step5c_TShiftLimit
public import SmallParameterStandardMap.Splitting.R01.Step5d4b_StripFullFixedPoint

@[expose] public section

/-!
# `R01` Stage 5d (Part 4c1): Subsequence-Free `a → 0⁺` UHP Limit `(u0Sol, u0Sol', v0Sol)`

For fixed `P : ModifiedKernelPack eps` and `b ≥ max b_u b_v`:
1. `tShift_eventually_rho0`: eventually as `a → 0⁺`, `tShift a b s ∈ stripS a b` and
   `rhoS a (tShift a b s) = rho0 b s`.
2. `tendsto_conv_strip_tShift_bounded`: bounded-family `a → 0⁺` limit of `opK` and `opB` on
   `tShift a b s`.
3. `tendsto_vSol_tShift_of_uLim`: subsequence-free `a → 0⁺` convergence of `vSol P a (U a)` to
   `v0Sol P b u0` via uniform `2 * (1/2)^k` Picard contraction.
4. `tendsto_uSol_vSol_tShift`: subsequence-free `a → 0⁺` convergence of `(uSol, uSol', vSol)` at
   `tShift a b s` to `(u0Sol, u0Sol', v0Sol)` for all `s ∈ uhp`, with weighted `O_d` UHP bounds
   and exact UHP fixed-point equations.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ## 1. `tShift` asymptotics and bounded convolution limits -/

lemma tShift_eventually_rho0 {b : ℝ} {s : ℂ} (hb : 1 ≤ b) (hs : s ∈ uhp) :
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      0 < a ∧ a ≤ 1 ∧ a * b ≤ 1 / 2 ∧ tShift a b s ∈ stripS a b ∧
      rhoS a (tShift a b s) = rho0 b s := by
  have hs_im : 0 ≤ s.im := hs
  have hpos : 0 < min 1 (min (1 / (2 * b)) (min (1 / (rho0 b s + 1)) (Real.pi / (2 * (2 * b + s.im + 1))))) := by
    have : 0 < rho0 b s := by unfold rho0; linarith [abs_nonneg s.re]
    positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
  have ha1 : a ≤ 1 := (ha_ub.trans_le (min_le_left _ _)).le
  have hab : a * b ≤ 1 / 2 :=
    (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le.trans_eq (by ring))
  have ha_rho : a * (rho0 b s + 1) < 1 :=
    (lt_div_iff₀ (by unfold rho0; linarith [abs_nonneg s.re])).mp
      (ha_ub.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have ha_pi : a * (2 * (2 * b + s.im + 1)) < Real.pi :=
    (lt_div_iff₀ (by positivity : 0 < 2 * (2 * b + s.im + 1))).mp
      (ha_ub.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hH : 2 * b + s.im < Real.pi / (2 * a) := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
  have ht_im_neg : (tShift a b s).im ≤ 0 := by rw [(tShift_re_im a b s).2]; linarith
  have ht_mem : tShift a b s ∈ stripS a b := by
    rw [mem_stripS, (tShift_re_im a b s).2, abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨ha0, ha1, hab, ht_mem, ?_⟩
  unfold rhoS rho0
  rw [(tShift_re_im a b s).1, abs_of_nonpos ht_im_neg, (tShift_re_im a b s).2]
  have hsimp : Real.pi / (2 * a) - -(s.im - (Real.pi / (2 * a) - b)) + |s.re| = b + s.im + |s.re| := by ring
  rw [hsimp]; apply min_eq_right
  rw [le_div_iff₀ ha0]; unfold rho0 at ha_rho; linarith

lemma tendsto_conv_strip_tShift_bounded {K : ℝ → ℂ} {b M : ℝ} {g : ℝ → ℂ → ℂ} {g0 : ℂ → ℂ} {s : ℂ}
    (hK : RapidKernel K) (hb : 1 ≤ b) (_hM : 0 ≤ M) (hs : s ∈ uhp)
    (hg_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ContinuousOn (g a) (stripS a b) ∧
      ∀ u ∈ stripS a b, ‖g a u‖ ≤ M)
    (hg_lim : ∀ w ∈ uhp, Tendsto (fun a : ℝ => g a (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 (g0 w))) :
    Tendsto (fun a : ℝ => opK K (g a) (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (opK K g0 s)) := by
  have hint_K : Integrable (fun τ : ℝ => M * ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using (integrable_rapidKernel_mul_rpow hK le_rfl).const_mul M
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun τ => M * ‖K τ‖) ?_ ?_ hint_K ?_
  · filter_upwards [hg_ev, tShift_eventually_rho0 hb hs] with a ⟨hgc, _⟩ ⟨_, _, _, hs_mem, _⟩
    exact (hK.1.mul (hgc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
      fun τ => sub_real_mem_stripS hs_mem τ)).aestronglyMeasurable
  · filter_upwards [hg_ev, tShift_eventually_rho0 hb hs] with a ⟨_, hgb⟩ ⟨_, _, _, hs_mem, _⟩
    exact Eventually.of_forall fun τ => by
      rw [norm_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hgb _ (sub_real_mem_stripS hs_mem τ)) (norm_nonneg _)
  · refine Eventually.of_forall fun τ => ?_
    have hw : s - (τ : ℂ) ∈ uhp := by simpa [uhp] using hs
    have hsh : ∀ a : ℝ, tShift a b s - (τ : ℂ) = tShift a b (s - (τ : ℂ)) := fun a => by unfold tShift; ring
    simpa only [hsh] using (hg_lim _ hw).const_mul (K τ)

lemma tendsto_opB_strip_tShift_bounded {eps b M : ℝ} (P : ModifiedKernelPack eps)
    {F : ℝ → ℂ → ZMod 3 → ℂ} {F0 : ℂ → ZMod 3 → ℂ} {s : ℂ}
    (hb : 1 ≤ b) (hM : 0 ≤ M) (hs : s ∈ uhp)
    (hF_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), (∀ r, ContinuousOn (fun z => F a z r) (stripS a b)) ∧
      ∀ u ∈ stripS a b, ∀ r, ‖F a u r‖ ≤ M)
    (hF_lim : ∀ w ∈ uhp, ∀ r, Tendsto (fun a : ℝ => F a (tShift a b w) r) (𝓝[>] (0 : ℝ)) (𝓝 (F0 w r)))
    (r : ZMod 3) :
    Tendsto (fun a : ℝ => opB P (F a) (tShift a b s) r) (𝓝[>] (0 : ℝ)) (𝓝 (opB P F0 s r)) := by
  have hm_lim : ∀ l : ZMod 3, Tendsto (fun a : ℝ => opK (P.K_B l) (fun z => mode3 (F a z) l) (tShift a b s))
      (𝓝[>] (0 : ℝ)) (𝓝 (opK (P.K_B l) (fun z => mode3 (F0 z) l) s)) := fun l => by
    refine tendsto_conv_strip_tShift_bounded (P.rapid_B l) hb hM hs ?_ ?_
    · filter_upwards [hF_ev] with a ⟨hFc, hFb⟩
      refine ⟨(((hFc 0).const_mul _).add ((hFc 1).const_mul _) |>.add ((hFc 2).const_mul _)).div_const 3,
        fun u hu => norm_mode3_le (hFb u hu) l⟩
    · intro w hw; unfold mode3
      exact ((((hF_lim w hw 0).const_mul _).add ((hF_lim w hw 1).const_mul _)).add
        ((hF_lim w hw 2).const_mul _)).div_const 3
  unfold opB synth3
  exact (((hm_lim 0).const_mul _).add ((hm_lim 1).const_mul _)).add ((hm_lim 2).const_mul _)

lemma tendsto_expSignF_tShift {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : s ∈ uhp) :
    Tendsto (fun a : ℝ => expSignF 1 a (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (zPowUhp b s)) ∧
    Tendsto (fun a : ℝ => expSignF (-1) a (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  let ⟨h1, h2⟩ := tendsto_exp_fStrip_tShift hb hs; ⟨by simpa [expSignF] using h1, by simpa [expSignF] using h2⟩
/-! ## 2. Subsequence-free UHP limit `v0Sol` of `vSol` given a limit `u0` -/
noncomputable def gLim0 (b : ℝ) (u : ℂ → ℂ) (v : ℂ → ZMod 3 → ℂ) (s : ℂ) (r : ZMod 3) : ℂ :=
  eMode3 r * zPowUhp b s * Complex.exp (Complex.I * (u s + v s r))

private lemma tendsto_forcePair_tShift {b : ℝ} {U : ℝ → UJet} {v : ℝ → ℂ → ZMod 3 → ℂ}
    {u0 : ℂ → ℂ} {v0 : ℂ → ZMod 3 → ℂ} {w : ℂ} (hb0 : 0 < b) (hw : w ∈ uhp) (l : ZMod 3)
    (hu : Tendsto (fun a : ℝ => (U a).1 (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 (u0 w)))
    (hv : Tendsto (fun a : ℝ => v a (tShift a b w) l) (𝓝[>] (0 : ℝ)) (𝓝 (v0 w l))) :
    Tendsto (fun a : ℝ => forcePair (ampA a (U a) (tShift a b w)) (ampB a (U a) (tShift a b w)) l
      (v a (tShift a b w) l)) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * gLim0 b u0 v0 w l)) := by
  have hA : Tendsto (fun a : ℝ => ampA a (U a) (tShift a b w)) (𝓝[>] (0 : ℝ))
      (𝓝 (zPowUhp b w * Complex.exp (Complex.I * u0 w))) := by
    unfold ampA expSignU
    simpa using (tendsto_expSignF_tShift hb0 hw).1.mul
      ((Complex.continuous_exp.tendsto _).comp (hu.const_mul (((1 : ℝ) : ℂ) * Complex.I)))
  have hB : Tendsto (fun a : ℝ => ampB a (U a) (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    unfold ampB expSignU
    simpa using (tendsto_expSignF_tShift hb0 hw).2.mul
      ((Complex.continuous_exp.tendsto _).comp (hu.const_mul (((-1 : ℝ) : ℂ) * Complex.I)))
  have ht := (((hA.const_mul (eMode3 l)).mul
    ((Complex.continuous_exp.tendsto _).comp (hv.const_mul Complex.I))).sub
    ((hB.const_mul (eMode3 (-l))).mul
      ((Complex.continuous_exp.tendsto _).comp (hv.const_mul (-Complex.I))))).const_mul Complex.I
  have heq : Complex.I * (eMode3 l * (zPowUhp b w * Complex.exp (Complex.I * u0 w)) * Complex.exp (Complex.I * v0 w l) -
      eMode3 (-l) * 0 * Complex.exp (-Complex.I * v0 w l)) = Complex.I * gLim0 b u0 v0 w l := by
    unfold gLim0; rw [mul_zero, zero_mul, sub_zero,
      show Complex.I * (u0 w + v0 w l) = Complex.I * u0 w + Complex.I * v0 w l by ring, Complex.exp_add]; ring
  rwa [heq] at ht

noncomputable def v0Step {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (u : ℂ → ℂ)
    (v : ℂ → ZMod 3 → ℂ) (s : ℂ) (r : ZMod 3) : ℂ := -opB P (fun w l => Complex.I * gLim0 b u v w l) s r
noncomputable def v0Iter {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (u : ℂ → ℂ) : ℕ → ℂ → ZMod 3 → ℂ
  | 0 => fun _ _ => 0
  | k + 1 => v0Step P b u (v0Iter P b u k)
noncomputable def v0Sol {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (u : ℂ → ℂ) (s : ℂ) (r : ZMod 3) : ℂ :=
  limUnder atTop (fun k => v0Iter P b u k s r)

lemma tendsto_limit_of_uniform_geom {X : Type*} {f : ℝ → ℕ → X → ℂ} {f0 : ℕ → X → ℂ}
    {g : ℝ → X → ℂ} {C : ℝ} (hC : 0 < C)
    (hiter_lim : ∀ k x, Tendsto (fun a : ℝ => f a k x) (𝓝[>] (0 : ℝ)) (𝓝 (f0 k x)))
    (hgeom : ∀ k x, ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ‖g a x - f a k x‖ ≤ C * (1 / 2) ^ k) :
    ∀ x, Tendsto (fun k => f0 k x) atTop (𝓝 (limUnder atTop (fun k => f0 k x))) ∧
      Tendsto (fun a : ℝ => g a x) (𝓝[>] (0 : ℝ)) (𝓝 (limUnder atTop (fun k => f0 k x))) ∧
      ∀ k, ‖limUnder atTop (fun m => f0 m x) - f0 k x‖ ≤ C * (1 / 2) ^ k := by
  intro x
  have hdiff_k : ∀ k n : ℕ, ‖f0 n x - f0 k x‖ ≤ C * (1 / 2) ^ n + C * (1 / 2) ^ k := fun k n => by
    have hlim := ((hiter_lim n x).sub (hiter_lim k x)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [hgeom k x, hgeom n x] with a hk hn
    calc ‖f a n x - f a k x‖ ≤ ‖f a n x - g a x‖ + ‖g a x - f a k x‖ := norm_sub_le_norm_sub_add_norm_sub _ (g a x) _
      _ = ‖g a x - f a n x‖ + ‖g a x - f a k x‖ := by rw [norm_sub_rev]
      _ ≤ C * (1 / 2) ^ n + C * (1 / 2) ^ k := add_le_add hn hk
  have hc : CauchySeq (fun k => f0 k x) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < 2 * C)) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    calc ‖f0 m x - f0 n x‖ ≤ C * (1 / 2) ^ m + C * (1 / 2) ^ n := hdiff_k n m
      _ ≤ C * (1 / 2) ^ N + C * (1 / 2) ^ N := add_le_add (mul_le_mul_of_nonneg_left h1 hC.le) (mul_le_mul_of_nonneg_left h2 hC.le)
      _ = (2 * C) * (1 / 2) ^ N := by ring
      _ < ε := (mul_lt_mul_of_pos_left hN (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hL_eq : limUnder atTop (fun k => f0 k x) = L := hL.limUnder_eq
  have hL_k : ∀ k, ‖L - f0 k x‖ ≤ C * (1 / 2) ^ k := fun k => by
    have hto0 : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n + C * (1 / 2) ^ k) atTop (𝓝 (C * 0 + C * (1 / 2) ^ k)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C).add tendsto_const_nhds
    rw [mul_zero, zero_add] at hto0
    exact le_of_tendsto_of_tendsto' (hL.sub_const (f0 k x)).norm hto0 fun n => hdiff_k k n
  refine ⟨by rwa [hL_eq], ?_, by simpa [hL_eq] using hL_k⟩
  rw [hL_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < 3 * C)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hCK : C * (1 / 2) ^ K < ε / 3 := by
    have := (mul_lt_mul_of_pos_left hK (by linarith : 0 < 3 * C)).trans_eq (mul_div_cancel₀ ε (by linarith))
    linarith
  have hfl := Metric.tendsto_nhds.mp (hiter_lim K x) (ε / 3) (by positivity)
  filter_upwards [hfl, hgeom K x] with a hfa hga
  rw [dist_eq_norm] at hfa ⊢
  calc ‖g a x - L‖ ≤ ‖g a x - f a K x‖ + ‖f a K x - f0 K x‖ + ‖f0 K x - L‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (f0 K x) _).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (f a K x) _) le_rfl)
    _ ≤ C * (1 / 2) ^ K + ‖f a K x - f0 K x‖ + C * (1 / 2) ^ K := by
        rw [norm_sub_rev (f0 K x) L]; linarith [hL_k K]
    _ < ε := by linarith

theorem tendsto_vSol_tShift_of_uLim {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_v C_v : ℝ, 1024 ≤ b_v ∧ 1 ≤ C_v ∧ ∀ {b R_u : ℝ} {U : ℝ → UJet} {u0 : ℂ → ℂ},
      b_v ≤ b → 0 ≤ R_u → R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
      (∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), MemUBall a b R_u (U a)) →
      (∀ s ∈ uhp, Tendsto (fun a : ℝ => (U a).1 (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (u0 s))) →
      ∀ s ∈ uhp, ∀ r : ZMod 3,
        Tendsto (fun a : ℝ => vSol P a (U a) (tShift a b s) r) (𝓝[>] (0 : ℝ)) (𝓝 (v0Sol P b u0 s r)) ∧
        ‖v0Sol P b u0 s r‖ ≤ 1 ∧
        ‖v0Sol P b u0 s r‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) ∧
        avg3 (v0Sol P b u0 s) = 0 ∧
        v0Sol P b u0 s r = v0Step P b u0 (v0Sol P b u0) s r := by
  obtain ⟨b_v, C_v, hbv1024, hCv1, hv_all⟩ := vSol_exists_endVal_and_symm P
  refine ⟨b_v, C_v, hbv1024, hCv1, ?_⟩
  intro b R_u U u0 hb hRu hsmall hU_ev hu_lim
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  have ha_small : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a * b ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * b))] with a ⟨ha0, ha_ub⟩
    exact ⟨ha0, (le_div_iff₀ (by linarith)).mp (ha_ub.le.trans_eq (by ring))⟩
  have hfp_le3 : ∀ {A B w : ℂ} {M : ℝ} (r : ZMod 3), ‖A‖ ≤ M → ‖B‖ ≤ M → ‖w‖ ≤ 3 →
      ‖forcePair A B r w‖ ≤ 1200 * M := fun {A B w M} r hA hB hw => by
    have hbe : ∀ u : ℂ, ‖u‖ ≤ 3 → ‖Complex.exp u‖ ≤ 600 := fun u hu => by
      have h1 := expRem2_bounds_and_lip.1 hu; unfold expRem2 at h1
      have h2 : ‖Complex.exp u‖ ≤ ‖Complex.exp u - 1 - u‖ + ‖(1 : ℂ) + u‖ := by
        simpa [sub_sub] using norm_add_le (Complex.exp u - (1 + u)) (1 + u)
      have h3 : ‖(1 : ℂ) + u‖ ≤ 4 := (norm_add_le _ _).trans (by simp; linarith)
      nlinarith [norm_nonneg u]
    unfold forcePair; rw [norm_mul, Complex.norm_I, one_mul]
    have hp : ‖eMode3 r * A * Complex.exp (Complex.I * w)‖ ≤ 600 * M := by
      rw [norm_mul, norm_mul, norm_eMode3, one_mul]
      exact (mul_le_mul hA (hbe _ (by rw [norm_mul, Complex.norm_I, one_mul]; exact hw)) (norm_nonneg _)
        ((norm_nonneg A).trans hA)).trans_eq (mul_comm _ _)
    have hm : ‖eMode3 (-r) * B * Complex.exp (-Complex.I * w)‖ ≤ 600 * M := by
      rw [norm_mul, norm_mul, norm_eMode3, one_mul]
      exact (mul_le_mul hB (hbe _ (by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hw)) (norm_nonneg _)
        ((norm_nonneg B).trans hB)).trans_eq (mul_comm _ _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hiter_bd : ∀ k : ℕ, ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      (∀ r, ContinuousOn (fun z => vIter P a (U a) k z r) (stripS a b)) ∧
      ∀ z ∈ stripS a b, ∀ r, ‖vIter P a (U a) k z r‖ ≤ 3 := by
    intro k; induction k with
    | zero =>
      exact Eventually.of_forall fun a => ⟨fun _ => continuousOn_const, fun _ _ _ => by simp [vIter]⟩
    | succ k ih =>
      filter_upwards [ih, hU_ev, ha_small] with a ⟨hvc, hvb⟩ hUa ⟨ha0, hab⟩
      have hAB := ampA_ampB_jet2 ha0 hb1 hab hRu hsmall
      have hfp_c : ∀ s, ContinuousOn (fun z => forcePair (ampA a (U a) z) (ampB a (U a) z) s (vIter P a (U a) k z s)) (stripS a b) := fun s =>
        continuousOn_const.mul ((((hAB.1.cont hUa).1.const_mul _).mul
          (Complex.continuous_exp.comp_continuousOn ((hvc s).const_mul Complex.I))).sub
          (((hAB.2.cont hUa).1.const_mul _).mul
            (Complex.continuous_exp.comp_continuousOn ((hvc s).const_mul (-Complex.I)))))
      have hfp_b : ∀ z ∈ stripS a b, ∀ s, ‖forcePair (ampA a (U a) z) (ampB a (U a) z) s (vIter P a (U a) k z s)‖ ≤ 1200 * C_amp := fun z hz s => by
        have hr := Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha0 hab hz)) (by norm_num : -((2 : ℝ) / 3) ≤ 0)
        exact hfp_le3 s ((hAB.1.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr))
          ((hAB.2.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr)) (hvb z hz s)
      have hmode_c : ∀ l : ZMod 3, ContinuousOn (fun t => opK (P.K_B l)
          (fun z => mode3 (fun s => forcePair (ampA a (U a) z) (ampB a (U a) z) s (vIter P a (U a) k z s)) l) t) (stripS a b) := fun l => by
        have hmc : ContinuousOn (fun z => mode3 (fun s => forcePair (ampA a (U a) z) (ampB a (U a) z) s (vIter P a (U a) k z s)) l) (stripS a b) :=
          ((((hfp_c 0).const_mul _).add ((hfp_c 1).const_mul _) |>.add ((hfp_c 2).const_mul _)).div_const 3)
        have hK_int : Integrable (fun τ : ℝ => (1200 * C_amp) * ‖P.K_B l τ‖) volume := by
          simpa [Real.rpow_zero, mul_one] using (integrable_rapidKernel_mul_rpow (P.rapid_B l) le_rfl).const_mul (1200 * C_amp)
        intro t₀ ht₀; rw [ContinuousWithinAt]; unfold opK
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun τ => (1200 * C_amp) * ‖P.K_B l τ‖) ?_ ?_ hK_int ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ((P.rapid_B l).1.mul (hmc.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Eventually.of_forall fun τ => by
            rw [norm_mul, mul_comm (1200 * C_amp)]
            exact mul_le_mul_of_nonneg_left (norm_mode3_le (hfp_b _ (sub_real_mem_stripS ht τ)) l) (norm_nonneg _)
        · exact Eventually.of_forall fun τ =>
            ((hmc _ (sub_real_mem_stripS ht₀ τ)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (((continuous_id.sub continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds)
                (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => sub_real_mem_stripS ht τ))).const_mul (P.K_B l τ)
      refine ⟨fun r => ((((hmode_c 0).const_mul _).add ((hmode_c 1).const_mul _)).add ((hmode_c 2).const_mul _)).neg, fun z hz r => ?_⟩
      have h1 := ((hv_all ha0 hb hab hRu hsmall).2 hUa).1 z hz r
      have h2 := ((hv_all ha0 hb hab hRu hsmall).2 hUa).2.1 (k + 1) z hz r
      have hp1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc ‖vIter P a (U a) (k + 1) z r‖
          = ‖vSol P a (U a) z r - (vSol P a (U a) z r - vIter P a (U a) (k + 1) z r)‖ := by ring_nf
        _ ≤ ‖vSol P a (U a) z r‖ + ‖vSol P a (U a) z r - vIter P a (U a) (k + 1) z r‖ := norm_sub_le _ _
        _ ≤ 1 + 2 * (1 / 2) ^ (k + 1) := add_le_add h1 h2
        _ ≤ 3 := by linarith
  have hiter_lim : ∀ k : ℕ, ∀ s ∈ uhp, ∀ r : ZMod 3,
      Tendsto (fun a : ℝ => vIter P a (U a) k (tShift a b s) r) (𝓝[>] (0 : ℝ)) (𝓝 (v0Iter P b u0 k s r)) := by
    intro k; induction k with
    | zero => intro _ _ _; exact tendsto_const_nhds
    | succ k ih =>
      intro s hs r
      have hfp_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
          (∀ l, ContinuousOn (fun z => forcePair (ampA a (U a) z) (ampB a (U a) z) l (vIter P a (U a) k z l)) (stripS a b)) ∧
          ∀ z ∈ stripS a b, ∀ l, ‖forcePair (ampA a (U a) z) (ampB a (U a) z) l (vIter P a (U a) k z l)‖ ≤ 1200 * C_amp := by
        filter_upwards [hiter_bd k, hU_ev, ha_small] with a ⟨hvc, hvb⟩ hUa ⟨ha0, hab⟩
        have hAB := ampA_ampB_jet2 ha0 hb1 hab hRu hsmall
        refine ⟨fun l => continuousOn_const.mul ((((hAB.1.cont hUa).1.const_mul _).mul
            (Complex.continuous_exp.comp_continuousOn ((hvc l).const_mul Complex.I))).sub
            (((hAB.2.cont hUa).1.const_mul _).mul
              (Complex.continuous_exp.comp_continuousOn ((hvc l).const_mul (-Complex.I))))),
          fun z hz l => ?_⟩
        have hr := Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha0 hab hz)) (by norm_num : -((2 : ℝ) / 3) ≤ 0)
        exact hfp_le3 l ((hAB.1.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr))
          ((hAB.2.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr)) (hvb z hz l)
      exact (tendsto_opB_strip_tShift_bounded P hb1 (by positivity) hs hfp_ev
        (fun w hw l => tendsto_forcePair_tShift hb0 hw l (hu_lim w hw) (ih w hw l)) r).neg
  -- Pass to `v0Sol` via `tendsto_limit_of_uniform_geom`
  have hv_lim_all := tendsto_limit_of_uniform_geom (X := { p : ℂ × ZMod 3 // p.1 ∈ uhp })
    (f := fun a k p => vIter P a (U a) k (tShift a b p.1.1) p.1.2)
    (f0 := fun k p => v0Iter P b u0 k p.1.1 p.1.2)
    (g := fun a p => vSol P a (U a) (tShift a b p.1.1) p.1.2) (C := 2) (by norm_num)
    (fun k p => hiter_lim k p.1.1 p.2 p.1.2)
    (fun k p => by
      filter_upwards [hU_ev, tShift_eventually_rho0 hb1 p.2] with a hUa ⟨ha0, _, hab, hs_mem, _⟩
      exact ((hv_all ha0 hb hab hRu hsmall).2 hUa).2.1 k _ hs_mem p.1.2)
  intro s hs r
  have hv_lim : ∀ w ∈ uhp, ∀ l, Tendsto (fun a : ℝ => vSol P a (U a) (tShift a b w) l) (𝓝[>] (0 : ℝ)) (𝓝 (v0Sol P b u0 w l)) :=
    fun w hw l => (hv_lim_all ⟨(w, l), hw⟩).2.1
  have hv_b1 : ‖v0Sol P b u0 s r‖ ≤ 1 :=
    le_of_tendsto (hv_lim s hs r).norm (by
      filter_upwards [hU_ev, tShift_eventually_rho0 hb1 hs] with a hUa ⟨ha0, _, hab, hs_mem, _⟩
      exact ((hv_all ha0 hb hab hRu hsmall).2 hUa).1 _ hs_mem r)
  have hv_br : ‖v0Sol P b u0 s r‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) :=
    le_of_tendsto (hv_lim s hs r).norm (by
      filter_upwards [hU_ev, tShift_eventually_rho0 hb1 hs] with a hUa ⟨ha0, _, hab, hs_mem, hrho⟩
      have h := ((hv_all ha0 hb hab hRu hsmall).1 r).val hUa _ hs_mem
      rwa [hrho] at h)
  have hv_avg : avg3 (v0Sol P b u0 s) = 0 := by
    have hlim : Tendsto (fun a : ℝ => avg3 (vSol P a (U a) (tShift a b s))) (𝓝[>] (0 : ℝ)) (𝓝 (avg3 (v0Sol P b u0 s))) :=
      (((hv_lim s hs 0).add (hv_lim s hs 1)).add (hv_lim s hs 2)).div_const 3
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU_ev, tShift_eventually_rho0 hb1 hs] with a hUa ⟨ha0, _, hab, hs_mem, _⟩
    exact (((hv_all ha0 hb hab hRu hsmall).2 hUa).2.2.2.1 _ hs_mem).symm
  have hv_fix : v0Sol P b u0 s r = v0Step P b u0 (v0Sol P b u0) s r := by
    have hfp_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        (∀ l, ContinuousOn (fun z => forcePair (ampA a (U a) z) (ampB a (U a) z) l (vSol P a (U a) z l)) (stripS a b)) ∧
        ∀ z ∈ stripS a b, ∀ l, ‖forcePair (ampA a (U a) z) (ampB a (U a) z) l (vSol P a (U a) z l)‖ ≤ 8 * C_amp := by
      filter_upwards [hU_ev, ha_small] with a hUa ⟨ha0, hab⟩
      have hAB := ampA_ampB_jet2 ha0 hb1 hab hRu hsmall
      have hv_ev := (hv_all ha0 hb hab hRu hsmall).1
      refine ⟨fun l => continuousOn_const.mul ((((hAB.1.cont hUa).1.const_mul _).mul
          (Complex.continuous_exp.comp_continuousOn (((hv_ev l).cont hUa).const_mul Complex.I))).sub
          (((hAB.2.cont hUa).1.const_mul _).mul
            (Complex.continuous_exp.comp_continuousOn (((hv_ev l).cont hUa).const_mul (-Complex.I))))),
        fun z hz l => ?_⟩
      have hr := Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha0 hab hz)) (by norm_num : -((2 : ℝ) / 3) ≤ 0)
      have hA := (hAB.1.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr)
      have hB := (hAB.2.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr)
      exact (norm_forcePair_le (((hv_all ha0 hb hab hRu hsmall).2 hUa).1 z hz l)).trans (by linarith)
    have hrhs := (tendsto_opB_strip_tShift_bounded P hb1 (by positivity) hs hfp_ev
      (fun w hw l => tendsto_forcePair_tShift hb0 hw l (hu_lim w hw) (hv_lim w hw l)) r).neg
    have hcongr : Tendsto (fun a : ℝ => vSol P a (U a) (tShift a b s) r) (𝓝[>] (0 : ℝ))
        (𝓝 (v0Step P b u0 (v0Sol P b u0) s r)) := by
      refine hrhs.congr' ?_
      filter_upwards [hU_ev, tShift_eventually_rho0 hb1 hs] with a hUa ⟨ha0, _, hab, hs_mem, _⟩
      exact (((hv_all ha0 hb hab hRu hsmall).2 hUa).2.2.1 _ hs_mem r).symm
    exact tendsto_nhds_unique (hv_lim s hs r) hcongr
  exact ⟨hv_lim s hs r, hv_b1, hv_br, hv_avg, hv_fix⟩

/-! ## 3. Subsequence-free UHP limit `(u0Sol, u0Sol', v0Sol)` of the full strip fixed point -/

noncomputable def forceMean0 {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (u : ℂ → ℂ) (s : ℂ) : ℂ :=
  avg3 (fun r => Complex.I * gLim0 b u (v0Sol P b u) s r)
noncomputable def rhsU0 {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (u : ℂ → ℂ) (s : ℂ) : ℂ :=
  -(opM P (forceMean0 P b u) s - (Complex.I / 6) * (zPowUhp b s * Complex.exp (Complex.I * u s)) ^ 3) -
    (Complex.I / 6) * (zPowUhp b s) ^ 3 * expRem2 (3 * Complex.I * u s)
noncomputable def u0Iter {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | m + 1 => scalarGreenUhp b (rhsU0 P b (u0Iter P b m))
noncomputable def u0Iter' {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | m + 1 => scalarGreenUhpDeriv b (rhsU0 P b (u0Iter P b m))
noncomputable def u0Sol {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (s : ℂ) : ℂ := limUnder atTop (fun m => u0Iter P b m s)
noncomputable def u0Sol' {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (s : ℂ) : ℂ := limUnder atTop (fun m => u0Iter' P b m s)

theorem tendsto_uSol_vSol_tShift {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_0 R_u C_v C_rhs : ℝ, 1024 ≤ b_0 ∧ 1 ≤ R_u ∧ 1 ≤ C_v ∧ 0 ≤ C_rhs ∧
      R_u * b_0 ^ (-(4 : ℝ) / 3) ≤ 1 ∧
      ∀ {b : ℝ}, b_0 ≤ b → ∀ s ∈ uhp,
        Tendsto (fun a : ℝ => (uSol P a).1 (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (u0Sol P b s)) ∧
        Tendsto (fun a : ℝ => (uSol P a).2.1 (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (u0Sol' P b s)) ∧
        ‖u0Sol P b s‖ ≤ R_u * (rho0 b s) ^ (-(4 : ℝ) / 3) ∧
        ‖u0Sol' P b s‖ ≤ R_u * (rho0 b s) ^ (-(7 : ℝ) / 3) ∧
        ‖rhsU0 P b (u0Sol P b) s‖ ≤ C_rhs * (rho0 b s) ^ (-(10 : ℝ) / 3) ∧
        u0Sol P b s = scalarGreenUhp b (rhsU0 P b (u0Sol P b)) s ∧
        u0Sol' P b s = scalarGreenUhpDeriv b (rhsU0 P b (u0Sol P b)) s ∧
        ∀ r : ZMod 3,
          Tendsto (fun a : ℝ => vSol P a (uSol P a) (tShift a b s) r) (𝓝[>] (0 : ℝ))
            (𝓝 (v0Sol P b (u0Sol P b) s r)) ∧
          ‖v0Sol P b (u0Sol P b) s r‖ ≤ 1 ∧
          ‖v0Sol P b (u0Sol P b) s r‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) ∧
          avg3 (v0Sol P b (u0Sol P b) s) = 0 ∧
          v0Sol P b (u0Sol P b) s r = v0Step P b (u0Sol P b) (v0Sol P b (u0Sol P b)) s r := by
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, C_v, hbv1024, hCv1, hv_lim_thm⟩ := tendsto_vSol_tShift_of_uLim P
  obtain ⟨b_v2, _, _, _, hv_all2⟩ := vSol_exists_endVal_and_symm P
  obtain ⟨b_m, C_m, hbm1024, hCm1, hrem_all⟩ := remMean_spec_and_symmetries P
  let b_0 : ℝ := max b_u (max b_v (max b_v2 b_m))
  let C_rhs : ℝ := C_m + C_sr * R_u ^ 2
  have hb01024 : 1024 ≤ b_0 := hbu1024.trans (le_max_left _ _)
  have hsmall_0 : R_u * b_0 ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_left _ _) (by norm_num)) (by linarith)).trans hsmall_u
  have hCsr_nn : 0 ≤ C_sr := by unfold C_sr C_amp; positivity
  refine ⟨b_0, R_u, C_v, C_rhs, hb01024, hRu1, hCv1, by positivity, hsmall_0, ?_⟩
  intro b hb
  have hbu : b_u ≤ b := (le_max_left _ _).trans hb; have hbv : b_v ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbv2 : b_v2 ≤ b := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb
  have hbm : b_m ≤ b := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hsmall : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb (by norm_num)) (by linarith)).trans hsmall_0
  have ha_small : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ a * b ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min 1 (1 / (2 * b)))] with a ⟨ha0, ha_ub⟩
    exact ⟨ha0, (ha_ub.trans_le (min_le_left _ _)).le,
      (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le (min_le_right _ _)).le.trans_eq (by ring))⟩
  have hrhs_single : ∀ {a : ℝ} {Ua : UJet}, 0 < a → a * b ≤ 1 / 2 → MemUBall a b R_u Ua →
      (∀ z ∈ stripS a b, Ua.1 (-z) = -Ua.1 z) → (∀ x : ℝ, (Ua.1 (x : ℂ)).im = 0) →
      ContinuousOn (rhsU P a Ua) (stripS a b) ∧ DifferentiableOn ℂ (rhsU P a Ua) (openStripS a b) ∧
      (∀ t ∈ stripS a b, rhsU P a Ua (-t) = -rhsU P a Ua t) ∧
      (∀ x : ℝ, (rhsU P a Ua (x : ℂ)).im = 0) ∧
      (∀ t ∈ stripS a b, ‖rhsU P a Ua t‖ ≤ C_rhs * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) := by
    intro a Ua ha0 hab hUa hoddU hrealU
    obtain ⟨hrem_sv, hrem_sym⟩ := hrem_all ha0 hbm hab (by linarith) hsmall
    obtain ⟨hsr_v, _⟩ := sinRem_bounds_and_symm ha0 hb1 hab (by linarith) hsmall
    obtain ⟨hrem_o, hrem_r⟩ := hrem_sym hUa hoddU fun x => Complex.conj_eq_iff_im.mpr (hrealU x)
    obtain ⟨hsr_c, hsr_d, hsr_b, hsr_o, hsr_r⟩ := hsr_v hUa
    refine ⟨(hrem_sv.cont hUa).neg.add hsr_c, (hrem_sv.diff hUa).neg.add hsr_d,
      fun t ht => by unfold rhsU; rw [hrem_o t ht, hsr_o hoddU t ht]; ring,
      fun x => by unfold rhsU; rw [Complex.add_im, Complex.neg_im, hrem_r x, hsr_r hrealU x]; norm_num,
      fun t ht => ?_⟩
    unfold rhsU
    have h1 := hrem_sv.val hUa t ht; rw [show -((10 : ℝ) / 3) = -(10 : ℝ) / 3 by ring] at h1
    have h2 := (hsr_b t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hb1.trans (b_le_rhoS ha0 hab ht)) (by norm_num : -(14 : ℝ) / 3 ≤ -(10 : ℝ) / 3))
      (by positivity)) (tailL_pos ha0.le t).le)
    refine (norm_add_le _ _).trans ?_; rw [norm_neg]; exact (add_le_add h1 h2).trans_eq (by dsimp [C_rhs]; ring)
  have hstep_lim : ∀ {U : ℝ → UJet} {u0 : ℂ → ℂ},
      (∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), MemUBall a b R_u (U a) ∧
        (∀ z ∈ stripS a b, (U a).1 (-z) = -(U a).1 z) ∧ (∀ x : ℝ, ((U a).1 (x : ℂ)).im = 0)) →
      (∀ s ∈ uhp, Tendsto (fun a : ℝ => (U a).1 (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (u0 s))) →
      ∀ s ∈ uhp,
        Tendsto (fun a : ℝ => rhsU P a (U a) (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (rhsU0 P b u0 s)) ∧
        ‖rhsU0 P b u0 s‖ ≤ C_rhs * (rho0 b s) ^ (-(10 : ℝ) / 3) ∧
        Tendsto (fun a : ℝ => (uStep P a (U a)).1 (tShift a b s)) (𝓝[>] (0 : ℝ))
          (𝓝 (scalarGreenUhp b (rhsU0 P b u0) s)) ∧
        Tendsto (fun a : ℝ => (uStep P a (U a)).2.1 (tShift a b s)) (𝓝[>] (0 : ℝ))
          (𝓝 (scalarGreenUhpDeriv b (rhsU0 P b u0) s)) := by
    intro U u0 hU_ev hu_lim
    have hU_mem_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), MemUBall a b R_u (U a) := hU_ev.mono fun _ h => h.1
    have hv_l := hv_lim_thm hbv (by linarith) hsmall hU_mem_ev hu_lim
    have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
    have hfm_lim : ∀ w ∈ uhp, Tendsto (fun a : ℝ => forceMean P a (U a) (tShift a b w))
        (𝓝[>] (0 : ℝ)) (𝓝 (forceMean0 P b u0 w)) := fun w hw => by
      have hpt := fun l => tendsto_forcePair_tShift hb0 hw l (hu_lim w hw) (hv_l w hw l).1
      unfold forceMean forceMean0 avg3; exact ((hpt 0).add (hpt 1) |>.add (hpt 2)).div_const 3
    have hfm_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        ContinuousOn (forceMean P a (U a)) (stripS a b) ∧
        ∀ z ∈ stripS a b, ‖forceMean P a (U a) z‖ ≤ 8 * C_amp := by
      filter_upwards [hU_mem_ev, ha_small] with a hUa ⟨ha0, _, hab⟩
      have hAB := ampA_ampB_jet2 ha0 hb1 hab (by linarith) hsmall
      have hv_ev := (hv_all2 ha0 hbv2 hab (by linarith) hsmall).1
      have hfp_c : ∀ l, ContinuousOn (fun z => forcePair (ampA a (U a) z) (ampB a (U a) z) l (vSol P a (U a) z l)) (stripS a b) := fun l =>
        continuousOn_const.mul ((((hAB.1.cont hUa).1.const_mul _).mul
          (Complex.continuous_exp.comp_continuousOn (((hv_ev l).cont hUa).const_mul Complex.I))).sub
          (((hAB.2.cont hUa).1.const_mul _).mul
            (Complex.continuous_exp.comp_continuousOn (((hv_ev l).cont hUa).const_mul (-Complex.I)))))
      refine ⟨(((hfp_c 0).add (hfp_c 1)).add (hfp_c 2)).div_const 3, fun z hz => ?_⟩
      have hr := Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha0 hab hz)) (by norm_num : -((2 : ℝ) / 3) ≤ 0)
      have hb_l : ∀ l, ‖forcePair (ampA a (U a) z) (ampB a (U a) z) l (vSol P a (U a) z l)‖ ≤ 8 * C_amp := fun l => by
        have hA := (hAB.1.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr)
        have hB := (hAB.2.val hUa z hz).1.trans (mul_le_of_le_one_right hCamp_nn hr)
        exact (norm_forcePair_le (((hv_all2 ha0 hbv2 hab (by linarith) hsmall).2 hUa).1 z hz l)).trans (by linarith)
      dsimp [forceMean, avg3]; rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
      linarith [norm_add3_le (forcePair (ampA a (U a) z) (ampB a (U a) z) 0 (vSol P a (U a) z 0))
        (forcePair (ampA a (U a) z) (ampB a (U a) z) 1 (vSol P a (U a) z 1))
        (forcePair (ampA a (U a) z) (ampB a (U a) z) 2 (vSol P a (U a) z 2)), hb_l 0, hb_l 1, hb_l 2]
    have hrhs_lim : ∀ w ∈ uhp, Tendsto (fun a : ℝ => rhsU P a (U a) (tShift a b w))
        (𝓝[>] (0 : ℝ)) (𝓝 (rhsU0 P b u0 w)) := fun w hw => by
      have hM_l := tendsto_conv_strip_tShift_bounded P.rapid_M hb1 (by positivity) hw hfm_ev hfm_lim
      have hA_lim : Tendsto (fun a : ℝ => ampA a (U a) (tShift a b w)) (𝓝[>] (0 : ℝ))
          (𝓝 (zPowUhp b w * Complex.exp (Complex.I * u0 w))) := by
        unfold ampA expSignU
        simpa using (tendsto_expSignF_tShift hb0 hw).1.mul
          ((Complex.continuous_exp.tendsto _).comp ((hu_lim w hw).const_mul (((1 : ℝ) : ℂ) * Complex.I)))
      have hB_lim : Tendsto (fun a : ℝ => ampB a (U a) (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        unfold ampB expSignU
        simpa using (tendsto_expSignF_tShift hb0 hw).2.mul
          ((Complex.continuous_exp.tendsto _).comp ((hu_lim w hw).const_mul (((-1 : ℝ) : ℂ) * Complex.I)))
      have hcm_l : Tendsto (fun a : ℝ => cubicMain a (U a) (tShift a b w)) (𝓝[>] (0 : ℝ))
          (𝓝 ((Complex.I / 6) * (zPowUhp b w * Complex.exp (Complex.I * u0 w)) ^ 3)) := by
        have ht := ((hA_lim.pow 3).sub (hB_lim.pow 3)).const_mul (Complex.I / 6)
        rw [zero_pow (by norm_num), sub_zero] at ht
        refine ht.congr' ?_
        filter_upwards [ha_small] with a ⟨ha0, _, _⟩
        exact (cubicMain_eq_amp ha0 (U a) (tShift a b w)).symm
      have hsr_l : Tendsto (fun a : ℝ => sinRem a (U a) (tShift a b w)) (𝓝[>] (0 : ℝ))
          (𝓝 (-(Complex.I / 6) * (zPowUhp b w) ^ 3 * expRem2 (3 * Complex.I * u0 w))) := by
        have hcont_er : Continuous expRem2 := (Complex.continuous_exp.sub continuous_const).sub continuous_id
        have ht1 := ((tendsto_expSignF_tShift hb0 hw).1.pow 3).mul
          ((hcont_er.tendsto _).comp ((hu_lim w hw).const_mul (3 * Complex.I)))
        have ht2 := ((tendsto_expSignF_tShift hb0 hw).2.pow 3).mul
          ((hcont_er.tendsto _).comp ((hu_lim w hw).const_mul (-3 * Complex.I)))
        have ht := (ht1.sub ht2).const_mul (-(Complex.I / 6))
        rw [zero_pow (by norm_num), zero_mul, sub_zero, ← mul_assoc] at ht
        refine ht.congr' ?_
        filter_upwards [ha_small] with a ⟨ha0, _, _⟩
        exact (sinRem_eq_expRem2 ha0 (U a) (tShift a b w)).symm
      have hall := (hM_l.sub hcm_l).neg.add hsr_l
      have heq : -(opK P.K_M (forceMean0 P b u0) w - (Complex.I / 6) * (zPowUhp b w * Complex.exp (Complex.I * u0 w)) ^ 3) +
          -(Complex.I / 6) * (zPowUhp b w) ^ 3 * expRem2 (3 * Complex.I * u0 w) = rhsU0 P b u0 w := by
        unfold rhsU0 opM; ring
      rwa [heq] at hall
    have hrhs_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        ContinuousOn (rhsU P a (U a)) (stripS a b) ∧ DifferentiableOn ℂ (rhsU P a (U a)) (openStripS a b) ∧
        (∀ t ∈ stripS a b, rhsU P a (U a) (-t) = -rhsU P a (U a) t) ∧
        (∀ x : ℝ, (rhsU P a (U a) (x : ℂ)).im = 0) ∧
        (∀ t ∈ stripS a b, ‖rhsU P a (U a) t‖ ≤ C_rhs * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) := by
      filter_upwards [hU_ev, ha_small] with a ⟨hUa, hoddU, hrealU⟩ ⟨ha0, _, hab⟩
      exact hrhs_single ha0 hab hUa hoddU hrealU
    have hG_l := tendsto_scalarGreenStrip_tShift hb1 (by positivity) hrhs_ev hrhs_lim
    intro s hs
    have hrhs_b : ‖rhsU0 P b u0 s‖ ≤ C_rhs * (rho0 b s) ^ (-(10 : ℝ) / 3) :=
      le_of_tendsto (hrhs_lim s hs).norm (by
        filter_upwards [hrhs_ev, tShift_eventually_rho0 hb1 hs] with a ⟨_, _, _, _, hbd⟩ ⟨ha0, _, hab, hs_mem, hrho⟩
        have hnn : 0 ≤ C_rhs * (rhoS a (tShift a b s)) ^ (-(10 : ℝ) / 3) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (rhoS_pos ha0 hb1 hab hs_mem).le _)
        have h := (hbd _ hs_mem).trans (mul_le_of_le_one_right hnn (tailL_le_one ha0.le _))
        rwa [hrho] at h)
    exact ⟨hrhs_lim s hs, hrhs_b, (hG_l s hs).1, (hG_l s hs).2⟩
  have hu_iter_props : ∀ m : ℕ,
      (∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), MemUBall a b R_u (uIter P a m) ∧
        (∀ z ∈ stripS a b, (uIter P a m).1 (-z) = -(uIter P a m).1 z) ∧
        (∀ x : ℝ, ((uIter P a m).1 (x : ℂ)).im = 0)) ∧
      (∀ s ∈ uhp, Tendsto (fun a : ℝ => (uIter P a m).1 (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (u0Iter P b m s)) ∧
        Tendsto (fun a : ℝ => (uIter P a m).2.1 (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (u0Iter' P b m s))) := by
    intro m; induction m with
    | zero =>
      refine ⟨?_, fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩
      filter_upwards [ha_small] with a ⟨ha0, _, hab⟩
      exact ⟨((hu_all ha0 hbu hab).2.2.1 0).1, fun _ _ => by simp [uIter], fun _ => by simp [uIter]⟩
    | succ m ih =>
      have hl := hstep_lim ih.1 fun s hs => (ih.2 s hs).1
      refine ⟨?_, fun s hs => ⟨(hl s hs).2.2.1, (hl s hs).2.2.2⟩⟩
      filter_upwards [ih.1, ha_small] with a ⟨hUa, hoddU, hrealU⟩ ⟨ha0, ha1, hab⟩
      obtain ⟨hc, hd, ho, hr, hbd⟩ := hrhs_single ha0 hab hUa hoddU hrealU
      obtain ⟨_, _, hG_spec⟩ := scalarGreenStrip_spec
      obtain ⟨_, _, _, hso, hsr, _, _⟩ := hG_spec ha0 ha1 hb1 hab (by positivity) hc hd ho hr hbd
      exact ⟨((hu_all ha0 hbu hab).2.2.1 (m + 1)).1, fun z hz => (hso z hz).1, fun x => (hsr x).1⟩
  -- Pass `m → ∞` via `tendsto_limit_of_uniform_geom`
  have hu0_lim := tendsto_limit_of_uniform_geom (X := { s : ℂ // s ∈ uhp })
    (f := fun a m s => (uIter P a m).1 (tShift a b s.1))
    (f0 := fun m s => u0Iter P b m s.1)
    (g := fun a s => (uSol P a).1 (tShift a b s.1)) (C := 2 * R_u) (by linarith)
    (fun m s => ((hu_iter_props m).2 s.1 s.2).1)
    (fun m s => by
      filter_upwards [tShift_eventually_rho0 hb1 s.2] with a ⟨ha0, _, hab, hs_mem, _⟩
      have h := (((hu_all ha0 hbu hab).2.2.1 m).2 _ hs_mem).1
      have hr := Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha0 hab hs_mem)) (by norm_num : -(4 : ℝ) / 3 ≤ 0)
      have hnn : 0 ≤ 2 * R_u * (1 / 2) ^ m * (rhoS a (tShift a b s.1)) ^ (-(4 : ℝ) / 3) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (rhoS_pos ha0 hb1 hab hs_mem).le _)
      exact (h.trans (mul_le_of_le_one_right hnn (tailL_le_one ha0.le _))).trans
        (mul_le_of_le_one_right (by positivity) hr))
  have hu1_lim := tendsto_limit_of_uniform_geom (X := { s : ℂ // s ∈ uhp })
    (f := fun a m s => (uIter P a m).2.1 (tShift a b s.1))
    (f0 := fun m s => u0Iter' P b m s.1)
    (g := fun a s => (uSol P a).2.1 (tShift a b s.1)) (C := 2 * R_u) (by linarith)
    (fun m s => ((hu_iter_props m).2 s.1 s.2).2)
    (fun m s => by
      filter_upwards [tShift_eventually_rho0 hb1 s.2] with a ⟨ha0, _, hab, hs_mem, _⟩
      have h := (((hu_all ha0 hbu hab).2.2.1 m).2 _ hs_mem).2.1
      have hr := Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha0 hab hs_mem)) (by norm_num : -(7 : ℝ) / 3 ≤ 0)
      have hnn : 0 ≤ 2 * R_u * (1 / 2) ^ m * (rhoS a (tShift a b s.1)) ^ (-(7 : ℝ) / 3) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (rhoS_pos ha0 hb1 hab hs_mem).le _)
      exact (h.trans (mul_le_of_le_one_right hnn (tailL_le_one ha0.le _))).trans
        (mul_le_of_le_one_right (by positivity) hr))
  have hu_sol_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), MemUBall a b R_u (uSol P a) ∧
      (∀ z ∈ stripS a b, (uSol P a).1 (-z) = -(uSol P a).1 z) ∧
      (∀ x : ℝ, ((uSol P a).1 (x : ℂ)).im = 0) := by
    filter_upwards [ha_small] with a ⟨ha0, _, hab⟩
    have h := hu_all ha0 hbu hab
    exact ⟨h.1, h.2.2.2.2.1, fun x => (h.2.2.2.2.2.1 x).1⟩
  have hsol_step := hstep_lim (u0 := u0Sol P b) hu_sol_ev fun s hs => (hu0_lim ⟨s, hs⟩).2.1
  have hv_sol := hv_lim_thm hbv (by linarith) hsmall (hu_sol_ev.mono fun _ h => h.1)
    (u0 := u0Sol P b) fun s hs => (hu0_lim ⟨s, hs⟩).2.1
  intro s hs
  have h0_l := (hu0_lim ⟨s, hs⟩).2.1
  have h1_l := (hu1_lim ⟨s, hs⟩).2.1
  have hb0_s : ‖u0Sol P b s‖ ≤ R_u * (rho0 b s) ^ (-(4 : ℝ) / 3) :=
    le_of_tendsto h0_l.norm (by
      filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, hrho⟩
      have hnn := mul_nonneg (by positivity : 0 ≤ R_u) (Real.rpow_nonneg (rhoS_pos ha0 hb1 hab hs_mem).le (-(4 : ℝ) / 3))
      have h := ((hu_all ha0 hbu hab).1.2.2.2.2 _ hs_mem).1.trans (mul_le_of_le_one_right hnn (tailL_le_one ha0.le _))
      rwa [hrho] at h)
  have hb1_s : ‖u0Sol' P b s‖ ≤ R_u * (rho0 b s) ^ (-(7 : ℝ) / 3) :=
    le_of_tendsto h1_l.norm (by
      filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, hrho⟩
      have hnn := mul_nonneg (by positivity : 0 ≤ R_u) (Real.rpow_nonneg (rhoS_pos ha0 hb1 hab hs_mem).le (-(7 : ℝ) / 3))
      have h := ((hu_all ha0 hbu hab).1.2.2.2.2 _ hs_mem).2.1.trans (mul_le_of_le_one_right hnn (tailL_le_one ha0.le _))
      rwa [hrho] at h)
  have hfix0 : u0Sol P b s = scalarGreenUhp b (rhsU0 P b (u0Sol P b)) s :=
    tendsto_nhds_unique h0_l ((hsol_step s hs).2.2.1.congr' (by
      filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, _⟩
      exact ((hu_all ha0 hbu hab).2.2.2.1 _ hs_mem).1.symm))
  have hfix1 : u0Sol' P b s = scalarGreenUhpDeriv b (rhsU0 P b (u0Sol P b)) s :=
    tendsto_nhds_unique h1_l ((hsol_step s hs).2.2.2.congr' (by
      filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, _⟩
      exact ((hu_all ha0 hbu hab).2.2.2.1 _ hs_mem).2.1.symm))
  exact ⟨h0_l, h1_l, hb0_s, hb1_s, (hsol_step s hs).2.1, hfix0, hfix1, hv_sol s hs⟩

end R01
end Splitting
end SmallParameterStandardMap
