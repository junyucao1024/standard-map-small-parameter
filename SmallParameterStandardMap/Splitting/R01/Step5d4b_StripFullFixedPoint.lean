module

public import SmallParameterStandardMap.Splitting.R01.Step5d4a_StripSinAndGreen

@[expose] public section

/-!
# `R01` Stage 5d (Part 4b): Full Strip Fixed Point `(uSol, vSol)` and Real Frozen Comparison

For fixed `P : ModifiedKernelPack eps`:
1. `uSol_exists_and_eq`: constructs `b_u ≥ 1024`, `R_u ≥ 1`, Picard iterates `uIter P a m`, and
   solution `uSol P a : UJet` uniformly for all `b ≥ b_u` and `0 < a` with `a * b ≤ 1 / 2`,
   proving `MemUBall a b R_u (uSol P a)`, geometric Picard convergence
   `HasDiffU a b (2 * R_u * (1/2)^m) (uSol P a) (uIter P a m)`, fixed-point equations, odd/real
   symmetries, `(uSol P a).1 0 = 0`, and the exact modified mean-mode ODE
   `(fStrip a + (uSol P a).1)'' = opM P (forceMean P a (uSol P a))` on `openStripS a b`.
2. `vSol_sub_vFrozen_real_bound`: real-line frozen periodic comparison (`R01` L201):
   `‖vSol P a U x r - vFrozen (2 * a^(2/3)) (fStrip a x + U.1 x) r‖ ≤ C_vf * a^(5/3)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ## 1. Full strip contraction `uStep`, Picard iterates `uIter`, and solution `uSol` -/

noncomputable def rhsU {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  -remMean P a U t + sinRem a U t

noncomputable def uStep {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (U : UJet) : UJet :=
  (scalarGreenStrip a (rhsU P a U),
   scalarGreenStripDeriv a (rhsU P a U),
   fun t => -(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) *
     scalarGreenStrip a (rhsU P a U) t - rhsU P a U t)

noncomputable def uIter {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) : ℕ → UJet
  | 0 => (fun _ => 0, fun _ => 0, fun _ => 0)
  | m + 1 => uStep P a (uIter P a m)

noncomputable def uSol {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) : UJet :=
  (fun t => limUnder atTop (fun m => (uIter P a m).1 t),
   fun t => limUnder atTop (fun m => (uIter P a m).2.1 t),
   fun t => limUnder atTop (fun m => (uIter P a m).2.2 t))

theorem uSol_exists_and_eq {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_u R_u : ℝ, 1024 ≤ b_u ∧ 1 ≤ R_u ∧ R_u * b_u ^ (-(4 : ℝ) / 3) ≤ 1 ∧
      ∀ {a b : ℝ}, 0 < a → b_u ≤ b → a * b ≤ 1 / 2 →
        MemUBall a b R_u (uSol P a) ∧
        (uSol P a).1 0 = 0 ∧
        (∀ m : ℕ, MemUBall a b R_u (uIter P a m) ∧
          HasDiffU a b (2 * R_u * (1 / 2) ^ m) (uSol P a) (uIter P a m)) ∧
        (∀ t ∈ stripS a b,
          (uSol P a).1 t = (uStep P a (uSol P a)).1 t ∧
          (uSol P a).2.1 t = (uStep P a (uSol P a)).2.1 t ∧
          (uSol P a).2.2 t = (uStep P a (uSol P a)).2.2 t) ∧
        (∀ t ∈ stripS a b, (uSol P a).1 (-t) = -(uSol P a).1 t) ∧
        (∀ x : ℝ, ((uSol P a).1 (x : ℂ)).im = 0 ∧ ((uSol P a).2.1 (x : ℂ)).im = 0) ∧
        (∀ t ∈ openStripS a b,
          HasDerivAt (fun z => fStrip a z + (uSol P a).1 z) (phiStrip a t + (uSol P a).2.1 t) t ∧
          HasDerivAt (fun z => phiStrip a z + (uSol P a).2.1 z) (opM P (forceMean P a (uSol P a)) t) t) := by
  obtain ⟨C_G, hCG_pos, hG_spec⟩ := scalarGreenStrip_spec
  obtain ⟨b_m, C_m, hbm1024, hCm1, hrem_all⟩ := remMean_spec_and_symmetries P
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  have hCsr_nn : 0 ≤ C_sr := by unfold C_sr; positivity
  let R_u : ℝ := max 1 (2 * C_G * C_m)
  have hRu1 : 1 ≤ R_u := le_max_left _ _
  have hRu_ge : 2 * C_G * C_m ≤ R_u := le_max_right _ _
  let b_u : ℝ := max b_m (max (2 * R_u) (max (8 * C_G * (C_m + C_sr * R_u ^ 2 + C_sr * R_u + 1)) 1024))
  have hbu1024 : 1024 ≤ b_u := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbu_ge_bm : b_m ≤ b_u := le_max_left _ _
  have hbu_ge_Ru : 2 * R_u ≤ b_u := (le_max_left _ _).trans (le_max_right _ _)
  have hbu_ge_c : 8 * C_G * (C_m + C_sr * R_u ^ 2 + C_sr * R_u + 1) ≤ b_u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb_rpow_inv : ∀ {b : ℝ}, b_u ≤ b → b ^ (-(4 : ℝ) / 3) ≤ b⁻¹ := fun {b} hb => by
    have hb1 : 1 ≤ b := by linarith
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have hsmall_u : R_u * b_u ^ (-(4 : ℝ) / 3) ≤ 1 := by
    have hb0 : 0 < b_u := by linarith
    calc R_u * b_u ^ (-(4 : ℝ) / 3) ≤ R_u * b_u⁻¹ := mul_le_mul_of_nonneg_left (hb_rpow_inv le_rfl) (by linarith)
      _ ≤ (b_u / 2) * b_u⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hb0.ne']
      _ ≤ 1 := by norm_num
  refine ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, ?_⟩
  intro a b ha hb hab
  have hbm : b_m ≤ b := hbu_ge_bm.trans hb
  have hb1024 : 1024 ≤ b := hbu1024.trans hb
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨ha1, _⟩ := a_rpow_small_of_b_ge_1024 ha hb1024 hab
  have hsmall : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb (by norm_num)) (by linarith)).trans hsmall_u
  obtain ⟨hrem_sv, hrem_sym⟩ := hrem_all ha hbm hab (by linarith) hsmall
  obtain ⟨hsr_val, hsr_lip⟩ := sinRem_bounds_and_symm ha hb1 hab (by linarith) hsmall
  have hmap_const : C_G * (C_m + C_sr * R_u ^ 2 * b ^ (-(4 : ℝ) / 3)) ≤ R_u := by
    have hnn1 : 0 ≤ C_G * (C_m + C_sr * R_u + 1) := by positivity
    have hCG_sr : C_G * (C_sr * R_u ^ 2) ≤ b / 8 := by linarith [hbu_ge_c, hb]
    have h1 : C_G * (C_sr * R_u ^ 2) * b ^ (-(4 : ℝ) / 3) ≤ 1 / 8 := by
      calc _ ≤ C_G * (C_sr * R_u ^ 2) * b⁻¹ := mul_le_mul_of_nonneg_left (hb_rpow_inv hb) (by positivity)
        _ ≤ (b / 8) * b⁻¹ := mul_le_mul_of_nonneg_right hCG_sr (by positivity)
        _ = 1 / 8 := by field_simp [hb0.ne']
    have hcm_ge : (1 / 8 : ℝ) ≤ R_u / 2 := by linarith
    have hcm_half : C_G * C_m ≤ R_u / 2 := by linarith
    calc C_G * (C_m + C_sr * R_u ^ 2 * b ^ (-(4 : ℝ) / 3))
        = C_G * C_m + C_G * (C_sr * R_u ^ 2) * b ^ (-(4 : ℝ) / 3) := by ring
      _ ≤ R_u / 2 + 1 / 8 := add_le_add hcm_half h1
      _ ≤ R_u := by linarith
  have hlip_const : C_G * ((C_m + C_sr * R_u) * b ^ (-(4 : ℝ) / 3)) ≤ 1 / 2 := by
    have hnn1 : 0 ≤ C_G * (C_sr * R_u ^ 2 + 1) := by positivity
    have hCG_l : C_G * (C_m + C_sr * R_u) ≤ b / 8 := by linarith [hbu_ge_c, hb]
    calc _ = (C_G * (C_m + C_sr * R_u)) * b ^ (-(4 : ℝ) / 3) := by ring
      _ ≤ (C_G * (C_m + C_sr * R_u)) * b⁻¹ := mul_le_mul_of_nonneg_left (hb_rpow_inv hb) (by positivity)
      _ ≤ (b / 8) * b⁻¹ := mul_le_mul_of_nonneg_right hCG_l (by positivity)
      _ = 1 / 8 := by field_simp [hb0.ne']
      _ ≤ 1 / 2 := by norm_num
  have hrhs_props : ∀ {U : UJet}, MemUBall a b R_u U →
      (∀ z ∈ stripS a b, U.1 (-z) = -U.1 z) → (∀ x : ℝ, (U.1 (x : ℂ)).im = 0) →
      ContinuousOn (rhsU P a U) (stripS a b) ∧ DifferentiableOn ℂ (rhsU P a U) (openStripS a b) ∧
      (∀ t ∈ stripS a b, rhsU P a U (-t) = -rhsU P a U t) ∧
      (∀ x : ℝ, (rhsU P a U (x : ℂ)).im = 0) ∧
      (∀ t ∈ stripS a b, ‖rhsU P a U t‖ ≤
        (C_m + C_sr * R_u ^ 2 * b ^ (-(4 : ℝ) / 3)) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t) := by
    intro U hU hoddU hrealU
    have hconjU : ∀ x : ℝ, starRingEnd ℂ (U.1 (x : ℂ)) = U.1 (x : ℂ) := fun x =>
      Complex.conj_eq_iff_im.mpr (hrealU x)
    obtain ⟨hrem_o, hrem_r⟩ := hrem_sym hU hoddU hconjU
    obtain ⟨hsr_c, hsr_d, hsr_b, hsr_o, hsr_r⟩ := hsr_val hU
    refine ⟨(hrem_sv.cont hU).neg.add hsr_c, (hrem_sv.diff hU).neg.add hsr_d,
      fun t ht => by unfold rhsU; rw [hrem_o t ht, hsr_o hoddU t ht]; ring,
      fun x => by unfold rhsU; rw [Complex.add_im, Complex.neg_im, hrem_r x, hsr_r hrealU x]; norm_num,
      fun t ht => ?_⟩
    unfold rhsU
    have h1 := hrem_sv.val hU t ht
    rw [show -((10 : ℝ) / 3) = -(10 : ℝ) / 3 by ring] at h1
    have hg := rhoS_rpow_gain ha hb1 hab ht ((10 : ℝ) / 3) (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rw [show -((10 : ℝ) / 3 + 4 / 3) = -(14 : ℝ) / 3 by norm_num,
      show -((10 : ℝ) / 3) = -(10 : ℝ) / 3 by ring,
      show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at hg
    have h2 : ‖sinRem a U t‖ ≤ (C_sr * R_u ^ 2 * b ^ (-(4 : ℝ) / 3)) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t :=
      ((hsr_b t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
        (tailL_pos ha.le t).le)).trans_eq (by ring)
    refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hstep_maps : ∀ {U : UJet}, MemUBall a b R_u U →
      (∀ z ∈ stripS a b, U.1 (-z) = -U.1 z) → (∀ x : ℝ, (U.1 (x : ℂ)).im = 0) →
      MemUBall a b R_u (uStep P a U) ∧ (uStep P a U).1 0 = 0 ∧
      (∀ z ∈ stripS a b, (uStep P a U).1 (-z) = -(uStep P a U).1 z) ∧
      (∀ x : ℝ, ((uStep P a U).1 (x : ℂ)).im = 0 ∧ ((uStep P a U).2.1 (x : ℂ)).im = 0) := by
    intro U hU hoddU hrealU
    obtain ⟨hc, hd, ho, hr, hbd⟩ := hrhs_props hU hoddU hrealU
    obtain ⟨h0, hsc, hs'c, hso, hsr, hsd, hsb⟩ := hG_spec ha ha1 hb1 hab (by positivity) hc hd ho hr hbd
    have hf_cont : ContinuousOn (fStrip a) (stripS a b) := fun t ht =>
      (hasDerivAt_fStrip (stripS_im_lt ha hb1 ht)).continuousAt.continuousWithinAt
    have hs''c : ContinuousOn (uStep P a U).2.2 (stripS a b) :=
      ((continuousOn_const.mul (Complex.continuous_cos.comp_continuousOn (hf_cont.const_mul 3))).mul hsc).sub hc
    refine ⟨⟨hsc, hs'c, hs''c, hsd, fun t ht => ?_⟩, h0, fun z hz => (hso z hz).1, hsr⟩
    obtain ⟨b0, b1, b2⟩ := hsb t ht
    have hr_pos := rhoS_pos ha hb1 hab ht; have ht_nn := (tailL_pos ha.le t).le
    exact ⟨b0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmap_const (Real.rpow_nonneg hr_pos.le _)) ht_nn),
      b1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmap_const (Real.rpow_nonneg hr_pos.le _)) ht_nn),
      b2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmap_const (Real.rpow_nonneg hr_pos.le _)) ht_nn)⟩
  have hstep_contr : ∀ {U₁ U₂ : UJet} {M : ℝ}, MemUBall a b R_u U₁ → MemUBall a b R_u U₂ →
      (∀ z ∈ stripS a b, U₁.1 (-z) = -U₁.1 z) → (∀ x : ℝ, (U₁.1 (x : ℂ)).im = 0) →
      (∀ z ∈ stripS a b, U₂.1 (-z) = -U₂.1 z) → (∀ x : ℝ, (U₂.1 (x : ℂ)).im = 0) →
      0 ≤ M → HasDiffU a b M U₁ U₂ →
      HasDiffU a b ((1 / 2) * M) (uStep P a U₁) (uStep P a U₂) := by
    intro U₁ U₂ M hU₁ hU₂ ho₁ hr₁ ho₂ hr₂ hM hD
    obtain ⟨hc₁, hd₁, hoF₁, hrF₁, hbF₁⟩ := hrhs_props hU₁ ho₁ hr₁
    obtain ⟨hc₂, hd₂, hoF₂, hrF₂, hbF₂⟩ := hrhs_props hU₂ ho₂ hr₂
    let ΔF : ℂ → ℂ := fun z => rhsU P a U₁ z - rhsU P a U₂ z
    have hΔ_b : ∀ t ∈ stripS a b, ‖ΔF t‖ ≤ ((C_m + C_sr * R_u) * b ^ (-(4 : ℝ) / 3) * M) *
        (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := fun t ht => by
      dsimp [ΔF, rhsU]
      rw [show (-remMean P a U₁ t + sinRem a U₁ t) - (-remMean P a U₂ t + sinRem a U₂ t) =
        -(remMean P a U₁ t - remMean P a U₂ t) + (sinRem a U₁ t - sinRem a U₂ t) by ring]
      have hg := rhoS_rpow_gain ha hb1 hab ht ((10 : ℝ) / 3) (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [show -((10 : ℝ) / 3 + 4 / 3) = -(14 : ℝ) / 3 by norm_num,
        show -((10 : ℝ) / 3) = -(10 : ℝ) / 3 by ring,
        show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at hg
      have h1 : ‖remMean P a U₁ t - remMean P a U₂ t‖ ≤
          (C_m * b ^ (-(4 : ℝ) / 3) * M) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t := by
        have hv := hrem_sv.var hU₁ hU₂ hM hD t ht
        rw [show -((10 : ℝ) / 3 + 4 / 3) = -(14 : ℝ) / 3 by norm_num] at hv
        exact (hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
          (tailL_pos ha.le t).le)).trans_eq (by ring)
      have h2 : ‖sinRem a U₁ t - sinRem a U₂ t‖ ≤
          (C_sr * R_u * b ^ (-(4 : ℝ) / 3) * M) * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t :=
        ((hsr_lip hU₁ hU₂ hM hD t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
          (tailL_pos ha.le t).le)).trans_eq (by ring)
      refine (norm_add_le _ _).trans ?_; rw [norm_neg]; exact (add_le_add h1 h2).trans_eq (by ring)
    obtain ⟨_, _, _, _, _, _, hΔb⟩ := hG_spec ha ha1 hb1 hab (by positivity) (hc₁.sub hc₂) (hd₁.sub hd₂)
      (fun t ht => by dsimp [ΔF]; rw [hoF₁ t ht, hoF₂ t ht]; ring)
      (fun x => by dsimp [ΔF]; rw [hrF₁ x, hrF₂ x, sub_self]) hΔ_b
    intro t ht
    obtain ⟨heq0, heq1⟩ := scalarGreenStrip_sub_eq ha ha1 hb1 hab (by positivity) (by positivity)
      hc₁ hc₂ hd₁ hd₂ hoF₁ hoF₂ hrF₁ hrF₂ hbF₁ hbF₂ ht
    obtain ⟨b0, b1, b2⟩ := hΔb t ht
    have hcoeff : C_G * ((C_m + C_sr * R_u) * b ^ (-(4 : ℝ) / 3) * M) ≤ (1 / 2) * M := by
      calc _ = (C_G * ((C_m + C_sr * R_u) * b ^ (-(4 : ℝ) / 3))) * M := by ring
        _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hlip_const hM
    have hr_pos := rhoS_pos ha hb1 hab ht; have ht_nn := (tailL_pos ha.le t).le
    have heq2 : (uStep P a U₁).2.2 t - (uStep P a U₂).2.2 t =
        -(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) * scalarGreenStrip a ΔF t - ΔF t := by
      dsimp [uStep, ΔF]; rw [← heq0]; ring
    refine ⟨?_, ?_, ?_⟩
    · change ‖scalarGreenStrip a (rhsU P a U₁) t - scalarGreenStrip a (rhsU P a U₂) t‖ ≤ _
      rw [heq0]; exact b0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr_pos.le _)) ht_nn)
    · change ‖scalarGreenStripDeriv a (rhsU P a U₁) t - scalarGreenStripDeriv a (rhsU P a U₂) t‖ ≤ _
      rw [heq1]; exact b1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr_pos.le _)) ht_nn)
    · rw [heq2]; exact b2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr_pos.le _)) ht_nn)
  have hiter : ∀ m : ℕ, MemUBall a b R_u (uIter P a m) ∧
      (∀ z ∈ stripS a b, (uIter P a m).1 (-z) = -(uIter P a m).1 z) ∧
      (∀ x : ℝ, ((uIter P a m).1 (x : ℂ)).im = 0 ∧ ((uIter P a m).2.1 (x : ℂ)).im = 0) ∧
      (uIter P a m).1 0 = 0 := by
    intro m; induction m with
    | zero =>
      refine ⟨⟨continuousOn_const, continuousOn_const, continuousOn_const,
        fun _ _ => ⟨hasDerivAt_const _ 0, hasDerivAt_const _ 0⟩, fun t ht => ?_⟩,
        fun _ _ => by simp [uIter], fun _ => by simp [uIter], rfl⟩
      have hr_pos := rhoS_pos ha hb1 hab ht; have ht_nn := (tailL_pos ha.le t).le
      exact ⟨by simp [uIter]; positivity, by simp [uIter]; positivity, by simp [uIter]; positivity⟩
    | succ m ih =>
      obtain ⟨hm, h0, ho, hr⟩ := hstep_maps ih.1 ih.2.1 (fun x => (ih.2.2.1 x).1)
      exact ⟨hm, ho, hr, h0⟩
  have hstep_diff : ∀ m : ℕ, HasDiffU a b (R_u * (1 / 2) ^ m) (uIter P a (m + 1)) (uIter P a m) := by
    intro m; induction m with
    | zero => intro t ht; simpa [uIter] using (hiter 1).1.2.2.2.2 t ht
    | succ m ih =>
      have h := hstep_contr (hiter (m + 1)).1 (hiter m).1 (hiter (m + 1)).2.1
        (fun x => ((hiter (m + 1)).2.2.1 x).1) (hiter m).2.1 (fun x => ((hiter m).2.2.1 x).1)
        (by positivity) ih
      intro t ht; obtain ⟨d0, d1, d2⟩ := h t ht
      have hpow : (1 / 2 : ℝ) * (R_u * (1 / 2) ^ m) = R_u * (1 / 2) ^ (m + 1) := by ring
      rw [hpow] at d0 d1 d2; exact ⟨d0, d1, d2⟩
  have hcauchy_diff : ∀ m n : ℕ, m ≤ n → HasDiffU a b (2 * R_u * (1 / 2) ^ m) (uIter P a n) (uIter P a m) := by
    intro m n hmn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hgeom : ∀ k : ℕ, HasDiffU a b (R_u * (2 * (1 / 2) ^ m - 2 * (1 / 2) ^ (m + k)))
        (uIter P a (m + k)) (uIter P a m) := fun k => by
      induction k with
      | zero => intro t ht; simp
      | succ k ih =>
        intro t ht
        rw [show m + (k + 1) = (m + k) + 1 by omega]
        obtain ⟨a0, a1, a2⟩ := hstep_diff (m + k) t ht
        obtain ⟨b0, b1, b2⟩ := ih t ht
        have heq : R_u * (1 / 2) ^ (m + k) + R_u * (2 * (1 / 2) ^ m - 2 * (1 / 2) ^ (m + k)) =
            R_u * (2 * (1 / 2) ^ m - 2 * (1 / 2) ^ ((m + k) + 1)) := by rw [pow_succ]; ring
        refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ ((uIter P a (m + k)).1 t) _).trans
            ((add_le_add a0 b0).trans_eq (by rw [← heq]; ring)),
          (norm_sub_le_norm_sub_add_norm_sub _ ((uIter P a (m + k)).2.1 t) _).trans
            ((add_le_add a1 b1).trans_eq (by rw [← heq]; ring)),
          (norm_sub_le_norm_sub_add_norm_sub _ ((uIter P a (m + k)).2.2 t) _).trans
            ((add_le_add a2 b2).trans_eq (by rw [← heq]; ring))⟩
    intro t ht; obtain ⟨d0, d1, d2⟩ := hgeom k t ht
    have hle : R_u * (2 * (1 / 2 : ℝ) ^ m - 2 * (1 / 2) ^ (m + k)) ≤ 2 * R_u * (1 / 2) ^ m := by
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (m + k), hRu1]
    have hr_pos := rhoS_pos ha hb1 hab ht; have ht_nn := (tailL_pos ha.le t).le
    exact ⟨d0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr_pos.le _)) ht_nn),
      d1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr_pos.le _)) ht_nn),
      d2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr_pos.le _)) ht_nn)⟩
  have hconv_comp : ∀ (sel : UJet → ℂ → ℂ),
      (∀ m n, m ≤ n → ∀ t ∈ stripS a b, ‖sel (uIter P a n) t - sel (uIter P a m) t‖ ≤ 2 * R_u * (1 / 2) ^ m) →
      TendstoUniformlyOn (fun m t => sel (uIter P a m) t)
        (fun t => limUnder atTop (fun m => sel (uIter P a m) t)) atTop (stripS a b) := by
    intro sel hbd
    have hpt : ∀ t ∈ stripS a b, Tendsto (fun m => sel (uIter P a m) t) atTop
        (𝓝 (limUnder atTop (fun m => sel (uIter P a m) t))) := fun t ht => by
      have hc : CauchySeq (fun m => sel (uIter P a m) t) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < 2 * R_u)) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨N, fun m hm n hn => ?_⟩
        rcases le_total m n with hle | hle
        · rw [dist_comm, dist_eq_norm]
          calc _ ≤ 2 * R_u * (1 / 2) ^ m := hbd m n hle t ht
            _ ≤ 2 * R_u * (1 / 2) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by linarith)
            _ < ε := (mul_lt_mul_of_pos_left hN (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith))
        · rw [dist_eq_norm]
          calc _ ≤ 2 * R_u * (1 / 2) ^ n := hbd n m hle t ht
            _ ≤ 2 * R_u * (1 / 2) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by linarith)
            _ < ε := (mul_lt_mul_of_pos_left hN (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith))
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
      rw [hL.limUnder_eq]; exact hL
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < 2 * R_u)) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm t ht
    rw [dist_eq_norm]
    have hlim := le_of_tendsto ((hpt t ht).sub_const (sel (uIter P a m) t)).norm
      (Filter.eventually_ge_atTop m |>.mono fun n hn => hbd m n hn t ht)
    calc _ ≤ 2 * R_u * (1 / 2) ^ m := hlim
      _ ≤ 2 * R_u * (1 / 2) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by linarith)
      _ < ε := (mul_lt_mul_of_pos_left hN (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith))
  have hunif_bd : ∀ d : ℝ, 0 ≤ d → ∀ t ∈ stripS a b, (rhoS a t) ^ (-d) * tailL a t ≤ 1 := fun d hd t ht =>
    (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans (b_le_rhoS ha hab ht)) (neg_nonpos.mpr hd))
      (tailL_le_one ha.le t) (tailL_pos ha.le t).le zero_le_one).trans_eq (mul_one _)
  have hu0_u : TendstoUniformlyOn (fun m t => (uIter P a m).1 t) (uSol P a).1 atTop (stripS a b) :=
    hconv_comp (fun U => U.1) fun m n hmn t ht => by
      have h := (hcauchy_diff m n hmn t ht).1
      rw [mul_assoc, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((4 : ℝ) / 3) (by norm_num) t ht))
  have hu1_u : TendstoUniformlyOn (fun m t => (uIter P a m).2.1 t) (uSol P a).2.1 atTop (stripS a b) :=
    hconv_comp (fun U => U.2.1) fun m n hmn t ht => by
      have h := (hcauchy_diff m n hmn t ht).2.1
      rw [mul_assoc, show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((7 : ℝ) / 3) (by norm_num) t ht))
  have hu2_u : TendstoUniformlyOn (fun m t => (uIter P a m).2.2 t) (uSol P a).2.2 atTop (stripS a b) :=
    hconv_comp (fun U => U.2.2) fun m n hmn t ht => by
      have h := (hcauchy_diff m n hmn t ht).2.2
      rw [mul_assoc, show -(10 : ℝ) / 3 = -((10 : ℝ) / 3) by ring] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((10 : ℝ) / 3) (by norm_num) t ht))
  have hu0_c : ContinuousOn (uSol P a).1 (stripS a b) :=
    hu0_u.continuousOn (Eventually.of_forall fun m => (hiter m).1.1).frequently
  have hu1_c : ContinuousOn (uSol P a).2.1 (stripS a b) :=
    hu1_u.continuousOn (Eventually.of_forall fun m => (hiter m).1.2.1).frequently
  have hu2_c : ContinuousOn (uSol P a).2.2 (stripS a b) :=
    hu2_u.continuousOn (Eventually.of_forall fun m => (hiter m).1.2.2.1).frequently
  have hsol_mem : MemUBall a b R_u (uSol P a) :=
    ⟨hu0_c, hu1_c, hu2_c,
      fun t ht => ⟨hasDerivAt_of_tendstoUniformlyOn ha hab (fun m => (hiter m).1.2.1)
          (fun m z hz => ((hiter m).1.2.2.2.1 z hz).1) hu0_u hu1_u hu1_c ht,
        hasDerivAt_of_tendstoUniformlyOn ha hab (fun m => (hiter m).1.2.2.1)
          (fun m z hz => ((hiter m).1.2.2.2.1 z hz).2) hu1_u hu2_u hu2_c ht⟩,
      fun t ht => ⟨le_of_tendsto (hu0_u.tendsto_at ht).norm (Eventually.of_forall fun m => ((hiter m).1.2.2.2.2 t ht).1),
        le_of_tendsto (hu1_u.tendsto_at ht).norm (Eventually.of_forall fun m => ((hiter m).1.2.2.2.2 t ht).2.1),
        le_of_tendsto (hu2_u.tendsto_at ht).norm (Eventually.of_forall fun m => ((hiter m).1.2.2.2.2 t ht).2.2)⟩⟩
  have hsol_diff : ∀ m : ℕ, HasDiffU a b (2 * R_u * (1 / 2) ^ m) (uSol P a) (uIter P a m) := fun m t ht =>
    ⟨le_of_tendsto ((hu0_u.tendsto_at ht).sub_const _).norm
        (Filter.eventually_ge_atTop m |>.mono fun n hn => (hcauchy_diff m n hn t ht).1),
      le_of_tendsto ((hu1_u.tendsto_at ht).sub_const _).norm
        (Filter.eventually_ge_atTop m |>.mono fun n hn => (hcauchy_diff m n hn t ht).2.1),
      le_of_tendsto ((hu2_u.tendsto_at ht).sub_const _).norm
        (Filter.eventually_ge_atTop m |>.mono fun n hn => (hcauchy_diff m n hn t ht).2.2)⟩
  have hsol_odd : ∀ t ∈ stripS a b, (uSol P a).1 (-t) = -(uSol P a).1 t := fun t ht =>
    tendsto_nhds_unique (hu0_u.tendsto_at (by simpa [stripS] using ht))
      ((hu0_u.tendsto_at ht).neg.congr fun m => ((hiter m).2.1 t ht).symm)
  have hsol_real : ∀ x : ℝ, ((uSol P a).1 (x : ℂ)).im = 0 ∧ ((uSol P a).2.1 (x : ℂ)).im = 0 := fun x => by
    have hx : (x : ℂ) ∈ stripS a b := by rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le
    exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hu0_u.tendsto_at hx))
        (tendsto_const_nhds.congr fun m => ((hiter m).2.2.1 x).1.symm),
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hu1_u.tendsto_at hx))
        (tendsto_const_nhds.congr fun m => ((hiter m).2.2.1 x).2.symm)⟩
  have hsol_zero : (uSol P a).1 0 = 0 :=
    tendsto_nhds_unique (hu0_u.tendsto_at ((openStripS_props ha hab).2.2.2.2 (openStripS_props ha hab).2.2.2.1))
      (tendsto_const_nhds.congr fun m => (hiter m).2.2.2.symm)
  have hsol_fix : ∀ t ∈ stripS a b,
      (uSol P a).1 t = (uStep P a (uSol P a)).1 t ∧
      (uSol P a).2.1 t = (uStep P a (uSol P a)).2.1 t ∧
      (uSol P a).2.2 t = (uStep P a (uSol P a)).2.2 t := fun t ht => by
    have hto0 : Tendsto (fun m : ℕ => 2 * R_u * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * R_u)
    have hstep_lim : ∀ (sel : UJet → ℂ → ℂ),
        (∀ m, ‖sel (uSol P a) t - sel (uIter P a (m + 1)) t‖ ≤ 2 * R_u * (1 / 2) ^ (m + 1) ∧
          ‖sel (uStep P a (uSol P a)) t - sel (uIter P a (m + 1)) t‖ ≤ R_u * (1 / 2) ^ m) →
        sel (uSol P a) t = sel (uStep P a (uSol P a)) t := fun sel h => by
      apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _)
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hto0 fun m =>
        (norm_sub_le_norm_sub_add_norm_sub _ (sel (uIter P a (m + 1)) t) _).trans (by
          rw [norm_sub_rev (sel (uIter P a (m + 1)) t)]; have hm := h m; rw [pow_succ] at hm; linarith)
    have hcd : ∀ m, HasDiffU a b (R_u * (1 / 2) ^ m) (uStep P a (uSol P a)) (uIter P a (m + 1)) := fun m => by
      have h := hstep_contr hsol_mem (hiter m).1 hsol_odd (fun x => (hsol_real x).1)
        (hiter m).2.1 (fun x => ((hiter m).2.2.1 x).1) (by positivity) (hsol_diff m)
      intro z hz; obtain ⟨d0, d1, d2⟩ := h z hz
      rw [show (1 / 2 : ℝ) * (2 * R_u * (1 / 2) ^ m) = R_u * (1 / 2) ^ m by ring] at d0 d1 d2
      exact ⟨d0, d1, d2⟩
    exact ⟨hstep_lim (fun U => U.1) fun m =>
        ⟨by have h := (hsol_diff (m + 1) t ht).1; rw [mul_assoc, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring] at h
            exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((4 : ℝ) / 3) (by norm_num) t ht)),
         by have h := (hcd m t ht).1; rw [mul_assoc, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring] at h
            exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((4 : ℝ) / 3) (by norm_num) t ht))⟩,
      hstep_lim (fun U => U.2.1) fun m =>
        ⟨by have h := (hsol_diff (m + 1) t ht).2.1; rw [mul_assoc, show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring] at h
            exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((7 : ℝ) / 3) (by norm_num) t ht)),
         by have h := (hcd m t ht).2.1; rw [mul_assoc, show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring] at h
            exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((7 : ℝ) / 3) (by norm_num) t ht))⟩,
      hstep_lim (fun U => U.2.2) fun m =>
        ⟨by have h := (hsol_diff (m + 1) t ht).2.2; rw [mul_assoc, show -(10 : ℝ) / 3 = -((10 : ℝ) / 3) by ring] at h
            exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((10 : ℝ) / 3) (by norm_num) t ht)),
         by have h := (hcd m t ht).2.2; rw [mul_assoc, show -(10 : ℝ) / 3 = -((10 : ℝ) / 3) by ring] at h
            exact h.trans (mul_le_of_le_one_right (by positivity) (hunif_bd ((10 : ℝ) / 3) (by norm_num) t ht))⟩⟩
  refine ⟨hsol_mem, hsol_zero, fun m => ⟨(hiter m).1, hsol_diff m⟩, hsol_fix, hsol_odd, hsol_real, ?_⟩
  intro t ht
  have hts : t ∈ stripS a b := (openStripS_props ha hab).2.2.2.2 ht
  have hf1 := hasDerivAt_fStrip (stripS_im_lt ha hb1 hts)
  have hf2 := (hasDerivAt_phiStrip (stripS_im_lt ha hb1 hts)).1
  obtain ⟨hu1, hu2⟩ := hsol_mem.2.2.2.1 t ht
  refine ⟨hf1.add hu1, (hf2.add hu2).congr_deriv ?_⟩
  have h1 := (hsol_fix t hts).1; dsimp [uStep] at h1
  rw [(hsol_fix t hts).2.2]; dsimp [uStep, rhsU, remMean, cubicMain, sinRem]
  rw [← h1]; push_cast; ring

/-! ## 2. Real-line frozen periodic comparison (`R01` L201) -/

theorem vSol_sub_vFrozen_real_bound {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_vf C_vf : ℝ, 1024 ≤ b_vf ∧ 1 ≤ C_vf ∧ ∀ {a b R_u : ℝ},
      0 < a → b_vf ≤ b → a * b ≤ 1 / 2 → 0 ≤ R_u → R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 →
      ∀ {U : UJet}, MemUBall a b R_u U → (∀ x : ℝ, (U.1 (x : ℂ)).im = 0) →
      ∀ (x : ℝ) (r : ZMod 3),
        ‖vSol P a U (x : ℂ) r - vFrozen (2 * a ^ ((2 : ℝ) / 3)) (fStrip a (x : ℂ) + U.1 (x : ℂ)) r‖ ≤
          C_vf * a ^ ((5 : ℝ) / 3) := by
  obtain ⟨C_J, hCJ1, hJ_all⟩ := vJet123_specs P
  obtain ⟨b_b, _, C_b, hbb1024, _, hCb1, hb_all⟩ := vSol_jet3_bootstrap P
  obtain ⟨C_f, hCf_nn, hvf_cm⟩ := vFrozen_cubic_mean_bound
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  let C_dv2 : ℝ := C_J + 2 * (2 * C_amp) * C_J
  let C_dv3 : ℝ := C_J + (2 * (2 * C_amp) * C_dv2 + (1 / 2) * (2 * (2 * C_amp) * (2 * C_J * (C_J + 2 * C_amp))))
  let C_vf : ℝ := max 1 (C_b + C_J + C_dv2 + C_dv3 + 16 * C_f)
  refine ⟨b_b, C_vf, hbb1024, le_max_left _ _, ?_⟩
  intro a b R_u ha hb hab hRu hsmall U hU hUreal x r
  have hb1024 : 1024 ≤ b := hbb1024.trans hb
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨ha1, hK64⟩ := a_rpow_small_of_b_ge_1024 ha hb1024 hab
  have hJ := hJ_all ha ha1 hb1 hab hRu hsmall
  obtain ⟨_, _, _, hd3, _⟩ := hb_all ha hb hab hRu hsmall
  have hfp := fp_jets ha hb1 hab hRu hsmall
  have hx_mem : (x : ℂ) ∈ stripS a b := by
    rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le
  have hrpow_x : ∀ d : ℝ, (rhoS a (x : ℂ)) ^ (-d) = a ^ d := fun d => by
    rw [rhoS_ofReal ha x, one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
  have hapow_le : ∀ {d : ℝ}, (5 : ℝ) / 3 ≤ d → a ^ d ≤ a ^ ((5 : ℝ) / 3) := fun hd =>
    Real.rpow_le_rpow_of_exponent_ge ha ha1 hd
  set K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  set q : ℂ := fStrip a (x : ℂ) + U.1 (x : ℂ)
  have hq_im : |q.im| ≤ 1 := by
    have : q.im = 0 := by dsimp [q]; rw [fStrip_ofReal a x, Complex.ofReal_im, hUreal x, add_zero]
    rw [this, abs_zero]; norm_num
  have hfp012 : ∀ s, fp0U a U (x : ℂ) s = (K : ℂ) * g0 q s ∧
      fp1U a U (x : ℂ) s = (K : ℂ) * g1 q s ∧ fp2U a U (x : ℂ) s = (K : ℂ) * g2 q s := fun s => by
    have hA_eq : ampA a U (x : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * q) := by
      unfold ampA expSignF expSignU; dsimp [K, q]
      rw [mul_assoc, ← Complex.exp_add]; congr 1
      · push_cast; ring
      · congr 1; ring
    have hB_eq : ampB a U (x : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * q) := by
      unfold ampB expSignF expSignU; dsimp [K, q]
      rw [mul_assoc, ← Complex.exp_add]; congr 1
      · push_cast; ring
      · congr 1; push_cast; ring
    have hep : eMode3 s * ampA a U (x : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (phase3 s q * Complex.I) := by
      rw [hA_eq]; unfold eMode3 phase3
      calc _ = ((K / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((s.val : ℝ) : ℂ) * (omega3 : ℂ)) *
            Complex.exp (Complex.I * q)) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hem : eMode3 (-s) * ampB a U (x : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (-(phase3 s q) * Complex.I) := by
      rw [hB_eq, eMode3_neg_eq_exp_neg]; unfold phase3
      calc _ = ((K / 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((s.val : ℝ) : ℂ) * (omega3 : ℂ)) *
            Complex.exp (-Complex.I * q)) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    exact ⟨by dsimp [fp0U, fp0, g0]; rw [hep, hem, Complex.sin]; push_cast; ring,
      by dsimp [fp1U, fp1, g1]; rw [hep, hem, Complex.cos]; push_cast; ring,
      by dsimp [fp2U, fp2, g2]; rw [hep, hem, Complex.sin]; push_cast; ring⟩
  have hvf1_eq : ∀ s, vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s = (K : ℂ) * vCoeff1 q s := fun s => by
    dsimp [vf1, vCoeff1, projP, avg3]
    simp only [show ∀ k, fp0 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) k = (K : ℂ) * g0 q k from fun k => (hfp012 k).1]; ring
  have hvf2_eq : ∀ s, vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s = (K : ℂ) ^ 2 * vCoeff2 q s := fun s => by
    dsimp [vf2, vCoeff2, projP, avg3]
    simp only [hvf1_eq, show ∀ k, fp1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) k = (K : ℂ) * g1 q k from fun k => (hfp012 k).2.1]; ring
  have hvf3_eq : ∀ s, vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s = (K : ℂ) ^ 3 * vCoeff3 q s := fun s => by
    dsimp [vf3, vCoeff3, projP, avg3]
    simp only [hvf1_eq, hvf2_eq,
      show ∀ k, fp1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) k = (K : ℂ) * g1 q k from fun k => (hfp012 k).2.1,
      show ∀ k, fp2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) k = (K : ℂ) * g2 q k from fun k => (hfp012 k).2.2]; ring
  have hfp1_b : ∀ s, ‖fp1U a U (x : ℂ) s‖ ≤ 2 * C_amp * a ^ ((2 : ℝ) / 3) := fun s => by
    have h := ((hfp s).2.1.val hU (x : ℂ) hx_mem).1; rwa [hrpow_x] at h
  have hfp2_b : ∀ s, ‖fp2U a U (x : ℂ) s‖ ≤ 2 * C_amp * a ^ ((2 : ℝ) / 3) := fun s => by
    have h := ((hfp s).2.2.1.val hU (x : ℂ) hx_mem).1; rwa [hrpow_x] at h
  have hv1_b : ∀ s, ‖vJet1 P a U (x : ℂ) s‖ ≤ C_J * a ^ ((2 : ℝ) / 3) := fun s => by
    have h := ((hJ s).1.val hU (x : ℂ) hx_mem).1; rwa [hrpow_x] at h
  have hvf1_b : ∀ s, ‖vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s‖ ≤ 2 * C_amp * a ^ ((2 : ℝ) / 3) := fun s => by
    dsimp [vf1]; rw [norm_neg]; refine (norm_le_pi_norm _ s).trans ((norm_projP_le _).trans ?_)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
    have h := ((hfp k).1.val hU (x : ℂ) hx_mem).1; rwa [hrpow_x] at h
  have hb_j1 : ∀ s, ‖vJet1 P a U (x : ℂ) s - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s‖ ≤ C_J * a ^ ((5 : ℝ) / 3) := fun s => by
    have h := (hJ s).2.1.val hU (x : ℂ) hx_mem; rw [hrpow_x] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha.le _) (by positivity))).trans_eq (mul_one _)
  have hb_j2 : ∀ s, ‖vJet2 P a U (x : ℂ) s - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s‖ ≤ C_dv2 * a ^ ((5 : ℝ) / 3) := fun s => by
    have h1 := (hJ s).2.2.2.2.2.1.val hU (x : ℂ) hx_mem; rw [hrpow_x] at h1
    replace h1 := (h1.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha.le _) (by positivity))).trans_eq (mul_one _)
    have h2 : ‖-projP (gJet1 P a U (x : ℂ)) s - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s‖ ≤
        (2 * (2 * C_amp) * C_J) * a ^ ((7 : ℝ) / 3) := by
      have hrew : -projP (gJet1 P a U (x : ℂ)) s - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s =
          -projP (fun k => fp1U a U (x : ℂ) k * (vJet1 P a U (x : ℂ) k - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) k)) s := by
        dsimp [vf2, gJet1, projP, avg3, fp1U]; ring
      rw [hrew, norm_neg]; refine (norm_le_pi_norm _ s).trans ((norm_projP_le _).trans ?_)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k; rw [norm_mul]
      calc ‖fp1U a U (x : ℂ) k‖ * ‖vJet1 P a U (x : ℂ) k - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) k‖
          ≤ (2 * C_amp * a ^ ((2 : ℝ) / 3)) * (C_J * a ^ ((5 : ℝ) / 3)) :=
            mul_le_mul (hfp1_b k) (hb_j1 k) (norm_nonneg _) (by positivity)
        _ = (2 * C_amp * C_J) * a ^ ((7 : ℝ) / 3) := by
            rw [show (7 : ℝ) / 3 = 2 / 3 + 5 / 3 by norm_num, Real.rpow_add ha]; ring
        _ ≤ _ := by
            have hnn : 0 ≤ (2 * C_amp * C_J) * a ^ ((7 : ℝ) / 3) := by positivity
            linarith
    have h75 := hapow_le (by norm_num : (5 : ℝ) / 3 ≤ 7 / 3)
    have htri := (norm_sub_le_norm_sub_add_norm_sub _ (-projP (gJet1 P a U (x : ℂ)) s) _).trans (add_le_add h1 h2)
    have hnn1 : 0 ≤ C_J := by linarith
    have hnn2 : 0 ≤ 2 * (2 * C_amp) * C_J := by positivity
    calc _ ≤ C_J * a ^ ((5 : ℝ) / 3) + (2 * (2 * C_amp) * C_J) * a ^ ((5 : ℝ) / 3) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left h75 hnn1) (mul_le_mul_of_nonneg_left h75 hnn2))
      _ = C_dv2 * a ^ ((5 : ℝ) / 3) := by dsimp [C_dv2]; ring
  have hb_j3 : ‖vJet3 P a U (x : ℂ) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r‖ ≤ C_dv3 * a ^ ((5 : ℝ) / 3) := by
    have h1 := (hJ r).2.2.2.2.2.2.2.2.val hU (x : ℂ) hx_mem; rw [hrpow_x] at h1
    replace h1 := (h1.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha.le _) (by positivity))).trans_eq (mul_one _)
    have ha23 : a ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one ha.le ha1 (by norm_num)
    have h2 : ‖-projP (gJet2 P a U (x : ℂ)) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r‖ ≤
        (2 * (2 * C_amp) * C_dv2 + (1 / 2) * (2 * (2 * C_amp) * (2 * C_J * (C_J + 2 * C_amp)))) * a ^ ((5 : ℝ) / 3) := by
      have hrew : -projP (gJet2 P a U (x : ℂ)) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r =
          -projP (fun s => fp1U a U (x : ℂ) s * (vJet2 P a U (x : ℂ) s - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s) +
            (1 / 2 : ℂ) * (fp2U a U (x : ℂ) s * ((vJet1 P a U (x : ℂ) s - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s) *
              (vJet1 P a U (x : ℂ) s + vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s)))) r := by
        dsimp [vf3, gJet2, projP, avg3, fp1U, fp2U]; ring
      rw [hrew, norm_neg]; refine (norm_le_pi_norm _ r).trans ((norm_projP_le _).trans ?_)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro s; refine (norm_add_le _ _).trans ?_
      have p1 : ‖fp1U a U (x : ℂ) s * (vJet2 P a U (x : ℂ) s - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s)‖ ≤
          (2 * (2 * C_amp) * C_dv2) * a ^ ((5 : ℝ) / 3) := by
        rw [norm_mul]
        calc _ ≤ (2 * C_amp * 1) * (C_dv2 * a ^ ((5 : ℝ) / 3)) :=
              mul_le_mul ((hfp1_b s).trans (mul_le_mul_of_nonneg_left ha23 (by positivity)))
                (hb_j2 s) (norm_nonneg _) (by positivity)
          _ ≤ _ := by have hnn : 0 ≤ (2 * C_amp) * C_dv2 * a ^ ((5 : ℝ) / 3) := by positivity
                      linarith
      have p2 : ‖(1 / 2 : ℂ) * (fp2U a U (x : ℂ) s *
            ((vJet1 P a U (x : ℂ) s - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s) *
              (vJet1 P a U (x : ℂ) s + vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s)))‖ ≤
          ((1 / 2) * (2 * (2 * C_amp) * (2 * C_J * (C_J + 2 * C_amp)))) * a ^ ((5 : ℝ) / 3) := by
        simp only [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hsum1 : ‖vJet1 P a U (x : ℂ) s + vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) s‖ ≤ C_J + 2 * C_amp :=
          (norm_add_le _ _).trans (by
            have a1 := (hv1_b s).trans (mul_le_of_le_one_right (by linarith) ha23)
            have a2 := (hvf1_b s).trans (mul_le_of_le_one_right (by positivity) ha23); linarith)
        calc _ ≤ (1 / 2) * ((2 * C_amp * 1) * ((C_J * a ^ ((5 : ℝ) / 3)) * (C_J + 2 * C_amp))) := by
              gcongr
              · exact (hfp2_b s).trans (mul_le_mul_of_nonneg_left ha23 (by positivity))
              · exact hb_j1 s
          _ ≤ _ := by
              have hnn : 0 ≤ (1 / 2 : ℝ) * (2 * C_amp) * (C_J * (C_J + 2 * C_amp)) * a ^ ((5 : ℝ) / 3) := by positivity
              linarith
      linarith
    have h35 := hapow_le (by norm_num : (5 : ℝ) / 3 ≤ 3)
    exact ((norm_sub_le_norm_sub_add_norm_sub _ (-projP (gJet2 P a U (x : ℂ)) r) _).trans
      (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h35 (by linarith))) h2)).trans
      (by dsimp [C_dv3]; linarith)
  have hb_d3 : ‖vSol P a U (x : ℂ) r - (vJet1 P a U (x : ℂ) r + vJet2 P a U (x : ℂ) r + vJet3 P a U (x : ℂ) r)‖ ≤
      C_b * a ^ ((5 : ℝ) / 3) := by
    have h := (hd3 r).val hU (x : ℂ) hx_mem; rw [hrpow_x] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hapow_le (by norm_num)) (hd3 r).hC)
  have hb_vf : ‖vApprox3 K q r - vFrozen K q r‖ ≤ (16 * C_f) * a ^ ((5 : ℝ) / 3) := by
    rw [norm_sub_rev]
    have h := (norm_le_pi_norm (vFrozen K q - vApprox3 K q) r).trans (hvf_cm hK64 hq_im).1
    have hK4 : |K| ^ 4 = 16 * a ^ ((8 : ℝ) / 3) := by
      rw [abs_of_nonneg (by dsimp [K]; positivity)]; dsimp [K]
      rw [mul_pow, ← Real.rpow_natCast (a ^ ((2 : ℝ) / 3)) 4, ← Real.rpow_mul ha.le]; norm_num
    rw [hK4] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hapow_le (by norm_num)) (by norm_num)) hCf_nn)).trans_eq (by ring)
  have hsum_eq : vSol P a U (x : ℂ) r - vFrozen K q r =
      (vSol P a U (x : ℂ) r - (vJet1 P a U (x : ℂ) r + vJet2 P a U (x : ℂ) r + vJet3 P a U (x : ℂ) r)) +
      (vJet1 P a U (x : ℂ) r - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
      (vJet2 P a U (x : ℂ) r - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
      (vJet3 P a U (x : ℂ) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
      (vApprox3 K q r - vFrozen K q r) := by
    dsimp [vApprox3]; rw [hvf1_eq r, hvf2_eq r, hvf3_eq r]; ring
  rw [hsum_eq]
  have htri : ‖(vSol P a U (x : ℂ) r - (vJet1 P a U (x : ℂ) r + vJet2 P a U (x : ℂ) r + vJet3 P a U (x : ℂ) r)) +
        (vJet1 P a U (x : ℂ) r - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
        (vJet2 P a U (x : ℂ) r - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
        (vJet3 P a U (x : ℂ) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
        (vApprox3 K q r - vFrozen K q r)‖ ≤
      (C_b + C_J + C_dv2 + C_dv3 + 16 * C_f) * a ^ ((5 : ℝ) / 3) := by
    have t1 := norm_add_le
      ((vSol P a U (x : ℂ) r - (vJet1 P a U (x : ℂ) r + vJet2 P a U (x : ℂ) r + vJet3 P a U (x : ℂ) r)) +
        (vJet1 P a U (x : ℂ) r - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
        (vJet2 P a U (x : ℂ) r - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
        (vJet3 P a U (x : ℂ) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r))
      (vApprox3 K q r - vFrozen K q r)
    have t2 := norm_add_le
      ((vSol P a U (x : ℂ) r - (vJet1 P a U (x : ℂ) r + vJet2 P a U (x : ℂ) r + vJet3 P a U (x : ℂ) r)) +
        (vJet1 P a U (x : ℂ) r - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r) +
        (vJet2 P a U (x : ℂ) r - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r))
      (vJet3 P a U (x : ℂ) r - vf3 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r)
    have t3 := norm_add3_le
      (vSol P a U (x : ℂ) r - (vJet1 P a U (x : ℂ) r + vJet2 P a U (x : ℂ) r + vJet3 P a U (x : ℂ) r))
      (vJet1 P a U (x : ℂ) r - vf1 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r)
      (vJet2 P a U (x : ℂ) r - vf2 (ampA a U (x : ℂ)) (ampB a U (x : ℂ)) r)
    linarith [hb_j1 r, hb_j2 r]
  exact htri.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha.le _))

end R01
end Splitting
end SmallParameterStandardMap
