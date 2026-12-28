module

public import SmallParameterStandardMap.Splitting.R01.Step5d4c2a_UhpOpAndSymm

@[expose] public section

/-!
# `R01` Stage 5d (Part 4c2b): UHP Holomorphicity, All-Im Shift, Exact Mean ODE, and ODE `(7)`

For fixed `P : ModifiedKernelPack eps`:
1. `differentiableOn_of_tendsto_nhdsGT`: Vitali holomorphicity from uniform local bounds + pointwise `a → 0+` limits.
2. `eqOn_uhp_of_eqOn_openUhp0` and `uhp_shift_all_im` (`u0Sol P (b' + 1) s = u0Sol P b' (s + I)`, etc., for all `s : ℂ`).
3. `uhp_holo_and_mean_ode`: holomorphicity of `u0Sol`, `u0Sol'`, `v0Sol` on `{ s | -1 < s.im } ⊇ uhp`,
   `ContinuousOn` on `uhp`, exact derivatives `u0Sol'`, `(phi0Uhp + u0Sol')' = opM P (forceMean0)`,
   `G0Sol' = I * U0Sol * G0Sol`, and `G0Sol = O_{2/3}`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ## 1. Vitali holomorphicity, UHP continuity extension, and all-`Im` `b ↦ b + 1` shift -/

lemma differentiableOn_of_tendsto_nhdsGT {U : Set ℂ}
    {f : ℝ → ℂ → ℂ} {f0 : ℂ → ℂ}
    (hloc : ∀ s₀ ∈ U, ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ closedBall s₀ (2 * r) ⊆ U ∧
      (∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (f a) (ball s₀ (2 * r)) ∧
        ∀ z ∈ closedBall s₀ (2 * r), ‖f a z‖ ≤ M) ∧
      ∀ z ∈ closedBall s₀ r, Tendsto (fun a : ℝ => f a z) (𝓝[>] (0 : ℝ)) (𝓝 (f0 z))) :
    DifferentiableOn ℂ f0 U := by
  intro s₀ hs₀
  obtain ⟨r, M, hr_pos, hM_nn, _, hev, hpt⟩ := hloc s₀ hs₀
  let L : ℝ := 2 * M / r
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hlip_a : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ closedBall s₀ r, ∀ w ∈ closedBall s₀ r, ‖f a z - f a w‖ ≤ L * ‖z - w‖ := by
    filter_upwards [hev] with a ⟨hdiff, hbd⟩
    have hderiv_b : ∀ z ∈ closedBall s₀ r, ‖deriv (f a) z‖ ≤ L := fun z hz => by
      have hsub : closedBall z (r / 2) ⊆ ball s₀ (2 * r) := fun u hu => by
        rw [mem_ball]
        calc dist u s₀ ≤ dist u z + dist z s₀ := dist_triangle _ _ _
          _ ≤ r / 2 + r := add_le_add (mem_closedBall.mp hu) (mem_closedBall.mp hz)
          _ < 2 * r := by linarith
      rw [← Complex.cderiv_eq_deriv isOpen_ball hdiff (by positivity : (0 : ℝ) < r / 2) hsub]
      refine (Complex.norm_cderiv_le (by positivity) fun u hu =>
        hbd u (ball_subset_closedBall (hsub (sphere_subset_closedBall hu)))).trans_eq ?_
      dsimp [L]; field_simp [hr_pos.ne']
    intro z hz w hw
    have hsub1 : closedBall s₀ r ⊆ ball s₀ (2 * r) := fun u hu =>
      mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by linarith))
    exact (convex_closedBall s₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hdiff.differentiableAt (isOpen_ball.mem_nhds (hsub1 hu))).hasDerivAt.hasDerivWithinAt)
      hderiv_b hw hz
  have hlip_0 : ∀ z ∈ closedBall s₀ r, ∀ w ∈ closedBall s₀ r, ‖f0 z - f0 w‖ ≤ L * ‖z - w‖ := fun z hz w hw =>
    le_of_tendsto ((hpt z hz).sub (hpt w hw)).norm (hlip_a.mono fun a ha => ha z hz w hw)
  have hunif : TendstoUniformlyOn f f0 (𝓝[>] (0 : ℝ)) (ball s₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * (L + 1))
    have hδ_pos : 0 < δ := by positivity
    have hcov : closedBall s₀ r ⊆ ⋃ c ∈ closedBall s₀ r, ball c δ := fun z hz =>
      mem_biUnion hz (mem_ball_self hδ_pos)
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := (isCompact_closedBall s₀ r).elim_finite_subcover_image
      (fun c _ => isOpen_ball) hcov
    let Fs : Finset ℂ := hF_fin.toFinset
    have hF_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ c ∈ Fs, ‖f a c - f0 c‖ < ε / 3 := by
      refine (Filter.eventually_all_finset Fs).mpr fun c hc => ?_
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp (hpt c (hF_sub (hF_fin.mem_toFinset.mp hc))) (ε / 3) (by positivity)
    filter_upwards [hlip_a, hF_ev] with a halip haF z hz
    have hz_cb : z ∈ closedBall s₀ r := ball_subset_closedBall hz
    obtain ⟨c, hcF, hzc⟩ := mem_iUnion₂.mp (hF_cov hz_cb)
    have hcFs : c ∈ Fs := hF_fin.mem_toFinset.mpr hcF
    have hzc_n : ‖z - c‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hzc
    have hLδ : L * ‖z - c‖ < ε / 3 := by
      calc L * ‖z - c‖ ≤ L * δ := mul_le_mul_of_nonneg_left hzc_n.le hL_nn
        _ < (L + 1) * δ := by nlinarith
        _ = ε / 3 := by dsimp [δ]; field_simp [show (0 : ℝ) < L + 1 by linarith]
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖f a z - f0 z‖ ≤ ‖f a z - f a c‖ + ‖f a c - f0 c‖ + ‖f0 c - f0 z‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ (f0 c) _).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (f a c) _) le_rfl)
      _ ≤ L * ‖z - c‖ + ‖f a c - f0 c‖ + L * ‖z - c‖ := by
          have h1 := halip z hz_cb c (hF_sub hcF)
          have h2 := hlip_0 c (hF_sub hcF) z hz_cb
          rw [norm_sub_rev c z] at h2; linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [haF c hcFs]
      _ = ε := by ring
  have hdiff_ball : DifferentiableOn ℂ f0 (ball s₀ r) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (hev.mono fun a ha => ha.1.mono (ball_subset_ball (by linarith))) isOpen_ball
  exact (hdiff_ball.differentiableAt (ball_mem_nhds s₀ hr_pos)).differentiableWithinAt

lemma eqOn_uhp_of_eqOn_openUhp0 {f g : ℂ → ℂ}
    (hf : ContinuousOn f uhp) (hg : ContinuousOn g uhp)
    (heq : ∀ s ∈ openUhp0, f s = g s) : ∀ s ∈ uhp, f s = g s := fun s hs => by
  let seq : ℕ → ℂ := fun n => s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
  have hseq_o : ∀ n : ℕ, seq n ∈ openUhp0 := fun n => by
    change 0 < (seq n).im; dsimp [seq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact add_pos_of_nonneg_of_pos (show 0 ≤ s.im from hs) (by positivity)
  have hlim : Tendsto seq atTop (𝓝[uhp] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => openUhp0_subset_uhp (hseq_o n))
    have h0 : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hre : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hre
      rw [Complex.ofReal_zero] at h1; exact h1
    simpa [seq] using (h0.mul_const Complex.I).const_add s
  exact tendsto_nhds_unique ((hf s hs).tendsto.comp hlim)
    (((hg s hs).tendsto.comp hlim).congr fun n => (heq _ (hseq_o n)).symm)

private lemma tShift_ball_mem_openStripS {b : ℝ} {s₀ : ℂ} {r : ℝ}
    (hb : 1 ≤ b) (hs₀ : s₀ ∈ openUhp0) (hr : 0 < r) (hr2 : 2 * r ≤ s₀.im / 2) :
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a * b ≤ 1 / 2 ∧
      ∀ z ∈ closedBall s₀ (2 * r), tShift a b z ∈ openStripS a b := by
  have htop : 0 < b + s₀.im + 2 * r + 1 := by have : 0 < s₀.im := hs₀; linarith
  let a_max : ℝ := min (1 / (2 * b)) (Real.pi / (4 * (b + s₀.im + 2 * r + 1)))
  have ham : 0 < a_max := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT ham] with a ⟨ha0, ha_ub⟩
  have hab : a * b ≤ 1 / 2 := (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le (min_le_left _ _)).le.trans_eq (by ring))
  have ha_pi : a * (b + s₀.im + 2 * r + 1) < Real.pi / 4 := by
    have h1 := ha_ub.trans_le (min_le_right _ _)
    linarith [(lt_div_iff₀ (by positivity : 0 < 4 * (b + s₀.im + 2 * r + 1))).mp h1]
  refine ⟨ha0, hab, fun z hz => ?_⟩
  rw [mem_openStripS]
  have hz_im_diff : |z.im - s₀.im| ≤ 2 * r := by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
  have hz_im_lo : 0 < z.im := by linarith [(abs_le.mp hz_im_diff).1]
  have hz_im_hi : z.im ≤ s₀.im + 2 * r := by linarith [(abs_le.mp hz_im_diff).2]
  have hts_im : (tShift a b z).im = z.im - (Real.pi / (2 * a) - b) := by
    unfold tShift; simp [Complex.mul_im]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hts_im, abs_lt]
  have hdiv_gt : 2 * (b + s₀.im + 2 * r + 1) < Real.pi / (2 * a) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  constructor <;> linarith

lemma uhp_shift_all_im {eps : ℝ} (P : ModifiedKernelPack eps) (b' : ℝ) (s : ℂ) :
    u0Sol P (b' + 1) s = u0Sol P b' (s + Complex.I) ∧
    u0Sol' P (b' + 1) s = u0Sol' P b' (s + Complex.I) ∧
    ∀ r : ZMod 3, v0Sol P (b' + 1) (u0Sol P (b' + 1)) s r =
      v0Sol P b' (u0Sol P b') (s + Complex.I) r := by
  have hz_sh : ∀ w : ℂ, zLim (b' + 1) w = zLim b' (w + Complex.I) := fun w => by
    unfold zLim; push_cast
    calc (b' : ℂ) + 1 - Complex.I * w = (b' : ℂ) - Complex.I ^ 2 - Complex.I * w := by rw [Complex.I_sq]; ring
      _ = (b' : ℂ) - Complex.I * (w + Complex.I) := by ring
  have hzp_sh : ∀ w : ℂ, zPowUhp (b' + 1) w = zPowUhp b' (w + Complex.I) := fun w => by
    unfold zPowUhp; rw [hz_sh]
  have hphi_sh : ∀ w : ℂ, phi0Uhp (b' + 1) w = phi0Uhp b' (w + Complex.I) := fun w => by
    unfold phi0Uhp; rw [hz_sh]
  have hK_sh : ∀ (K : ℝ → ℂ) (g₁ g₂ : ℂ → ℂ), (∀ w : ℂ, g₁ w = g₂ (w + Complex.I)) →
      ∀ w : ℂ, opK K g₁ w = opK K g₂ (w + Complex.I) := fun K g₁ g₂ h w => by
    unfold opK; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only; rw [h, show w - (τ : ℂ) + Complex.I = w + Complex.I - (τ : ℂ) by ring]
  have hB_sh : ∀ (F₁ F₂ : ℂ → ZMod 3 → ℂ), (∀ w r, F₁ w r = F₂ (w + Complex.I) r) →
      ∀ w r, opB P F₁ w r = opB P F₂ (w + Complex.I) r := fun F₁ F₂ h w r => by
    unfold opB; congr 1; ext l
    refine hK_sh (P.K_B l) _ _ (fun z => ?_) w
    unfold mode3; simp only [h]
  have hv_sh : ∀ (u₁ u₂ : ℂ → ℂ), (∀ w : ℂ, u₁ w = u₂ (w + Complex.I)) →
      ∀ k w r, v0Iter P (b' + 1) u₁ k w r = v0Iter P b' u₂ k (w + Complex.I) r := fun u₁ u₂ hu k => by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro w r; dsimp [v0Iter, v0Step]; congr 1
        refine hB_sh _ _ (fun z r' => ?_) w r
        dsimp [gLim0]; rw [hzp_sh, hu, ih]
  have hvsol_sh : ∀ (u₁ u₂ : ℂ → ℂ), (∀ w : ℂ, u₁ w = u₂ (w + Complex.I)) →
      ∀ w r, v0Sol P (b' + 1) u₁ w r = v0Sol P b' u₂ (w + Complex.I) r := fun u₁ u₂ hu w r => by
    unfold v0Sol; simp only [hv_sh u₁ u₂ hu]
  have hG_sh : ∀ (F₁ F₂ : ℂ → ℂ), (∀ w : ℂ, F₁ w = F₂ (w + Complex.I)) →
      ∀ w : ℂ, scalarGreenUhp (b' + 1) F₁ w = scalarGreenUhp b' F₂ (w + Complex.I) ∧
        scalarGreenUhpDeriv (b' + 1) F₁ w = scalarGreenUhpDeriv b' F₂ (w + Complex.I) := fun F₁ F₂ hF w => by
    have hin : ∀ z : ℂ, innerGreenUhp (b' + 1) F₁ z = innerGreenUhp b' F₂ (z + Complex.I) := fun z => by
      unfold innerGreenUhp; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [hphi_sh, hF, show z + (y : ℂ) * Complex.I + Complex.I = z + Complex.I + (y : ℂ) * Complex.I by ring]
    have hqd : ∀ z : ℂ, quotDerivUhp (b' + 1) F₁ z = quotDerivUhp b' F₂ (z + Complex.I) := fun z => by
      unfold quotDerivUhp; rw [hphi_sh, hin]
    have hq : ∀ z : ℂ, quotUhp (b' + 1) F₁ z = quotUhp b' F₂ (z + Complex.I) := fun z => by
      unfold quotUhp; congr 1; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [hqd, show z + (y : ℂ) * Complex.I + Complex.I = z + Complex.I + (y : ℂ) * Complex.I by ring]
    refine ⟨by unfold scalarGreenUhp; rw [hphi_sh, hq], ?_⟩
    unfold scalarGreenUhpDeriv phi0UhpDeriv; rw [hz_sh, hphi_sh, hq, hin]
  have huiter_sh : ∀ m w, u0Iter P (b' + 1) m w = u0Iter P b' m (w + Complex.I) ∧
      u0Iter' P (b' + 1) m w = u0Iter' P b' m (w + Complex.I) := fun m => by
    induction m with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ m ih =>
        intro w
        have hrhs_sh : ∀ z : ℂ, rhsU0 P (b' + 1) (u0Iter P (b' + 1) m) z = rhsU0 P b' (u0Iter P b' m) (z + Complex.I) := fun z => by
          unfold rhsU0
          have hfm : ∀ y : ℂ, forceMean0 P (b' + 1) (u0Iter P (b' + 1) m) y = forceMean0 P b' (u0Iter P b' m) (y + Complex.I) := fun y => by
            unfold forceMean0 avg3 gLim0
            simp only [hzp_sh, (ih _).1, hvsol_sh _ _ (fun x => (ih x).1)]
          rw [opM, opM, hK_sh P.K_M _ _ hfm z, hzp_sh, (ih z).1]
        exact hG_sh _ _ hrhs_sh w
  have husol_sh : ∀ w : ℂ, u0Sol P (b' + 1) w = u0Sol P b' (w + Complex.I) := fun w => by
    unfold u0Sol; simp only [fun m => (huiter_sh m w).1]
  exact ⟨husol_sh s, by unfold u0Sol'; simp only [fun m => (huiter_sh m s).2],
    fun r => hvsol_sh _ _ husol_sh s r⟩

/-! ## 2. Holomorphicity on `{ s | -1 < s.im }`, exact mean ODE, and ODE `(7)` -/

private lemma uhp_vitali_holo {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_base : ℝ, 1024 ≤ b_base ∧ ∀ {b' : ℝ}, b_base ≤ b' →
      DifferentiableOn ℂ (u0Sol P b') openUhp0 ∧
      DifferentiableOn ℂ (u0Sol' P b') openUhp0 ∧
      ∀ r : ZMod 3, DifferentiableOn ℂ (fun s => v0Sol P b' (u0Sol P b') s r) openUhp0 := by
  obtain ⟨b_0, _, _, _, hb01024, _, _, _, _, hlim⟩ := tendsto_uSol_vSol_tShift P
  obtain ⟨b_u, R_u', hbu1024, hRu'1, hsmallu', hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, _, hbv1024, _, hv_all⟩ := vSol_exists_endVal_and_symm P
  let b_base : ℝ := max b_0 (max b_u b_v)
  refine ⟨b_base, hb01024.trans (le_max_left _ _), fun {b'} hb' => ?_⟩
  have hb'_0 : b_0 ≤ b' := (le_max_left _ _).trans hb'
  have hb'_u : b_u ≤ b' := ((le_max_left _ _).trans (le_max_right _ _)).trans hb'
  have hb'_v : b_v ≤ b' := ((le_max_right _ _).trans (le_max_right _ _)).trans hb'
  have hb'1 : 1 ≤ b' := by linarith
  have hsmallu'_b' : R_u' * b' ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb'_u (by norm_num)) (by linarith)).trans hsmallu'
  refine ⟨?_, ?_, fun r => ?_⟩
  · refine differentiableOn_of_tendsto_nhdsGT (f := fun a z => (uSol P a).1 (tShift a b' z)) fun s₀ hs₀ => ?_
    let r : ℝ := s₀.im / 4
    have hr : 0 < r := by have : 0 < s₀.im := hs₀; dsimp [r]; linarith
    have hcb : closedBall s₀ (2 * r) ⊆ openUhp0 := fun z hz => by
      have h1 : |z.im - s₀.im| ≤ 2 * r := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
      have : 0 < s₀.im := hs₀; dsimp [r] at h1; change 0 < z.im; linarith [(abs_le.mp h1).1]
    refine ⟨r, R_u', hr, by linarith, hcb, ?_,
      fun z hz => (hlim hb'_0 z (openUhp0_subset_uhp (hcb (closedBall_subset_closedBall (by linarith) hz)))).1⟩
    filter_upwards [tShift_ball_mem_openStripS hb'1 hs₀ hr (by dsimp [r]; linarith)] with a ⟨ha0, hab, hmem⟩
    have hu := hu_all ha0 hb'_u hab
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h1 := (hu.1.2.2.2.1 (tShift a b' z) (hmem z (ball_subset_closedBall hz))).1
      have ht_d : HasDerivAt (tShift a b') 1 z := by
        unfold tShift; exact (hasDerivAt_id z).sub_const (Complex.I * ((Real.pi / (2 * a) - b' : ℝ) : ℂ))
      exact (h1.comp z ht_d).differentiableAt.differentiableWithinAt
    · have hts_s := (openStripS_props ha0 hab).2.2.2.2 (hmem z hz)
      have hr1 : 1 ≤ rhoS a (tShift a b' z) := hb'1.trans (b_le_rhoS ha0 hab hts_s)
      have h1 := (hu.1.2.2.2.2 _ hts_s).1
      exact (h1.trans (mul_le_of_le_one_right (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
        (tailL_le_one ha0.le _))).trans
        (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
  · refine differentiableOn_of_tendsto_nhdsGT (f := fun a z => (uSol P a).2.1 (tShift a b' z)) fun s₀ hs₀ => ?_
    let r : ℝ := s₀.im / 4
    have hr : 0 < r := by have : 0 < s₀.im := hs₀; dsimp [r]; linarith
    have hcb : closedBall s₀ (2 * r) ⊆ openUhp0 := fun z hz => by
      have h1 : |z.im - s₀.im| ≤ 2 * r := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
      have : 0 < s₀.im := hs₀; dsimp [r] at h1; change 0 < z.im; linarith [(abs_le.mp h1).1]
    refine ⟨r, R_u', hr, by linarith, hcb, ?_,
      fun z hz => (hlim hb'_0 z (openUhp0_subset_uhp (hcb (closedBall_subset_closedBall (by linarith) hz)))).2.1⟩
    filter_upwards [tShift_ball_mem_openStripS hb'1 hs₀ hr (by dsimp [r]; linarith)] with a ⟨ha0, hab, hmem⟩
    have hu := hu_all ha0 hb'_u hab
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h1 := (hu.1.2.2.2.1 (tShift a b' z) (hmem z (ball_subset_closedBall hz))).2
      have ht_d : HasDerivAt (tShift a b') 1 z := by
        unfold tShift; exact (hasDerivAt_id z).sub_const (Complex.I * ((Real.pi / (2 * a) - b' : ℝ) : ℂ))
      exact (h1.comp z ht_d).differentiableAt.differentiableWithinAt
    · have hts_s := (openStripS_props ha0 hab).2.2.2.2 (hmem z hz)
      have hr1 : 1 ≤ rhoS a (tShift a b' z) := hb'1.trans (b_le_rhoS ha0 hab hts_s)
      have h1 := (hu.1.2.2.2.2 _ hts_s).2.1
      exact (h1.trans (mul_le_of_le_one_right (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
        (tailL_le_one ha0.le _))).trans
        (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
  · refine differentiableOn_of_tendsto_nhdsGT (f := fun a z => vSol P a (uSol P a) (tShift a b' z) r) fun s₀ hs₀ => ?_
    let rad : ℝ := s₀.im / 4
    have hrad : 0 < rad := by have : 0 < s₀.im := hs₀; dsimp [rad]; linarith
    have hcb : closedBall s₀ (2 * rad) ⊆ openUhp0 := fun z hz => by
      have h1 : |z.im - s₀.im| ≤ 2 * rad := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
      have : 0 < s₀.im := hs₀; dsimp [rad] at h1; change 0 < z.im; linarith [(abs_le.mp h1).1]
    refine ⟨rad, 1, hrad, zero_le_one, hcb, ?_, fun z hz =>
      ((hlim hb'_0 z (openUhp0_subset_uhp (hcb (closedBall_subset_closedBall (by linarith) hz)))).2.2.2.2.2.2.2 r).1⟩
    filter_upwards [tShift_ball_mem_openStripS hb'1 hs₀ hrad (by dsimp [rad]; linarith)] with a ⟨ha0, hab, hmem⟩
    have hu := hu_all ha0 hb'_u hab
    have hvs := hv_all ha0 hb'_v hab (by linarith) hsmallu'_b'
    refine ⟨fun z hz => ?_, fun z hz => (hvs.2 hu.1).1 _ ((openStripS_props ha0 hab).2.2.2.2 (hmem z hz)) r⟩
    have h1 := ((hvs.1 r).holo hu.1).differentiableAt ((openStripS_props ha0 hab).2.1.mem_nhds (hmem z (ball_subset_closedBall hz)))
    have ht_d : HasDerivAt (tShift a b') 1 z := by
      unfold tShift; exact (hasDerivAt_id z).sub_const (Complex.I * ((Real.pi / (2 * a) - b' : ℝ) : ℂ))
    exact (h1.hasDerivAt.comp z ht_d).differentiableAt.differentiableWithinAt

private lemma uhp_mean_ode_of_holo {eps b C_G C_rhs : ℝ} (P : ModifiedKernelPack eps)
    (hb1 : 1 ≤ b) (hCG : 0 ≤ C_G) (hCrhs : 0 ≤ C_rhs)
    (hdiff_u : DifferentiableOn ℂ (u0Sol P b) { s : ℂ | (-1 : ℝ) < s.im })
    (hdiff_u' : DifferentiableOn ℂ (u0Sol' P b) { s : ℂ | (-1 : ℝ) < s.im })
    (hdiff_v : ∀ r : ZMod 3, DifferentiableOn ℂ (fun s => v0Sol P b (u0Sol P b) s r) { s : ℂ | (-1 : ℝ) < s.im })
    (hG_b : ∀ s ∈ uhp, ∀ r : ZMod 3, ‖G0Sol P b s r‖ ≤ C_G * (rho0 b s) ^ (-((2 : ℝ) / 3)))
    (hrhs_b : ∀ s ∈ uhp, ‖rhsU0 P b (u0Sol P b) s‖ ≤ C_rhs * (rho0 b s) ^ (-(10 : ℝ) / 3))
    (hu_eq : ∀ s ∈ uhp, u0Sol P b s = scalarGreenUhp b (rhsU0 P b (u0Sol P b)) s)
    (hu'_eq : ∀ s ∈ uhp, u0Sol' P b s = scalarGreenUhpDeriv b (rhsU0 P b (u0Sol P b)) s) :
    ∀ s ∈ uhp,
      HasDerivAt (u0Sol P b) (u0Sol' P b s) s ∧
      HasDerivAt (fun w => phi0Uhp b w + u0Sol' P b w) (opM P (forceMean0 P b (u0Sol P b)) s) s := by
  have hb0_pos : 0 < b := by linarith
  have hopen_u : IsOpen openUhp0 := isOpen_lt continuous_const Complex.continuous_im
  have hU_open : IsOpen { s : ℂ | (-1 : ℝ) < s.im } := isOpen_lt continuous_const Complex.continuous_im
  have huhp_sub : uhp ⊆ { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    change (-1 : ℝ) < s.im; linarith [show 0 ≤ s.im from hs]
  have hcont_G : ∀ r : ZMod 3, ContinuousOn (fun s => G0Sol P b s r) uhp := fun r => by
    have hzc : ContinuousOn (zPowUhp b) uhp := fun s hs => ((zPowUhp_bounds_and_derivs hb1).2.1 s hs).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hzc).mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((hdiff_u.continuousOn.mono huhp_sub).add ((hdiff_v r).continuousOn.mono huhp_sub))))
  have hfm_c : ContinuousOn (forceMean0 P b (u0Sol P b)) uhp := by
    unfold forceMean0 avg3
    exact ((((continuousOn_const.mul (hcont_G 0)).add (continuousOn_const.mul (hcont_G 1))).add
      (continuousOn_const.mul (hcont_G 2))).div_const (3 : ℂ))
  have hfm_b : ∀ w ∈ uhp, ‖forceMean0 P b (u0Sol P b) w‖ ≤ C_G := fun w hw => by
    unfold forceMean0 avg3; rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have hr1 : 1 ≤ rho0 b w := hb1.trans (rho0_bounds_norm_zLim hb1 hw).1
    have h1 : ∀ r, ‖Complex.I * G0Sol P b w r‖ ≤ C_G := fun r => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (hG_b w hw r).trans (mul_le_of_le_one_right hCG (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
    change ‖Complex.I * G0Sol P b w 0 + Complex.I * G0Sol P b w 1 + Complex.I * G0Sol P b w 2‖ / 3 ≤ C_G
    linarith [norm_add3_le (Complex.I * G0Sol P b w 0) (Complex.I * G0Sol P b w 1) (Complex.I * G0Sol P b w 2),
      h1 0, h1 1, h1 2]
  have hrhs_diff : DifferentiableOn ℂ (rhsU0 P b (u0Sol P b)) openUhp0 := by
    have hzd : DifferentiableOn ℂ (zPowUhp b) openUhp0 := fun s hs =>
      ((zPowUhp_bounds_and_derivs hb1).2.1 s (openUhp0_subset_uhp hs)).differentiableAt.differentiableWithinAt
    have hud : DifferentiableOn ℂ (u0Sol P b) openUhp0 := hdiff_u.mono (openUhp0_subset_uhp.trans huhp_sub)
    have hGd : ∀ r, DifferentiableOn ℂ (fun s => G0Sol P b s r) openUhp0 := fun r s hs => by
      have h1 := hzd s hs
      have h2 := hud s hs
      have h3 := (hdiff_v r).mono (openUhp0_subset_uhp.trans huhp_sub) s hs
      have h4 := ((h2.add h3).const_mul Complex.I).cexp
      exact (h1.const_mul (eMode3 r)).mul h4
    have hfm_d : DifferentiableOn ℂ (forceMean0 P b (u0Sol P b)) openUhp0 := fun s hs => by
      have h0 := (hGd 0 s hs).const_mul Complex.I
      have h1 := (hGd 1 s hs).const_mul Complex.I
      have h2 := (hGd 2 s hs).const_mul Complex.I
      exact ((h0.add h1).add h2).div_const (3 : ℂ)
    have hopM_d := (opK_uhp_cont_holo_deriv P.rapid_M hfm_c hfm_b).2.1 hfm_d
    intro s hs
    have hM := hopM_d s hs
    have hz := hzd s hs
    have hu := hud s hs
    have he1 := (hu.const_mul Complex.I).cexp
    have hterm1 := ((hz.mul he1).pow 3).const_mul (Complex.I / 6)
    have hpart1 := (hM.sub hterm1).neg
    have hu3 := hu.const_mul (3 * Complex.I)
    have hrem := (hu3.cexp.sub (differentiableWithinAt_const 1)).sub hu3
    have hpart2 := ((hz.pow 3).const_mul (Complex.I / 6)).mul hrem
    exact hpart1.sub hpart2
  have hdu_uhp : ∀ s ∈ uhp, HasDerivAt (u0Sol P b) (u0Sol' P b s) s := by
    have hderiv_eq : ∀ s ∈ uhp, deriv (u0Sol P b) s = u0Sol' P b s :=
      eqOn_uhp_of_eqOn_openUhp0 ((hdiff_u.deriv hU_open).continuousOn.mono huhp_sub)
        (hdiff_u'.continuousOn.mono huhp_sub) fun s hs => by
          have hode := (scalarGreenUhp_ode hb1 hCrhs hrhs_diff hrhs_b hs).1
          have hloc_eq : u0Sol P b =ᶠ[𝓝 s] scalarGreenUhp b (rhsU0 P b (u0Sol P b)) :=
            Filter.eventually_of_mem (hopen_u.mem_nhds hs) fun w hw => hu_eq w (openUhp0_subset_uhp hw)
          rw [(hode.congr_of_eventuallyEq hloc_eq).deriv, ← hu'_eq s (openUhp0_subset_uhp hs)]
    intro s hs; rw [← hderiv_eq s hs]
    exact (hdiff_u.differentiableAt (hU_open.mem_nhds (huhp_sub hs))).hasDerivAt
  have hmean_ode : ∀ s ∈ uhp, HasDerivAt (fun w => phi0Uhp b w + u0Sol' P b w) (opM P (forceMean0 P b (u0Sol P b)) s) s := by
    have hopM_c : ContinuousOn (opM P (forceMean0 P b (u0Sol P b))) uhp :=
      (opK_uhp_cont_holo_deriv P.rapid_M hfm_c hfm_b).1
    have hphi'_c : ContinuousOn (phi0UhpDeriv b) uhp := fun s hs =>
      (hasDerivAt_phi0Uhp hb0_pos hs).2.continuousAt.continuousWithinAt
    have hdu'_eq : ∀ s ∈ uhp, deriv (u0Sol' P b) s = opM P (forceMean0 P b (u0Sol P b)) s - phi0UhpDeriv b s :=
      eqOn_uhp_of_eqOn_openUhp0 ((hdiff_u'.deriv hU_open).continuousOn.mono huhp_sub) (hopM_c.sub hphi'_c) fun s hs => by
        have hs_uhp := openUhp0_subset_uhp hs
        have hode := (scalarGreenUhp_ode hb1 hCrhs hrhs_diff hrhs_b hs).2
        have hloc_eq : u0Sol' P b =ᶠ[𝓝 s] scalarGreenUhpDeriv b (rhsU0 P b (u0Sol P b)) :=
          Filter.eventually_of_mem (hopen_u.mem_nhds hs) fun w hw => hu'_eq w (openUhp0_subset_uhp hw)
        rw [(hode.congr_of_eventuallyEq hloc_eq).deriv, ← hu_eq s hs_uhp]
        have hz_ne := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb0_pos hs_uhp)
        have hzp3 : (zPowUhp b s) ^ 3 = 4 / (zLim b s) ^ 2 := by
          have hz_c : ((zLim b s) ^ (-(2 / 3 : ℝ) : ℂ)) ^ (3 : ℕ) = (zLim b s) ^ (-2 : ℤ) := by
            rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_natCast_mul,
              show (3 : ℕ) * (Complex.log (zLim b s) * (-(2 / 3 : ℝ) : ℂ)) = (-2 : ℤ) * Complex.log (zLim b s) by push_cast; ring,
              Complex.exp_intCast_mul, Complex.exp_log hz_ne]
          have h4 : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          unfold zPowUhp; rw [mul_pow, ← Complex.ofReal_pow, h4, hz_c, zpow_neg, zpow_two, div_eq_mul_inv]; push_cast; ring
        have hexp3 : Complex.exp (Complex.I * u0Sol P b s) ^ 3 = Complex.exp (3 * Complex.I * u0Sol P b s) := by
          rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        have halg : ∀ (M0 u0 z zPow E1 E3 : ℂ), z ≠ 0 → zPow ^ 3 = 4 / z ^ 2 → E1 ^ 3 = E3 →
            -(2 / z ^ 2) * u0 - (-(M0 - (Complex.I / 6) * (zPow * E1) ^ 3) -
              (Complex.I / 6) * zPow ^ 3 * (E3 - 1 - 3 * Complex.I * u0)) =
            M0 - (2 * Complex.I) / (3 * z ^ 2) := fun M0 u0 z zPow E1 E3 hz hzp hE => by
          rw [mul_pow, hzp, hE]; field_simp [hz]; ring_nf; rw [Complex.I_sq]; ring
        unfold rhsU0 expRem2 phi0UhpDeriv
        exact halg _ _ _ _ _ _ hz_ne hzp3 hexp3
    intro s hs
    have hd_u' : HasDerivAt (u0Sol' P b) (opM P (forceMean0 P b (u0Sol P b)) s - phi0UhpDeriv b s) s := by
      rw [← hdu'_eq s hs]; exact (hdiff_u'.differentiableAt (hU_open.mem_nhds (huhp_sub hs))).hasDerivAt
    exact ((hasDerivAt_phi0Uhp hb0_pos hs).1.add hd_u').congr_deriv (by ring)
  exact fun s hs => ⟨hdu_uhp s hs, hmean_ode s hs⟩

theorem uhp_holo_and_mean_ode {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_1 C_u C_v C_G : ℝ,
      1025 ≤ b_1 ∧ 1 ≤ C_u ∧ 1 ≤ C_v ∧ 0 ≤ C_G ∧
      ∀ {b : ℝ}, b_1 ≤ b →
        DifferentiableOn ℂ (u0Sol P b) { s : ℂ | (-1 : ℝ) < s.im } ∧
        DifferentiableOn ℂ (u0Sol' P b) { s : ℂ | (-1 : ℝ) < s.im } ∧
        (∀ r : ZMod 3, DifferentiableOn ℂ (fun s => v0Sol P b (u0Sol P b) s r) { s : ℂ | (-1 : ℝ) < s.im }) ∧
        (∀ r : ZMod 3, DifferentiableOn ℂ (fun s => v0Sol P (b - 1) (u0Sol P (b - 1)) s r) openUhp0) ∧
        (∀ s ∈ uhp, ∀ r : ZMod 3, ‖v0Sol P (b - 1) (u0Sol P (b - 1)) s r‖ ≤ C_v * (rho0 (b - 1) s) ^ (-((2 : ℝ) / 3))) ∧
        ∀ s ∈ uhp,
          HasDerivAt (u0Sol P b) (u0Sol' P b s) s ∧
          HasDerivAt (fun w => phi0Uhp b w + u0Sol' P b w) (opM P (forceMean0 P b (u0Sol P b)) s) s ∧
          ‖u0Sol P b s‖ ≤ C_u * (rho0 b s) ^ (-(4 : ℝ) / 3) ∧
          ‖u0Sol' P b s‖ ≤ C_u * (rho0 b s) ^ (-(7 : ℝ) / 3) ∧
          avg3 (v0Sol P b (u0Sol P b) s) = 0 ∧
          ∀ r : ZMod 3,
            HasDerivAt (fun w => v0Sol P b (u0Sol P b) w r)
              (deriv (fun w => v0Sol P b (u0Sol P b) w r) s) s ∧
            HasDerivAt (fun w => G0Sol P b w r) (Complex.I * U0Sol P b s r * G0Sol P b s r) s ∧
            v0Sol P b (u0Sol P b) s r = -opB P (fun w r' => Complex.I * G0Sol P b w r') s r ∧
            ‖v0Sol P b (u0Sol P b) s r‖ ≤ C_v * (rho0 b s) ^ (-((2 : ℝ) / 3)) ∧
            ‖G0Sol P b s r‖ ≤ C_G * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by
  obtain ⟨b_0, R_u, C_v, C_rhs, hb01024, hRu1, hCv1, hCrhs_nn, hsmall0, hlim⟩ := tendsto_uSol_vSol_tShift P
  obtain ⟨b_vit, hbvit1024, hvit⟩ := uhp_vitali_holo P
  let b_base : ℝ := max b_0 b_vit
  let C_G : ℝ := 4 * Real.exp 2
  have hb_base_1024 : 1024 ≤ b_base := hb01024.trans (le_max_left _ _)
  refine ⟨b_base + 1, R_u, C_v, C_G, by linarith, hRu1, hCv1, by positivity, ?_⟩
  intro b hb
  let b' : ℝ := b - 1
  have hb' : b_base ≤ b' := by dsimp [b']; linarith
  have hb'_0 : b_0 ≤ b' := (le_max_left _ _).trans hb'
  have hb'_vit : b_vit ≤ b' := (le_max_right _ _).trans hb'
  have hb1 : 1 ≤ b := by linarith
  have hb0_pos : 0 < b := by linarith
  have hb_0 : b_0 ≤ b := hb'_0.trans (by dsimp [b']; linarith)
  have hb_eq : b' + 1 = b := by dsimp [b']; ring
  have hopen_u : IsOpen openUhp0 := isOpen_lt continuous_const Complex.continuous_im
  have hU_open : IsOpen { s : ℂ | (-1 : ℝ) < s.im } := isOpen_lt continuous_const Complex.continuous_im
  have huhp_sub : uhp ⊆ { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    change (-1 : ℝ) < s.im; linarith [show 0 ≤ s.im from hs]
  have hsh_mem : ∀ s ∈ { s : ℂ | (-1 : ℝ) < s.im }, s + Complex.I ∈ openUhp0 := fun s hs => by
    change 0 < (s + Complex.I).im; simp only [Complex.add_im, Complex.I_im]; linarith [show (-1 : ℝ) < s.im from hs]
  obtain ⟨hdiff_u0_b', hdiff_u0'_b', hdiff_v0_b'⟩ := hvit hb'_vit
  have hdiff_u_big : DifferentiableOn ℂ (u0Sol P b) { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    have h1 := (hdiff_u0_b'.differentiableAt (hopen_u.mem_nhds (hsh_mem s hs))).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const Complex.I)
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hs) fun w _ =>
      by simpa [hb_eq] using (uhp_shift_all_im P b' w).1)).differentiableAt.differentiableWithinAt
  have hdiff_u'_big : DifferentiableOn ℂ (u0Sol' P b) { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    have h1 := (hdiff_u0'_b'.differentiableAt (hopen_u.mem_nhds (hsh_mem s hs))).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const Complex.I)
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hs) fun w _ =>
      by simpa [hb_eq] using (uhp_shift_all_im P b' w).2.1)).differentiableAt.differentiableWithinAt
  have hdiff_v_big : ∀ r : ZMod 3, DifferentiableOn ℂ (fun s => v0Sol P b (u0Sol P b) s r) { s : ℂ | (-1 : ℝ) < s.im } := fun r s hs => by
    have h1 := ((hdiff_v0_b' r).differentiableAt (hopen_u.mem_nhds (hsh_mem s hs))).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const Complex.I)
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hs) fun w _ =>
      by simpa [hb_eq] using (uhp_shift_all_im P b' w).2.2 r)).differentiableAt.differentiableWithinAt
  have hG_b : ∀ s ∈ uhp, ∀ r : ZMod 3, ‖G0Sol P b s r‖ ≤ C_G * (rho0 b s) ^ (-((2 : ℝ) / 3)) := fun s hs r => by
    have hl := hlim hb_0 s hs
    have hu_le1 : ‖u0Sol P b s‖ ≤ 1 := hl.2.2.1.trans (by
      calc R_u * (rho0 b s) ^ (-(4 : ℝ) / 3) ≤ R_u * b ^ (-(4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb0_pos (rho0_bounds_norm_zLim hb1 hs).1 (by norm_num)) (by linarith)
        _ ≤ R_u * b_0 ^ (-(4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb_0 (by norm_num)) (by linarith)
        _ ≤ 1 := hsmall0)
    have hv_le1 : ‖v0Sol P b (u0Sol P b) s r‖ ≤ 1 := (hl.2.2.2.2.2.2.2 r).2.1
    unfold G0Sol gLim0
    rw [norm_mul, norm_mul, norm_eMode3, one_mul, Complex.norm_exp]
    have hre : (Complex.I * (u0Sol P b s + v0Sol P b (u0Sol P b) s r)).re ≤ 2 :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_add_le _ _).trans (by linarith))
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb1.trans (rho0_bounds_norm_zLim hb1 hs).1)
    calc ‖zPowUhp b s‖ * Real.exp (Complex.I * (u0Sol P b s + v0Sol P b (u0Sol P b) s r)).re
        ≤ (4 * (rho0 b s) ^ (-((2 : ℝ) / 3))) * Real.exp 2 :=
          mul_le_mul ((zPowUhp_bounds_and_derivs hb1).1 s hs) (Real.exp_le_exp.mpr hre)
            (Real.exp_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
      _ = C_G * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by dsimp [C_G]; ring
  have hode := uhp_mean_ode_of_holo P hb1 (by positivity) hCrhs_nn hdiff_u_big hdiff_u'_big hdiff_v_big hG_b
    (fun s hs => (hlim hb_0 s hs).2.2.2.2.1) (fun s hs => (hlim hb_0 s hs).2.2.2.2.2.1)
    (fun s hs => (hlim hb_0 s hs).2.2.2.2.2.2.1)
  refine ⟨hdiff_u_big, hdiff_u'_big, hdiff_v_big, hdiff_v0_b',
    fun s hs r => ((hlim hb'_0 s hs).2.2.2.2.2.2.2 r).2.2.1, fun s hs => ?_⟩
  have hl := hlim hb_0 s hs
  refine ⟨(hode s hs).1, (hode s hs).2, hl.2.2.1, hl.2.2.2.1, (hl.2.2.2.2.2.2.2 0).2.2.2.1, fun r => ?_⟩
  have hd_v : HasDerivAt (fun w => v0Sol P b (u0Sol P b) w r)
      (deriv (fun w => v0Sol P b (u0Sol P b) w r) s) s :=
    ((hdiff_v_big r).differentiableAt (hU_open.mem_nhds (huhp_sub hs))).hasDerivAt
  have hd_G : HasDerivAt (fun w => G0Sol P b w r) (Complex.I * U0Sol P b s r * G0Sol P b s r) s := by
    have hdz := (zPowUhp_bounds_and_derivs hb1).2.1 s hs
    have hde := ((((hode s hs).1).add hd_v).const_mul Complex.I).cexp
    refine ((hdz.const_mul (eMode3 r)).mul hde).congr_deriv ?_
    dsimp only [Pi.add_apply]; unfold G0Sol gLim0 U0Sol phi0Uhp; ring
  exact ⟨hd_v, hd_G, (hl.2.2.2.2.2.2.2 r).2.2.2.2, (hl.2.2.2.2.2.2.2 r).2.2.1, hG_b s hs r⟩

end R01
end Splitting
end SmallParameterStandardMap
