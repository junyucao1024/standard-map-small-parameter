module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b1b1_LambdaXHelpers

@[expose] public section

/-!
# R22 Step 6a2b2a2b1b2a: Unified `X`-Arm Curve, `LambdaXAt` & Global `U_az` Matching

Provides the geometric and matching primitives for the `X`-scale (`X_off = 99 x / 100`) transfer
and shear package (`R21` L105–133, `R22` L57–64):
1. Elementary CLM, determinant, Cauchy gap, reality, and subrange-arm helpers.
2. `xArmCurve` & `xArmCurve_props`: glues `out_X.u_arm` (deep `[J, u_last]`) with terminal maps
   `Ψ j (out_X.u_arm u_last w)` (`[u_last, a]`) into a single holomorphic arm curve on `ball 0 (R_X + 1)`.
3. `LambdaXAt`: bundled pointwise `X`-scale data `(out_X, out_in, γ, L_aJ_X, L_Jz_X, D_a_X, lam_X)`.
4. `lambda_X_matches_global_U_az`: exact algebraic matching identity
   `e^{-2 X_off} lam_X (e^{-d} t) = e^{-2 x} U_az t` against any witness of `global_motion_at_a_and_N`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Elementary Algebraic, Cauchy, Reality & Block-Covering Helpers -/

lemma clm2C_adj_norm2C_le {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ v : ℂ × ℂ, norm2C (L v) ≤ M * norm2C v) (v : ℂ × ℂ) :
    norm2C (clm2C_adj L v) ≤ 4 * M * norm2C v := by
  have h10 : norm2C (L (1, 0)) ≤ M := by
    have h := hL (1, 0); rwa [show norm2C ((1 : ℂ), (0 : ℂ)) = 1 by simp [norm2C], mul_one] at h
  have h01 : norm2C (L (0, 1)) ≤ M := by
    have h := hL (0, 1); rwa [show norm2C ((0 : ℂ), (1 : ℂ)) = 1 by simp [norm2C], mul_one] at h
  have hc1 : ∀ u : ℂ × ℂ, ‖u.1‖ ≤ norm2C u := fun u =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hc2 : ∀ u : ℂ × ℂ, ‖u.2‖ ≤ norm2C u := fun u =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hadd : ∀ u : ℂ × ℂ, norm2C u ≤ ‖u.1‖ + ‖u.2‖ := fun u =>
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg u.1, norm_nonneg u.2]⟩
  have ha1 : ‖(clm2C_adj L v).1‖ ≤ 2 * M * norm2C v := by
    rw [clm2C_adj_apply]
    calc ‖(L (0, 1)).2 * v.1 - (L (0, 1)).1 * v.2‖
        ≤ ‖(L (0, 1)).2‖ * ‖v.1‖ + ‖(L (0, 1)).1‖ * ‖v.2‖ := by
          simpa [norm_mul] using norm_sub_le ((L (0, 1)).2 * v.1) ((L (0, 1)).1 * v.2)
      _ ≤ M * norm2C v + M * norm2C v :=
          add_le_add (mul_le_mul ((hc2 _).trans h01) (hc1 v) (norm_nonneg _) hM)
            (mul_le_mul ((hc1 _).trans h01) (hc2 v) (norm_nonneg _) hM)
      _ = 2 * M * norm2C v := by ring
  have ha2 : ‖(clm2C_adj L v).2‖ ≤ 2 * M * norm2C v := by
    rw [clm2C_adj_apply]
    calc ‖-(L (1, 0)).2 * v.1 + (L (1, 0)).1 * v.2‖
        ≤ ‖(L (1, 0)).2‖ * ‖v.1‖ + ‖(L (1, 0)).1‖ * ‖v.2‖ := by
          simpa [norm_mul, norm_neg] using norm_add_le (-(L (1, 0)).2 * v.1) ((L (1, 0)).1 * v.2)
      _ ≤ M * norm2C v + M * norm2C v :=
          add_le_add (mul_le_mul ((hc2 _).trans h10) (hc1 v) (norm_nonneg _) hM)
            (mul_le_mul ((hc1 _).trans h10) (hc2 v) (norm_nonneg _) hM)
      _ = 2 * M * norm2C v := by ring
  exact (hadd _).trans (by linarith)

lemma norm_det2C_le (u v : ℂ × ℂ) : ‖Step3.det2C u v‖ ≤ 2 * norm2C u * norm2C v := by
  have hc1 : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ norm2C z := fun z =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hc2 : ∀ z : ℂ × ℂ, ‖z.2‖ ≤ norm2C z := fun z =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  unfold Step3.det2C
  calc ‖u.1 * v.2 - u.2 * v.1‖
      ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by simpa [norm_mul] using norm_sub_le (u.1 * v.2) (u.2 * v.1)
    _ ≤ norm2C u * norm2C v + norm2C u * norm2C v :=
        add_le_add (mul_le_mul (hc1 u) (hc2 v) (norm_nonneg _) (Real.sqrt_nonneg _))
          (mul_le_mul (hc2 u) (hc1 v) (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * norm2C u * norm2C v := by ring

lemma isFrameShearC_of_det_one_vel {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {D_src V_src D_dst V_dst : ℂ × ℂ}
    (hdetL : Step3.det2C (L (1, 0)) (L (0, 1)) = 1)
    (hsrc : Step3.det2C D_src V_src = 1) (hdst : Step3.det2C D_dst V_dst = 1)
    (hvel : L V_src = V_dst) :
    IsFrameShearC L D_src V_src D_dst V_dst (Step3.det2C D_dst (L D_src)) := by
  refine ⟨hvel, ?_⟩
  have h1 : Step3.det2C (L D_src) V_dst = 1 := by
    have hd := det2C_clm_apply L D_src V_src
    rw [hvel, hsrc, mul_one] at hd
    unfold Step3.det2C at hdetL hd ⊢; linear_combination hd + hdetL
  unfold Step3.det2C at hdst h1 ⊢
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -(L D_src).1 * hdst + D_dst.1 * h1
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -(L D_src).2 * hdst + D_dst.2 * h1

lemma norm2C_deriv_le_of_closedBall_gap {R₁ R₂ R_out M : ℝ}
    (hR1 : 0 ≤ R₁) (hR12 : R₁ < R₂) (hR2out : R₂ < R_out) (hM : 0 ≤ M)
    {f : ℂ → ℂ × ℂ} (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R_out))
    (hf_bd : ∀ w ∈ closedBall (0 : ℂ) R₂, norm2C (f w) ≤ M) :
    ∀ t ∈ closedBall (0 : ℂ) R₁, norm2C (deriv f t) ≤ 2 * M / (R₂ - R₁) := fun t ht => by
  have hsub : closedBall (0 : ℂ) R₂ ⊆ ball (0 : ℂ) R_out := closedBall_subset_ball hR2out
  have ht_in : t ∈ ball (0 : ℂ) R_out := hsub (closedBall_subset_closedBall hR12.le ht)
  have hd_at : DifferentiableAt ℂ f t := hf_diff.differentiableAt (isOpen_ball.mem_nhds ht_in)
  have hfst : deriv (fun z => (f z).1) t = (deriv f t).1 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd_at.hasDerivAt).deriv
  have hsnd : deriv (fun z => (f z).2) t = (deriv f t).2 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd_at.hasDerivAt).deriv
  have hb1 : ‖(deriv f t).1‖ ≤ M / (R₂ - R₁) := by
    rw [← hfst]
    exact norm_deriv_le_of_closedBall isOpen_ball hR1 hR12 hM hsub
      (differentiable_fst.comp_differentiableOn hf_diff)
      (fun w hw => (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans (hf_bd w hw)) t ht
  have hb2 : ‖(deriv f t).2‖ ≤ M / (R₂ - R₁) := by
    rw [← hsnd]
    exact norm_deriv_le_of_closedBall isOpen_ball hR1 hR12 hM hsub
      (differentiable_snd.comp_differentiableOn hf_diff)
      (fun w hw => (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans (hf_bd w hw)) t ht
  have hadd : norm2C (deriv f t) ≤ ‖(deriv f t).1‖ + ‖(deriv f t).2‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (deriv f t).1, norm_nonneg (deriv f t).2]⟩
  calc norm2C (deriv f t) ≤ M / (R₂ - R₁) + M / (R₂ - R₁) := hadd.trans (add_le_add hb1 hb2)
    _ = 2 * M / (R₂ - R₁) := by ring

lemma eucCompC_smul_ne_zero {c : ℂ} (hc : c ≠ 0) (v : ℂ × ℂ) :
    eucCompC (c • v) = c⁻¹ • eucCompC v := by
  unfold eucCompC
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    (have hden : (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring) <;>
    rw [hden] <;> field_simp [hc]

lemma valleyAltCompC_smul_ne_zero (e₀ : ℝ × ℝ) {c : ℂ} (_hc : c ≠ 0) (v : ℂ × ℂ) :
    valleyAltCompC e₀ (c • v) = c⁻¹ • valleyAltCompC e₀ v := by
  unfold valleyAltCompC Step3.det2C
  have hdet : (ofReal2 e₀).1 * (c • v).2 - (ofReal2 e₀).2 * (c • v).1 =
      c * ((ofReal2 e₀).1 * v.2 - (ofReal2 e₀).2 * v.1) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hdet, mul_inv, smul_smul, mul_comm]

lemma fderiv_real_axis_im_zero {Φ : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U)
    (hreal : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U → (Φ (u, v)).1.im = 0 ∧ (Φ (u, v)).2.im = 0)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ U) (hζim : ζ.1.im = 0 ∧ ζ.2.im = 0)
    {e : ℂ × ℂ} (heim : e.1.im = 0 ∧ e.2.im = 0) :
    (fderiv ℂ Φ ζ e).1.im = 0 ∧ (fderiv ℂ Φ ζ e).2.im = 0 := by
  have hda : DifferentiableAt ℂ Φ ζ := hΦ.differentiableAt (hU.mem_nhds hζ)
  have hlin : HasDerivAt (fun t : ℂ => ζ + t • e) e (0 : ℂ) := by
    simpa using (hasDerivAt_const (0 : ℂ) ζ).fun_add ((hasDerivAt_id (0 : ℂ)).smul_const e)
  have hcomp : HasDerivAt (fun t : ℂ => Φ (ζ + t • e)) (fderiv ℂ Φ ζ e) (0 : ℂ) :=
    (by simpa using hda.hasFDerivAt : HasFDerivAt Φ (fderiv ℂ Φ ζ) (ζ + (0 : ℂ) • e)).comp_hasDerivAt (0 : ℂ) hlin
  have hR : HasDerivAt (fun s : ℝ => Φ (ζ + (s : ℂ) • e)) (fderiv ℂ Φ ζ e) 0 := by
    have h1 := hcomp.hasFDerivAt.restrictScalars ℝ
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
    have h1' : HasFDerivAt (fun t : ℂ => Φ (ζ + t • e))
        ((ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℂ Φ ζ e)).restrictScalars ℝ) ((0 : ℝ) : ℂ) := by
      simpa using h1
    simpa [Function.comp_def] using h1'.comp_hasDerivAt (0 : ℝ) h2
  have hcont : Continuous (fun s : ℝ => ζ + (s : ℂ) • e) :=
    continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)
  have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ζ + (s : ℂ) • e ∈ U :=
    hcont.continuousAt.eventually (by simpa using hU.mem_nhds hζ)
  have hev_im : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (Φ (ζ + (s : ℂ) • e)).1.im = 0 ∧ (Φ (ζ + (s : ℂ) • e)).2.im = 0 :=
    hev.mono fun s hs => by
      have hre : ζ + (s : ℂ) • e = (((ζ.1.re + s * e.1.re : ℝ) : ℂ), ((ζ.2.re + s * e.2.re : ℝ) : ℂ)) := by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [hζim.1, hζim.2, heim.1, heim.2]
      rw [hre]; exact hreal _ _ (hre ▸ hs)
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hR)
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hR)
  exact ⟨(by simpa [Complex.imCLM] using h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev_im.mono fun s h => h.1))),
    (by simpa [Complex.imCLM] using h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev_im.mono fun s h => h.2)))⟩

lemma clm_real_apply {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {v : ℂ × ℂ}
    (h10 : (L (1, 0)).1.im = 0 ∧ (L (1, 0)).2.im = 0)
    (h01 : (L (0, 1)).1.im = 0 ∧ (L (0, 1)).2.im = 0)
    (hv : v.1.im = 0 ∧ v.2.im = 0) :
    (L v).1.im = 0 ∧ (L v).2.im = 0 := by
  have heq : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [heq]
  conv_rhs => rw [heq]
  rw [map_add, map_smul, map_smul]
  exact ⟨by simp [h10.1, h01.1, hv.1, hv.2], by simp [h10.2, h01.2, hv.1, hv.2]⟩

lemma blockCompCLM_congr_local {L₁ L₂ : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {n : ℕ}
    (h : ∀ s < n, L₁ s = L₂ s) : blockCompCLM L₁ n = blockCompCLM L₂ n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [blockCompCLM, blockCompCLM, h m (Nat.lt_succ_self m), ih fun s hs => h s (Nat.lt_succ_of_lt hs)]

private lemma exists_block_covering {N : ℕ} {idx : Fin (N + 1) → ℕ}
    (hmono : StrictMono idx) {s₁ s₂ : Fin (N + 1)} (_hs : s₁.val ≤ s₂.val)
    {m : ℕ} (hm1 : idx s₁ ≤ m) (hm2 : m < idx s₂) :
    ∃ r : Fin N, s₁.val ≤ r.val ∧ r.val < s₂.val ∧ idx r.castSucc ≤ m ∧ m < idx r.succ := by
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun s => idx s ≤ m
  have hSne : S.Nonempty := ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩⟩
  let s := S.max' hSne
  have hs_le : idx s ≤ m := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hs1_le : s₁.val ≤ s.val := Finset.le_max' S s₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
  have hs_lt : s.val < s₂.val := by
    by_contra hge; push Not at hge
    have hle : idx s₂ ≤ idx s := hmono.monotone hge
    omega
  refine ⟨⟨s.val, by omega⟩, hs1_le, hs_lt, hs_le, ?_⟩
  by_contra hge; push Not at hge
  have hmem : (⟨s.val, by omega⟩ : Fin N).succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hmax := Finset.le_max' S (⟨s.val, by omega⟩ : Fin N).succ hmem
  exact Nat.not_succ_le_self s.val hmax

namespace ArmDate

/-- Each single step of the deep arm belongs to a block. Index it by
the distance of the end closer to the peak, in either orientation. -/
lemma step_block {N : ℕ} {idx : Fin (N + 1) → ℕ}
    (hmono : StrictMono idx) {s₁ s₂ : Fin (N + 1)} (hs : s₁.val ≤ s₂.val)
    (J : ℤ) (dir : Bool) {i : ℤ} :
    let atIdx := fun r => if dir then J - (idx r : ℤ) else J + (idx r : ℤ)
    min (atIdx s₁) (atIdx s₂) ≤ i → i < max (atIdx s₁) (atIdx s₂) →
    ∃ r : Fin N, r.val < s₂.val ∧ min (atIdx r.castSucc) (atIdx r.succ) ≤ i ∧
      i < max (atIdx r.castSucc) (atIdx r.succ) := by
  intro atIdx hlo hhi
  let m := if dir then (J - (i + 1)).toNat else (i - J).toNat
  have hle := hmono.monotone (show s₁ ≤ s₂ from hs)
  have hm : idx s₁ ≤ m ∧ m < idx s₂ := by
    cases dir <;> simp only [m, atIdx, Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢ <;> omega
  obtain ⟨r, _, hr, hr₁, hr₂⟩ := exists_block_covering hmono hs hm.1 hm.2
  refine ⟨r, hr, ?_⟩
  cases dir <;> simp only [m, atIdx, Bool.false_eq_true, ↓reduceIte] at hlo hhi hr₁ hr₂ ⊢ <;> omega

lemma whole_block {N : ℕ} {idx : Fin (N + 1) → ℕ} (hzero : idx 0 = 0)
    (hmono : StrictMono idx) {J last i : ℤ} {dir : Bool}
    (he : (if dir then J - (idx (Fin.last N) : ℤ) else J + (idx (Fin.last N) : ℤ)) = last)
    (hi : min J last ≤ i) (hi' : i < max J last) :
    ∃ r : Fin N,
      let u := if dir then J - (idx r.castSucc : ℤ) else J + (idx r.castSucc : ℤ)
      let v := if dir then J - (idx r.succ : ℤ) else J + (idx r.succ : ℤ)
      i ∈ Finset.Icc (min u v) (max u v) ∧ i + 1 ∈ Finset.Icc (min u v) (max u v) := by
  have h := step_block hmono (s₁ := 0) (s₂ := Fin.last N) (Nat.zero_le _) J dir (i := i)
  simp only [hzero, Nat.cast_zero, sub_zero, add_zero, ite_self, he] at h
  obtain ⟨r, _, h₁, h₂⟩ := h hi hi'
  exact ⟨r, Finset.mem_Icc.mpr ⟨h₁, h₂.le⟩,
    Finset.mem_Icc.mpr ⟨h₁.trans (lt_add_one i).le, h₂⟩⟩

lemma first {J a : ℤ} {dir : Bool} (h : if dir then a < J else J < a) :
    (if !dir then min J a else max J a) = J := by
  cases dir
  · exact min_eq_left (show J < a from h).le
  · exact max_eq_left (show a < J from h).le

end ArmDate

/-- Holomorphicity, vanishing at `0`, germ-disk containment, and one-step `centeredSectionLiftStep`
recursion for `out.u_arm` across any subrange `[s₁, s₂]` of a `DeepArmMotionOutput`. -/
lemma deepArm_u_arm_holo_and_step_on_subrange {d_plus d_minus h_mult b : ℝ → ℝ} {C κ C_tr C_adj M_cut R : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ} {v_J : ℝ × ℝ} {d_J : ℝ}
    (out : DeepArmMotionOutput F k orb H J goNeg armLen splitIdx v_J d_J κ C_tr C_adj M_cut)
    (s₁ s₂ : Fin (out.numBlocks + 1)) (hs : s₁.val ≤ s₂.val)
    (hκ : 0 < κ) (hR_le : R ≤ Real.exp (8 * κ * H (if goNeg then J - (out.idx s₂ : ℤ) else J + (out.idx s₂ : ℤ)))) :
    let u₁ := if goNeg then J - (out.idx s₁ : ℤ) else J + (out.idx s₁ : ℤ)
    let u₂ := if goNeg then J - (out.idx s₂ : ℤ) else J + (out.idx s₂ : ℤ)
    (∀ i ∈ Set.Icc (min u₁ u₂) (max u₁ u₂),
      DifferentiableOn ℂ (out.u_arm i) (ball (0 : ℂ) R) ∧ out.u_arm i 0 = (0, 0) ∧
      ∀ y : ℝ, |y| < R → (out.u_arm i y).1.im = 0 ∧ (out.u_arm i y).2.im = 0) ∧
    (∀ i : ℤ, min u₁ u₂ ≤ i → i < max u₁ u₂ → ∀ w ∈ ball (0 : ℂ) R,
      ‖(out.u_arm i w).1‖ ^ 2 + ‖(out.u_arm i w).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      out.u_arm (i + 1) w = centeredSectionLiftStep F k (orb i) (out.u_arm i w)) := by
  intro u₁ u₂
  have hle12 : out.idx s₁ ≤ out.idx s₂ := out.idx_strictMono.monotone hs
  have hblk_R : ∀ r' : Fin out.numBlocks, r'.val < s₂.val →
      R ≤ Real.exp (8 * κ * H (if goNeg then J - (out.idx r'.castSucc : ℤ) else J + (out.idx r'.castSucc : ℤ))) :=
    fun r' hr' => hR_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (out.boundary_running_min s₂ (out.idx r'.castSucc) (out.idx_strictMono.monotone (by show r'.val ≤ s₂.val; omega)))
      (by positivity)))
  refine ⟨fun i hi => ?_, fun i hi1 hi2 w hw => ?_⟩
  · by_cases hiu : i = u₂
    · subst hiu
      have hbb := out.boundary_bounds s₂
      exact ⟨hbb.2.1.mono (ball_subset_ball hR_le), hbb.1, fun y hy => hbb.2.2.1 y (lt_of_lt_of_le hy hR_le)⟩
    · simp only [Set.mem_Icc] at hi
      have hm1 : out.idx s₁ ≤ (J - i).natAbs := by
        dsimp only [u₁, u₂] at hi; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> omega
      have hm2 : (J - i).natAbs < out.idx s₂ := by
        dsimp only [u₁, u₂] at hi hiu; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi hiu ⊢ <;> omega
      obtain ⟨r', _, hr2_lt, hr1, hr2⟩ := exists_block_covering out.idx_strictMono hs hm1 hm2
      have hbi := (out.block_bounds r').1 i (Finset.mem_Icc.mpr (by
        dsimp only [u₁, u₂] at hi; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> omega))
      have hRr := hblk_R r' hr2_lt
      exact ⟨hbi.2.1.mono (ball_subset_ball hRr), hbi.1, fun y hy => hbi.2.2.1 y (lt_of_lt_of_le hy hRr)⟩
  · obtain ⟨r', hr, hl, hu⟩ := ArmDate.step_block out.idx_strictMono hs J goNeg (i := i) hi1 hi2
    exact (out.block_bounds r').2 i hl hu w (ball_subset_ball (hblk_R r' hr) hw)

/-! ## 2. Unified `X`-Arm Curve `xArmCurve` (Deep + Terminal) -/

/-- Glues a deep arm `u_deep` (defined on `[min J u_last, max J u_last]`) with terminal outward
maps `Ψ j` (`j ≤ K_fix`) on `[min u_last a, max u_last a]`, where `u_last = inwardDate a goNeg K_fix`. -/
def xArmCurve (u_deep : ℤ → ℂ → ℂ × ℂ) (Ψ : ℕ → ℂ × ℂ → ℂ × ℂ)
    (a u_last : ℤ) (K_fix : ℕ) (i : ℤ) (w : ℂ) : ℂ × ℂ :=
  if min u_last a ≤ i ∧ i ≤ max u_last a ∧ (i - a).natAbs < K_fix then
    Ψ (i - a).natAbs (u_deep u_last w)
  else
    u_deep i w

namespace ArmDate

variable {dir : Bool} {J a i : ℤ} {K : ℕ}

lemma deep_eq {m : ℕ} (u : ℤ → ℂ → ℂ × ℂ) (Ψ : ℕ → ℂ × ℂ → ℂ × ℂ)
    (he : (if dir then J - (m : ℤ) else J + (m : ℤ)) = inwardDate a dir K)
    (hi : i ∈ Set.Icc (min J (inwardDate a dir K)) (max J (inwardDate a dir K))) (w : ℂ) :
    xArmCurve u Ψ a (inwardDate a dir K) K i w = u i w := by
  unfold xArmCurve
  refine ite_eq_right (fun h => ?_)
  cases dir <;> simp only [inwardDate, Set.mem_Icc, Bool.false_eq_true, ↓reduceIte] at he hi h <;> omega

lemma terminal_eq (u : ℤ → ℂ → ℂ × ℂ) {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ}
    (hid : Ψ K = id) {j : ℕ} (hj : j ≤ K) (w : ℂ) :
    xArmCurve u Ψ a (inwardDate a dir K) K (inwardDate a dir j) w =
      Ψ j (u (inwardDate a dir K) w) := by
  have hd : (inwardDate a dir j - a).natAbs = j := by cases dir <;> simp [inwardDate]
  unfold xArmCurve
  rw [hd]
  rcases hj.eq_or_lt with he | hlt
  · subst j
    simp only [lt_self_iff_false, and_false, ↓reduceIte, hid, id_eq]
  · refine ite_eq_left ⟨?_, ?_, hlt⟩ <;>
      cases dir <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- On either side of the peak the terminal steps have consecutive dates
in the order dictated by the direction of the arm. -/
lemma terminal_step (h : if dir then a < J else J < a)
    (hi : min J a ≤ i) (hi' : i < max J a)
    (hout : ¬(min J (inwardDate a dir K) ≤ i ∧ i + 1 ≤ max J (inwardDate a dir K))) :
    ∃ j < K, i = inwardDate a dir (if dir then j else j + 1) ∧
      i + 1 = inwardDate a dir (if dir then j + 1 else j) := by
  cases dir
  · refine ⟨(a - (i + 1)).toNat, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, inwardDate] at h hout ⊢
    omega
  · refine ⟨(i - a).toNat, ?_⟩
    simp only [↓reduceIte, inwardDate] at h hout ⊢
    omega

lemma terminal_point (h : if dir then a < J else J < a)
    (hi : min J a ≤ i ∧ i ≤ max J a)
    (hout : ¬(min J (inwardDate a dir K) ≤ i ∧ i ≤ max J (inwardDate a dir K))) :
    (i - a).natAbs ≤ K ∧ i = inwardDate a dir (i - a).natAbs := by
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte, inwardDate] at h hout ⊢ <;> omega

end ArmDate

lemma xArmCurve_props {d_plus d_minus h_mult b : ℝ → ℝ} {C κ C_tr C_adj M_cut R_X R_in : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J a : ℤ} {goNeg : Bool} {v_J : ℝ × ℝ} {d_J : ℝ} {K_fix : ℕ}
    (out_X : DeepArmMotionOutput F k orb H J goNeg (J - a).natAbs 0 v_J d_J κ C_tr C_adj M_cut)
    {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ}
    (hκ : 0 < κ) (_hRX : 1 ≤ R_X) (hRin : 0 < R_in)
    (hord : if goNeg then a < J else J < a)
    (hK_eq : (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix)
    (hu_last_eq : (if goNeg then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
      else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = inwardDate a goNeg K_fix)
    (hRX_rad : R_X + 2 ≤ Real.exp (8 * κ * H (inwardDate a goNeg K_fix)))
    (hu_in : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm (inwardDate a goNeg K_fix) w) < R_in / 2)
    (hΨ_id : Ψ K_fix = id)
    (hΨ_diff : ∀ j ≤ K_fix, DifferentiableOn ℂ (Ψ j) (ball ((0 : ℂ), (0 : ℂ)) R_in))
    (hΨ_0 : ∀ j ≤ K_fix, Ψ j (0, 0) = (0, 0))
    (hΨ_real : ∀ j ≤ K_fix, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
      (Ψ j (u, v)).1.im = 0 ∧ (Ψ j (u, v)).2.im = 0)
    (hΨ_step : ∀ j < K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
      if goNeg then
        centeredSectionLiftStep F k (orb (inwardDate a true j)) (Ψ j ζ) = Ψ (j + 1) ζ
      else
        Ψ j ζ = centeredSectionLiftStep F k (orb (inwardDate a false (j + 1))) (Ψ (j + 1) ζ)) :
    let u_last := inwardDate a goNeg K_fix
    let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
    (∀ w, γ J w = out_X.u_arm J w) ∧
    (∀ w, γ a w = Ψ 0 (out_X.u_arm u_last w)) ∧
    (∀ i ∈ Set.Icc (min J u_last) (max J u_last), ∀ w, γ i w = out_X.u_arm i w) ∧
    (∀ j ≤ K_fix, ∀ w, γ (inwardDate a goNeg j) w = Ψ j (out_X.u_arm u_last w)) ∧
    (∀ i ∈ Set.Icc (min J a) (max J a),
      DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0) ∧
      ∀ y : ℝ, |y| < R_X + 1 → (γ i y).1.im = 0 ∧ (γ i y).2.im = 0) ∧
    (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
      γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) := by
  intro u_last γ
  have hdeep_eq : ∀ i ∈ Set.Icc (min J u_last) (max J u_last), ∀ w, γ i w = out_X.u_arm i w :=
    fun i hi w => ArmDate.deep_eq out_X.u_arm Ψ hu_last_eq hi w
  have hJ_eq : ∀ w, γ J w = out_X.u_arm J w := fun w =>
    hdeep_eq J ⟨min_le_left _ _, le_max_left _ _⟩ w
  have hterm_eq : ∀ j ≤ K_fix, ∀ w, γ (inwardDate a goNeg j) w = Ψ j (out_X.u_arm u_last w) :=
    fun _ hj w => ArmDate.terminal_eq out_X.u_arm hΨ_id hj w
  have hK_a : ∀ w, γ a w = Ψ 0 (out_X.u_arm u_last w) := by
    simpa only [inwardDate_zero] using hterm_eq 0 (Nat.zero_le _)
  have hdeep_all := deepArm_u_arm_holo_and_step_on_subrange (R := R_X + 1) out_X 0 (Fin.last out_X.numBlocks) (Nat.zero_le _)
    hκ (by rw [hu_last_eq]; linarith)
  simp only [out_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self, hu_last_eq] at hdeep_all
  have hbb_last := hdeep_all.1 u_last ⟨min_le_right _ _, le_max_right _ _⟩
  have hu_maps : MapsTo (out_X.u_arm u_last) (ball (0 : ℂ) (R_X + 1)) (ball ((0 : ℂ), (0 : ℂ)) R_in) := fun w hw => by
    show dist (out_X.u_arm u_last w) (0 : ℂ × ℂ) < R_in
    rw [dist_zero_right]
    have h1 := (Step2.norm_le_norm2C _).trans_lt (hu_in w (ball_subset_closedBall hw))
    linarith
  refine ⟨hJ_eq, hK_a, hdeep_eq, hterm_eq, fun i hi => ?_, fun i hi1 hi2 w hw => ?_⟩
  · by_cases hdeep : i ∈ Set.Icc (min J u_last) (max J u_last)
    · rw [show γ i = out_X.u_arm i from funext (hdeep_eq i hdeep)]
      exact hdeep_all.1 i hdeep
    · simp only [Set.mem_Icc] at hi hdeep
      obtain ⟨hj_le, hi_eq⟩ := ArmDate.terminal_point hord hi (K := K_fix) hdeep
      have heq : γ i = fun w => Ψ (i - a).natAbs (out_X.u_arm u_last w) := funext fun w => by
        conv_lhs => rw [hi_eq]; exact hterm_eq (i - a).natAbs hj_le w
      rw [heq]
      refine ⟨(hΨ_diff _ hj_le).comp hbb_last.1 hu_maps, by dsimp only; rw [hbb_last.2.1, hΨ_0 _ hj_le], fun y hy => ?_⟩
      dsimp only
      have hy_ball : (y : ℂ) ∈ ball (0 : ℂ) (R_X + 1) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy
      have him := hbb_last.2.2 y hy
      have hz_eq : out_X.u_arm u_last (y : ℂ) = (((out_X.u_arm u_last (y : ℂ)).1.re : ℂ),
          ((out_X.u_arm u_last (y : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl him.1) (Complex.ext rfl him.2)
      rw [hz_eq]
      exact hΨ_real _ hj_le _ _ (by rw [← hz_eq]; exact ball_subset_closedBall (hu_maps hy_ball))
  · by_cases hboth : min J u_last ≤ i ∧ i + 1 ≤ max J u_last
    · rw [hdeep_eq i ⟨hboth.1, (lt_add_one i).le.trans hboth.2⟩ w,
        hdeep_eq (i + 1) ⟨hboth.1.trans (lt_add_one i).le, hboth.2⟩ w]
      exact (hdeep_all.2 i hboth.1 hboth.2 w hw).2
    · have hζ_cb : out_X.u_arm u_last w ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in := ball_subset_closedBall (hu_maps hw)
      obtain ⟨j, hj, h₀, h₁⟩ := ArmDate.terminal_step hord hi1 hi2 (K := K_fix) hboth
      have hstep := hΨ_step j hj _ hζ_cb
      cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁ hstep
      · rw [h₁, hterm_eq j hj.le w, h₀, hterm_eq (j + 1) hj w]
        exact hstep
      · rw [h₁, hterm_eq (j + 1) hj w, h₀, hterm_eq j hj.le w]
        exact hstep.symm

/-! ## 3. Bundled Pointwise `LambdaXAt` Predicate -/

/-- Bundled pointwise `X`-scale (`X_off = 99 x / 100`) outer-to-valley transfer and shear data at
index `n`. Factoring this `Prop` keeps theorem return types compact and fast to typecheck. -/
def LambdaXAt {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (ω : T.Ω) (r c : ℕ) (isP : Bool)
    (R_X r_X M_D M_lam_rem C_tr_X C_adj_X M_X C_tr_in C_adj_in M_cut_in C_W R_in : ℝ)
    (K_fix : ℕ) (Ψ : ℕ → ℂ × ℂ → ℂ × ℂ) (n : ℕ) : Prop :=
  let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
  let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
  let v := if isP then T.axisP n ω else T.axisQ n ω
  let d_J := det2 (T.mainVec n r c ω J) v
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
  let s_X := Real.exp (x / 6 - X_off)
  let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / d_J) • v)
  ∃ (out_X : DeepArmMotionOutput F k orb (fun t => h t + X_off) J goNeg_out
        (J - a).natAbs 0 v d_J ((2 - T.lam) / 1000) C_tr_X C_adj_X M_X)
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
        J.natAbs 0 v d_J ((2 - T.lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (L_aJ_X L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    (lam_X : ℂ → ℂ),
    let u_last := inwardDate a goNeg_out K_fix
    let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
    let u_X_a := fun w => Ψ 0 (out_X.u_arm u_last w)
    let X_a_X := deriv u_X_a
    let D_a_X := fun w => eucCompC (X_a_X w)
    let Z_in_X := fun w => out_in.u_arm 0 ((s_X : ℂ) * w)
    let B_z_X := fun w => (Real.exp X_off : ℂ) • deriv Z_in_X w
    let T_az_X := fun w => (L_Jz_X w).comp (L_aJ_X w)
    (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix ∧
    (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
      else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = u_last ∧
    out_in.idx (Fin.last out_in.numBlocks) = J.natAbs ∧
    (∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm u_last w) < R_in / 2) ∧
    (∀ r' : Fin out_X.numBlocks,
      let u_r := if goNeg_out then J - (out_X.idx r'.castSucc : ℤ) else J + (out_X.idx r'.castSucc : ℤ)
      let u_next := if goNeg_out then J - (out_X.idx r'.succ : ℤ) else J + (out_X.idx r'.succ : ℤ)
      ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), ∀ j ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      ∀ w ∈ ball (0 : ℂ) (R_X + 2), norm2C (out_X.u_arm j w) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹) ∧
    (∀ i ∈ Set.Icc (min J a) (max J a),
      DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0) ∧
      ∀ y : ℝ, |y| < R_X + 1 → (γ i y).1.im = 0 ∧ (γ i y).2.im = 0) ∧
    (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
      γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) ∧
    DifferentiableOn ℂ lam_X (openBox R_X r_X) ∧
    (∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0) ∧
    (∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X deg.q w‖ ≤ M_lam_rem) ∧
    (∀ w ∈ closedBall (0 : ℂ) R_X,
      norm2C (B_z_X w - ofReal2 W_z) ≤ Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
      norm2C (B_z_X w) ≤ C_W * (2 + x) ^ C_W + 1) ∧
    (∀ w ∈ openBox R_X r_X,
      norm2C (D_a_X w) ≤ M_D ∧
      Step3.det2C (D_a_X w) (X_a_X w) = 1 ∧
      Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 ∧
      T_az_X w (X_a_X w) = deriv Z_in_X w ∧
      (Real.exp (-X_off) : ℂ) • T_az_X w (D_a_X w) =
        ((Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • B_z_X w) ∧
      (if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (γ (a + (s : ℤ)) w)) (J - a).toNat = L_aJ_X w
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (γ (J + (s : ℤ)) w)) (a - J).toNat).comp (L_aJ_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat).comp (L_Jz_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat))

/-! ## 4. Exact Matching Identity `e^{-2 X_off} lam_X (e^{-d} t) = e^{-2 x} U_az t` -/

/-- For any witness `(out_out, s_a, out_in_g, L_aJ_g, L_Jz_g, U_az)` of `global_motion_at_a_and_N`
and any `LambdaXAt` witness at the same index `n`, on `ball 0 rad_g` we have the EXACT algebraic
identity `(exp (-2 * X_off) : ℂ) * lam_X ((exp (-d) : ℂ) * t) = (exp (-2 * x) : ℂ) * U_az t`. -/
lemma lambda_X_matches_global_U_az {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (ω : T.Ω) (r c : ℕ) (isP : Bool)
    {R_X r_X C_tr_X C_adj_X M_X C_tr_in_X C_adj_in_X M_cut_in_X : ℝ}
    {C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g : ℝ}
    {K_fix n : ℕ} {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ}
    (hRX : 1 ≤ R_X) (hrX : 0 < r_X) (hrX1 : r_X ≤ 1 / 4) (hK_pos : 1 ≤ K_fix)
    {u_poly : ℂ → ℂ}
    (out_out : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
      (fun t => T.mainH n r c ω t + T.x_off n ω)
      (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then T.pOnLeft else !T.pOnLeft)
      ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
        (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)).natAbs
      ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
        (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)).natAbs
      (if isP then T.axisP n ω else T.axisQ n ω)
      (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
        (if isP then T.axisP n ω else T.axisQ n ω))
      ((2 - T.lam) / 1000) C_tr_out C_adj_out M_cut_out)
    (s_a : Fin (out_out.numBlocks + 1))
    (out_in_g : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
      (fun t => T.mainH n r c ω t + T.x_off n ω / 6)
      (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then !T.pOnLeft else T.pOnLeft)
      (if isP then T.dateP n r c ω else T.dateQ n r c ω).natAbs 0
      (if isP then T.axisP n ω else T.axisQ n ω)
      (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
        (if isP then T.axisP n ω else T.axisQ n ω))
      ((2 - T.lam) / 1000) C_tr_in_g C_adj_in_g M_cut_in_g)
    {L_aJ_g L_Jz_g : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {U_az : ℂ → ℂ}
    (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainH n r c ω) (T.mainVec n r c ω))
    (hord_out : if (if isP then T.pOnLeft else !T.pOnLeft) then
      (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) < (if isP then T.dateP n r c ω else T.dateQ n r c ω)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) < (if isP then T.extP_X n r c ω else T.extQ_X n r c ω))
    (hord_in : if (if isP then !T.pOnLeft else T.pOnLeft) then
      0 < (if isP then T.dateP n r c ω else T.dateQ n r c ω)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) < 0)
    (hsa_date : (if (if isP then T.pOnLeft else !T.pOnLeft) then
      (if isP then T.dateP n r c ω else T.dateQ n r c ω) - (out_out.idx s_a : ℤ)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) + (out_out.idx s_a : ℤ)) =
      (if isP then T.extP_X n r c ω else T.extQ_X n r c ω))
    (hin_g_last : out_in_g.idx (Fin.last out_in_g.numBlocks) = (if isP then T.dateP n r c ω else T.dateQ n r c ω).natAbs)
    (hgrad_out : Real.exp (2 * deg.c_disk * T.x_off n ω) ≤
      Real.exp (8 * deg.κ * (T.mainH n r c ω (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) + T.x_off n ω)))
    (hgrad_in : Real.exp (-(5 / 6 : ℝ) * T.x_off n ω) * Real.exp (2 * deg.c_disk * T.x_off n ω) ≤
      Real.exp (8 * deg.κ * (T.x_off n ω / 6)))
    (hgrad_box : Real.exp (-(T.x_off n ω / 100)) * Real.exp (2 * deg.c_disk * T.x_off n ω) < r_X)
    (hinj : ∀ i : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
      ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω i) ζ₁ =
        centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω i) ζ₂ → ζ₁ = ζ₂)
    (hg_id : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * T.x_off n ω)),
      let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
      let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
      let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
      let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
      let k := ks (T.sub n); let x := T.x_off n ω; let orb := T.mainOrb n r c ω; let e := T.mainVec n r c ω
      let Y := deriv (out_out.u_arm a); let D_0 := fun s => eucCompC (Y s)
      let D_1 := fun s => D_0 s + u_poly s • Y s
      let Z_in := fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)
      let B_z := fun s => (Real.exp x : ℂ) • deriv Z_in s
      let T_az := fun s => (L_Jz_g s).comp (L_aJ_g s)
      T_az t (Y t) = deriv Z_in t ∧
      (Real.exp (-x) : ℂ) • T_az t (D_1 t) =
        ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly t)) • B_z t) ∧
      (if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat = L_aJ_g t
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ_g t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in_g.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) J.toNat).comp (L_Jz_g t) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz_g t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in_g.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-J).toNat)) :
    let x := T.x_off n ω; let d := x / 100; let X_off := (99 / 100 : ℝ) * x
    ∀ (out_X : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
        (fun t => T.mainH n r c ω t + X_off)
        (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then T.pOnLeft else !T.pOnLeft)
        ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
          (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)).natAbs 0
        (if isP then T.axisP n ω else T.axisQ n ω)
        (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
          (if isP then T.axisP n ω else T.axisQ n ω))
        ((2 - T.lam) / 1000) C_tr_X C_adj_X M_X)
      (out_in_X : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
        (fun t => T.mainH n r c ω t + x / 6)
        (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then !T.pOnLeft else T.pOnLeft)
        (if isP then T.dateP n r c ω else T.dateQ n r c ω).natAbs 0
        (if isP then T.axisP n ω else T.axisQ n ω)
        (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
          (if isP then T.axisP n ω else T.axisQ n ω))
        ((2 - T.lam) / 1000) C_tr_in_X C_adj_in_X M_cut_in_X)
      (L_aJ_X L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (lam_X : ℂ → ℂ),
      (let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
       let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
       let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
       let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
       let k := ks (T.sub n); let s_X := Real.exp (x / 6 - X_off)
       let orb := T.mainOrb n r c ω; let e := T.mainVec n r c ω
       let u_last := inwardDate a goNeg_out K_fix
       let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
       let u_X_a := fun w => Ψ 0 (out_X.u_arm u_last w)
       let X_a_X := deriv u_X_a; let D_a_X := fun w => eucCompC (X_a_X w)
       let Z_in_X := fun w => out_in_X.u_arm 0 ((s_X : ℂ) * w)
       let B_z_X := fun w => (Real.exp X_off : ℂ) • deriv Z_in_X w
       let T_az_X := fun w => (L_Jz_X w).comp (L_aJ_X w)
       (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix ∧
       (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
         else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = u_last ∧
       out_in_X.idx (Fin.last out_in_X.numBlocks) = J.natAbs ∧
       (∀ i ∈ Set.Icc (min J a) (max J a), DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0)) ∧
       (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
         γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) ∧
       (∀ w ∈ openBox R_X r_X,
         Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 ∧
         (Real.exp (-X_off) : ℂ) • T_az_X w (D_a_X w) =
           ((Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0)) +
           (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • B_z_X w) ∧
         (if goNeg_out then
           blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
             (γ (a + (s : ℤ)) w)) (J - a).toNat = L_aJ_X w
         else
           (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
             (γ (J + (s : ℤ)) w)) (a - J).toNat).comp (L_aJ_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
         (if goNeg_in then
           (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
             (out_in_X.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat).comp (L_Jz_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
         else
           L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
             (out_in_X.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat))) →
      ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)),
        (Real.exp (-2 * X_off) : ℂ) * lam_X ((Real.exp (-d) : ℂ) * t) = (Real.exp (-2 * x) : ℂ) * U_az t := by
  intro x d X_off out_X out_in_X L_aJ_X L_Jz_X lam_X hX
  let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
  let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  let k := ks (T.sub n); let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let v := if isP then T.axisP n ω else T.axisQ n ω; let d_J := det2 (e J) v
  let s_X := Real.exp (x / 6 - X_off); let rad_g := Real.exp (2 * deg.c_disk * x)
  let u_last := inwardDate a goNeg_out K_fix
  let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
  have hκ_eq : deg.κ = (2 - T.lam) / 1000 := deg.hκ_eq
  have hrad_pos : 0 < rad_g := Real.exp_pos _
  have hmap_box : ∀ t ∈ ball (0 : ℂ) rad_g, (Real.exp (-d) : ℂ) * t ∈ openBox R_X r_X := fun t ht => by
    have ht_lt : ‖t‖ < rad_g := by simpa [mem_ball, dist_zero_right] using ht
    have hnorm : ‖(Real.exp (-d) : ℂ) * t‖ < r_X := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_lt_mul_of_pos_left ht_lt (Real.exp_pos _)).trans hgrad_box
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (by linarith), (Complex.abs_im_le_norm _).trans_lt hnorm⟩
  have hmap_ball1 : ∀ t ∈ ball (0 : ℂ) rad_g, (Real.exp (-d) : ℂ) * t ∈ ball (0 : ℂ) (R_X + 1) := fun t ht => by
    have hb := hmap_box t ht
    rw [mem_ball, dist_zero_right]; exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith [hb.1, hb.2, hrX1])
  -- 1. Match outer arm `γ i (e^{-d} t) = out_out.u_arm i t` on `Icc (min J a) (max J a)`
  have hout_sub := deepArm_u_arm_holo_and_step_on_subrange (R := rad_g) out_out 0 s_a (Nat.zero_le _)
    (by rw [← hκ_eq]; exact deg.hκ_pos) (by rw [hsa_date, ← hκ_eq]; exact hgrad_out)
  simp only [out_out.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self, hsa_date] at hout_sub
  have hγ_J_eq : ∀ w, γ J w = out_X.u_arm J w := fun w => by
    unfold γ xArmCurve
    have hle_last := out_X.idx_le (Fin.last out_X.numBlocks)
    have hK_eq := hX.1; have hu_eq := hX.2.1
    rw [ite_eq_right_iff]; intro hnot; exfalso
    by_cases hgn : (if isP then T.pOnLeft else !T.pOnLeft) = true
    · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_eq hnot; omega
    · have hgf : (if isP then T.pOnLeft else !T.pOnLeft) = false := Bool.eq_false_iff.mpr hgn
      simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_eq hnot; omega
  have hmatch_out : ∀ i ∈ Set.Icc (min J a) (max J a), ∀ t ∈ ball (0 : ℂ) rad_g,
      γ i ((Real.exp (-d) : ℂ) * t) = out_out.u_arm i t :=
    holo_arm_eq_on_ball (F := F) (k := k) (orb := orb) (J_start := J) (J_end := a) hrad_pos
      (fun i hi => (hX.2.2.2.1 i hi).1.comp ((differentiableOn_const _).mul differentiableOn_id) hmap_ball1)
      (fun i hi => (hout_sub.1 i hi).1)
      (fun i hi => by rw [mul_zero]; exact (hX.2.2.2.1 i hi).2)
      (fun i hi => (hout_sub.1 i hi).2.1)
      (fun t _ => by
        rw [hγ_J_eq, out_X.u_arm_peak, out_out.u_arm_peak]
        unfold centralVel ofReal2
        have hexp : Real.exp (-d) * Real.exp (-(h J + X_off)) = Real.exp (-(h J + x)) := by
          rw [← Real.exp_add]; congr 1; dsimp [d, X_off]; ring
        have h1 : (Real.exp (-d) : ℂ) * (Real.exp (-(h J + X_off)) : ℂ) = (Real.exp (-(h J + x)) : ℂ) := by
          rw [← Complex.ofReal_mul, hexp]
        refine Prod.ext ?_ ?_ <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, matApp,
          transferMat_self, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, zero_add,
          Complex.ofReal_mul, Complex.ofReal_div])
        · linear_combination (t * (v.1 : ℂ) / (d_J : ℂ)) * h1
        · linear_combination (t * (v.2 : ℂ) / (d_J : ℂ)) * h1)
      (fun i hi1 hi2 t ht => hX.2.2.2.2.1 i hi1 hi2 _ (hmap_ball1 t ht))
      (fun i hi1 hi2 t ht => (hout_sub.2 i hi1 hi2 t ht).2)
      (fun i _ _ => hinj i)
  -- 2. Match inner arm `out_in_X.u_arm i (e^{-5x/6} * t) = out_in_g.u_arm i (e^{-5x/6} * t)` on `Icc (min J 0) (max J 0)`
  have hlast_inX_0 : (if goNeg_in then J - (out_in_X.idx (Fin.last out_in_X.numBlocks) : ℤ)
      else J + (out_in_X.idx (Fin.last out_in_X.numBlocks) : ℤ)) = 0 := by
    have hl := hX.2.2.1
    by_cases hgn : (if isP then !T.pOnLeft else T.pOnLeft) = true
    · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in ⊢; omega
    · have hgf : (if isP then !T.pOnLeft else T.pOnLeft) = false := Bool.eq_false_iff.mpr hgn
      simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega
  have hlast_ing_0 : (if goNeg_in then J - (out_in_g.idx (Fin.last out_in_g.numBlocks) : ℤ)
      else J + (out_in_g.idx (Fin.last out_in_g.numBlocks) : ℤ)) = 0 := by
    by_cases hgn : (if isP then !T.pOnLeft else T.pOnLeft) = true
    · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in ⊢; omega
    · have hgf : (if isP then !T.pOnLeft else T.pOnLeft) = false := Bool.eq_false_iff.mpr hgn
      simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega
  have hinX_sub := deepArm_u_arm_holo_and_step_on_subrange (R := Real.exp (-(5 / 6 : ℝ) * x) * rad_g) out_in_X 0 (Fin.last out_in_X.numBlocks) (Nat.zero_le _)
    (by rw [← hκ_eq]; exact deg.hκ_pos) (by rw [hlast_inX_0, hcons.1, zero_add, ← hκ_eq]; exact hgrad_in)
  simp only [out_in_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self] at hinX_sub
  rw [hlast_inX_0] at hinX_sub
  have hing_sub := deepArm_u_arm_holo_and_step_on_subrange (R := Real.exp (-(5 / 6 : ℝ) * x) * rad_g) out_in_g 0 (Fin.last out_in_g.numBlocks) (Nat.zero_le _)
    (by rw [← hκ_eq]; exact deg.hκ_pos) (by rw [hlast_ing_0, hcons.1, zero_add, ← hκ_eq]; exact hgrad_in)
  simp only [out_in_g.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self] at hing_sub
  rw [hlast_ing_0] at hing_sub
  have hsc_in_eq : ∀ t : ℂ, (s_X : ℂ) * ((Real.exp (-d) : ℂ) * t) = (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t := fun t => by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp [s_X, d, X_off]; congr 1; ring
  have hmap_in : ∀ t ∈ ball (0 : ℂ) rad_g, (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t ∈
      ball (0 : ℂ) (Real.exp (-(5 / 6 : ℝ) * x) * rad_g) := fun t ht => by
    rw [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_lt_mul_of_pos_left ht (Real.exp_pos _)
  have hmatch_in : ∀ i ∈ Set.Icc (min J 0) (max J 0), ∀ t ∈ ball (0 : ℂ) rad_g,
      out_in_X.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) =
        out_in_g.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) :=
    holo_arm_eq_on_ball (F := F) (k := k) (orb := orb) (J_start := J) (J_end := 0) hrad_pos
      (fun i hi => (hinX_sub.1 i hi).1.comp ((differentiableOn_const _).mul differentiableOn_id) hmap_in)
      (fun i hi => (hing_sub.1 i hi).1.comp ((differentiableOn_const _).mul differentiableOn_id) hmap_in)
      (fun i hi => by rw [mul_zero]; exact (hinX_sub.1 i hi).2.1)
      (fun i hi => by rw [mul_zero]; exact (hing_sub.1 i hi).2.1)
      (fun t _ => by rw [out_in_X.u_arm_peak, out_in_g.u_arm_peak])
      (fun i hi1 hi2 t ht => (hinX_sub.2 i hi1 hi2 _ (hmap_in t ht)).2)
      (fun i hi1 hi2 t ht => (hing_sub.2 i hi1 hi2 _ (hmap_in t ht)).2)
      (fun i _ _ => hinj i)
  -- 3. Deduce `L_aJ_X (e^{-d} t) = L_aJ_g t`, `L_Jz_X (e^{-d} t) = L_Jz_g t`, `B_z_X = B_z_g`, and the exact identity
  intro t ht
  set w := (Real.exp (-d) : ℂ) * t
  have hw_box : w ∈ openBox R_X r_X := hmap_box t ht
  obtain ⟨hdet_ne, htr_X, hch_aJ_X, hch_Jz_X⟩ := hX.2.2.2.2.2 w hw_box
  obtain ⟨hT_Y_g, htr_g, hch_aJ_g, hch_Jz_g⟩ := hg_id t ht
  dsimp only at hdet_ne htr_X hch_aJ_X hch_Jz_X hT_Y_g htr_g hch_aJ_g hch_Jz_g
  have hLaJ_eq : L_aJ_X w = L_aJ_g t := by
    by_cases hgn : (if isP then T.pOnLeft else !T.pOnLeft) = true
    · simp only [hgn, ↓reduceIte] at hord_out hch_aJ_X hch_aJ_g
      rw [← hch_aJ_X, ← hch_aJ_g]
      refine blockCompCLM_congr_local fun s hs => ?_
      have hm := hmatch_out (a + (s : ℤ)) (by simp only [Set.mem_Icc]; omega) t ht
      simp only [γ, u_last, goNeg_out, hgn] at hm; rw [hm]
    · have hgf : (if isP then T.pOnLeft else !T.pOnLeft) = false := Bool.eq_false_iff.mpr hgn
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hch_aJ_X hch_aJ_g
      have hcongr : blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (γ (J + (s : ℤ)) w)) (a - J).toNat =
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat :=
        blockCompCLM_congr_local fun s hs => by
          rw [hmatch_out (J + (s : ℤ)) (by simp only [Set.mem_Icc]; omega) t ht]
      simp only [γ, u_last, goNeg_out, hgf] at hcongr
      rw [hcongr] at hch_aJ_X; exact clm2C_eq_of_left_inv hch_aJ_X hch_aJ_g
  have hLJz_eq : L_Jz_X w = L_Jz_g t := by
    by_cases hgn : (if isP then !T.pOnLeft else T.pOnLeft) = true
    · simp only [hgn, ↓reduceIte] at hord_in hch_Jz_X hch_Jz_g
      have hcongr : blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in_X.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat =
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in_g.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) J.toNat :=
        blockCompCLM_congr_local fun s hs => by
          rw [hsc_in_eq, hmatch_in (s : ℤ) (by simp only [Set.mem_Icc]; omega) t ht]
      rw [hcongr] at hch_Jz_X; exact clm2C_eq_of_left_inv hch_Jz_X hch_Jz_g
    · have hgf : (if isP then !T.pOnLeft else T.pOnLeft) = false := Bool.eq_false_iff.mpr hgn
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hord_in hch_Jz_X hch_Jz_g
      rw [hch_Jz_X, hch_Jz_g]
      exact blockCompCLM_congr_local fun s hs => by
        rw [hsc_in_eq, hmatch_in (J + (s : ℤ)) (by simp only [Set.mem_Icc]; omega) t ht]
  have hγa_eq : γ a = fun z => Ψ 0 (out_X.u_arm u_last z) := funext fun z => by
    unfold γ xArmCurve
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨min_le_right _ _, le_max_right _ _, by simp; omega⟩ h]
    simp
  have hY_eq : deriv (out_out.u_arm a) t = (Real.exp (-d) : ℂ) • deriv (fun z => Ψ 0 (out_X.u_arm u_last z)) w := by
    have hev : out_out.u_arm a =ᶠ[𝓝 t] fun s => (fun z => Ψ 0 (out_X.u_arm u_last z)) ((Real.exp (-d) : ℂ) * s) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => by
        dsimp only; rw [← hmatch_out a ⟨min_le_right _ _, le_max_right _ _⟩ s hs, hγa_eq]
    rw [hev.deriv_eq]
    have hda : DifferentiableAt ℂ (fun z => Ψ 0 (out_X.u_arm u_last z)) w := by
      rw [← hγa_eq]; exact (hX.2.2.2.1 a ⟨min_le_right _ _, le_max_right _ _⟩).1.differentiableAt (isOpen_ball.mem_nhds (hmap_ball1 t ht))
    have hlin : HasDerivAt (fun s : ℂ => (Real.exp (-d) : ℂ) * s) (Real.exp (-d) : ℂ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp (-d) : ℂ)
    exact (hda.hasDerivAt.scomp t hlin).deriv
  have hD0_eq : eucCompC (deriv (out_out.u_arm a) t) = (Real.exp d : ℂ) • eucCompC (deriv (fun z => Ψ 0 (out_X.u_arm u_last z)) w) := by
    have hne : (Real.exp (-d) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [hY_eq, eucCompC_smul_ne_zero hne, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  have hZin_der_eq : deriv (fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)) t =
      (Real.exp (-d) : ℂ) • deriv (fun z => out_in_X.u_arm 0 ((s_X : ℂ) * z)) w := by
    have hev : (fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)) =ᶠ[𝓝 t]
        fun s => (fun z => out_in_X.u_arm 0 ((s_X : ℂ) * z)) ((Real.exp (-d) : ℂ) * s) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => by
        dsimp only; rw [hsc_in_eq, hmatch_in 0 ⟨min_le_right _ _, le_max_right _ _⟩ s hs]
    rw [hev.deriv_eq]
    have hda_inX : DifferentiableAt ℂ (fun z => out_in_X.u_arm 0 ((s_X : ℂ) * z)) w := by
      have h1 : DifferentiableAt ℂ (out_in_X.u_arm 0) ((s_X : ℂ) * w) :=
        (hinX_sub.1 0 ⟨min_le_right _ _, le_max_right _ _⟩).1.differentiableAt
          (isOpen_ball.mem_nhds (by rw [hsc_in_eq]; exact hmap_in t ht))
      exact h1.comp w ((differentiableAt_const _).mul differentiableAt_id)
    have hlin : HasDerivAt (fun s : ℂ => (Real.exp (-d) : ℂ) * s) (Real.exp (-d) : ℂ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp (-d) : ℂ)
    exact (hda_inX.hasDerivAt.scomp t hlin).deriv
  have hBz_eq : (Real.exp x : ℂ) • deriv (fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)) t =
      (Real.exp X_off : ℂ) • deriv (fun z => out_in_X.u_arm 0 ((s_X : ℂ) * z)) w := by
    rw [hZin_der_eq, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp [d, X_off]; ring
  set Bz := (Real.exp X_off : ℂ) • deriv (fun z => out_in_X.u_arm 0 ((s_X : ℂ) * z)) w
  have hlhs_eq : (Real.exp (-x) : ℂ) • ((L_Jz_g t).comp (L_aJ_g t)) (eucCompC (deriv (out_out.u_arm a) t)) =
      (Real.exp (-X_off) : ℂ) • ((L_Jz_X w).comp (L_aJ_X w)) (eucCompC (deriv (fun z => Ψ 0 (out_X.u_arm u_last z)) w)) := by
    rw [← hLaJ_eq, ← hLJz_eq, hD0_eq, map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; dsimp [d, X_off]; ring
  have htr_g0 : (Real.exp (-x) : ℂ) • ((L_Jz_g t).comp (L_aJ_g t)) (eucCompC (deriv (out_out.u_arm a) t)) =
      ((Step3.det2C (ofReal2 (e 0)) Bz)⁻¹ • ofReal2 (e 0)) + (((Real.exp (-2 * x) : ℂ) * U_az t) • Bz) := by
    rw [map_add, map_smul, hT_Y_g, smul_add, smul_smul, hBz_eq] at htr_g
    have hu_term : ((Real.exp (-x) : ℂ) * u_poly t) • deriv (fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)) t =
        ((Real.exp (-2 * x) : ℂ) * u_poly t) • Bz := by
      have hV : deriv (fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)) t = (Real.exp (-x) : ℂ) • Bz := by
        rw [← hBz_eq, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
      rw [hV, smul_smul]; congr 1
      calc (Real.exp (-x) : ℂ) * u_poly t * (Real.exp (-x) : ℂ)
          = ((Real.exp (-x) * Real.exp (-x) : ℝ) : ℂ) * u_poly t := by push_cast; ring
        _ = (Real.exp (-2 * x) : ℂ) * u_poly t := by rw [← Real.exp_add]; congr 2; ring
    rw [hu_term, mul_add, add_smul, ← add_assoc] at htr_g
    exact add_right_cancel htr_g
  have hcomb : (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • Bz) = (((Real.exp (-2 * x) : ℂ) * U_az t) • Bz) := by
    have h1 := (htr_X.symm.trans hlhs_eq.symm).trans htr_g0
    exact add_left_cancel h1
  have hdet_eq := congrArg (fun u => Step3.det2C (ofReal2 (e 0)) u) hcomb
  have hdet_smul : ∀ c : ℂ, Step3.det2C (ofReal2 (e 0)) (c • Bz) = c * Step3.det2C (ofReal2 (e 0)) Bz := fun c => by
    unfold Step3.det2C; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hdet_smul, hdet_smul] at hdet_eq
  exact mul_right_cancel₀ hdet_ne hdet_eq

end

end SmallParameterStandardMap.R22.Step6
