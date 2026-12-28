module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a2b3_FlightMapStripAndRev

@[expose] public section

/-!
# `R02` Stage 3b1a: Unique Symmetric Crossing and Midpoint Symmetry

Builds on `FlightMapLocalData` (`Step3a2b2`) and `Step3a2b3_FlightMapStripAndRev` to prove:
1. `hasDerivAt_re_and_im_zero_of_real`: real-slice derivative helper for holomorphic functions
   taking real values on a real interval.
2. `exists_unique_symCrossing`: for small `K > 0` and `sgn ∈ {±1}`, there is a unique real
   `t₀ = symCrossingTime pack ρ₂_s loc K sgn ∈ (-1/2, 1/2)` with `(S (t₀, 0)).1 = -t₀`;
   reversibility `(6)` and `D_E > 0` force `S (t₀, 0) = (-t₀, 0)`, and the half-flight midpoint
   `z_mid = (slowStep3 K)^[M] z₀` is fixed by `slowRevPi`, giving `z_mid.1 = π` and
   `(slowToRad K z_mid).1 = π`.
3. `symCrossingTime_tendsto_zero`: `t₀(K, sgn) → 0` uniformly as `K ↓ 0`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

lemma hasDerivAt_re_and_im_zero_of_real {g : ℂ → ℂ} {g' : ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hg : HasDerivAt g g' (x₀ : ℂ))
    (hreal : ∀ x : ℝ, |x - x₀| < δ → (g (x : ℂ)).im = 0) :
    HasDerivAt (fun x : ℝ => (g (x : ℂ)).re) g'.re x₀ ∧ g'.im = 0 := by
  have hcomp : HasDerivAt (fun x : ℝ => g (x : ℂ)) g' x₀ := hg.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ => (g (x : ℂ)).re) g'.re x₀ := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hcomp
  have him : HasDerivAt (fun x : ℝ => (g (x : ℂ)).im) g'.im x₀ := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₀ hcomp
  have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x₀] (fun x : ℝ => (g (x : ℂ)).im) := by
    filter_upwards [ball_mem_nhds x₀ hδ] with x hx
    rw [mem_ball, Real.dist_eq] at hx; exact (hreal x hx).symm
  have him0 : g'.im = 0 := by
    have := (him.congr_of_eventuallyEq hev).deriv
    rw [deriv_const] at this; exact this.symm
  exact ⟨hre, him0⟩

/-- Chosen unique small real symmetric crossing time `t₀(K, sgn) ∈ (-1/2, 1/2)` with
`(S (t₀, 0)).1 = -t₀` when it exists (and `0` otherwise). -/
noncomputable def symCrossingTime (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K sgn : ℝ) : ℝ :=
  by classical exact
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    if h : ∃ t : ℝ, |t| < 1 / 2 ∧ (S ((t : ℂ), 0)).1 = -(t : ℂ)
    then Classical.choose h
    else 0

private lemma exists_K_exp_div_le {ρ₂_s C_d : ℝ} (hρ_pos : 0 < ρ₂_s) (hCd_pos : 0 < C_d) :
    ∃ K_e > 0, ∀ {K : ℝ}, 0 < K → K ≤ K_e →
      Splitting.R01.hSaddle K ≤ 1 / 4 ∧
      C_d * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ≤ 1 / 4 := by
  have htend : Tendsto (fun h : ℝ => C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun h : ℝ => (2 * Real.pi * ρ₂_s) / h) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun x => by simp
    have hcomp := (hexp.comp hinv).const_mul (C_d / (2 * Real.pi * ρ₂_s))
    rw [mul_zero] at hcomp
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
    have hh0 : 0 < h := Set.mem_Ioi.mp hh
    simp only [Function.comp_apply]
    rw [show -(2 * Real.pi * ρ₂_s / h) = -2 * Real.pi * ρ₂_s / h by ring]
    field_simp [hh0.ne', (show 2 * Real.pi * ρ₂_s ≠ 0 by positivity)]
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨K_h, hKh, hh_ev⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by positivity : 0 < min (1 / 4) δ₁)))
  obtain ⟨K_hp, hKhp, hhp⟩ := Metric.mem_nhdsWithin_iff.mp Splitting.R01.hSaddle_pos_and_exp_eq_trace
  refine ⟨min (K_h / 2) (K_hp / 2), by positivity, fun {K} hK0 hKK => ?_⟩
  have hK_lt1 : K < K_h := by have := hKK.trans (min_le_left _ _); linarith
  have hK_lt2 : K < K_hp := by have := hKK.trans (min_le_right _ _); linarith
  have hh0 : 0 < Splitting.R01.hSaddle K :=
    (hhp ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt2, hK0⟩).1
  have hh_lt : Splitting.R01.hSaddle K < min (1 / 4) δ₁ :=
    hh_ev ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt1, hK0⟩
  refine ⟨hh_lt.le.trans (min_le_left _ _), ?_⟩
  exact (h1 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hh0]; exact hh_lt.trans_le (min_le_right _ _), hh0⟩).le

private lemma symCrossing_at_K {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (hlim : ∀ t : ℂ, |t.re| ≤ 2 → |t.im| ≤ ρ₂_s →
      let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      ‖(S (t, 0)).1 - t‖ ≤ min (1 / 4) (loc.r_E / 4) ∧ ‖(S (t, 0)).2‖ ≤ min (1 / 4) (loc.r_E / 4))
    (hder : ∀ p : ℂ × ℂ, |p.1.re| < 1 → |p.1.im| ≤ 0 → ‖p.2‖ ≤ loc.r_E / 2 →
      let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      ‖jacMat S p 0 0 - 1‖ ≤ 1 / 4 ∧ ‖jacMat S p 1 1 - 1‖ ≤ 1 / 4) :
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let M := flightHalfSteps loc.H K
    let u₀ := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0)
    let z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₀
    let z_mid := (slowStep3 K)^[M] z₀
    |t₀| < 1 / 2 ∧
    S ((t₀ : ℂ), 0) = (-(t₀ : ℂ), 0) ∧
    (∀ t : ℝ, |t| < 1 / 2 → (S ((t : ℂ), 0)).1 = -(t : ℂ) → t = t₀) ∧
    slowRevPi z_mid = z_mid ∧
    z_mid.1 = (Real.pi : ℂ) ∧ z_mid.2.im = 0 ∧
    (slowToRad K z_mid).1 = (Real.pi : ℂ) ∧ (slowToRad K z_mid).2.im = 0 := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  set φ : ℝ → ℝ := fun t => (S ((t : ℂ), 0)).1.re + t
  have hφ_deriv : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt φ ((jacMat S ((t : ℂ), 0) 0 0).re + 1) t ∧
      0 < (jacMat S ((t : ℂ), 0) 0 0).re + 1 := fun t ht => by
    have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hS_at := (loc.hloc hK0 hKK' sgn hsgn ((t : ℂ), 0)
      (by simp; linarith) (by simp [hρ_pos]) (by simp [loc.hrE_pos])).2.2.2.2.2.2.2.1
    have hd_c : HasDerivAt (fun z : ℂ => (S (z, 0)).1) (jacMat S ((t : ℂ), 0) 0 0) (t : ℂ) := by
      have h1 := ((hS_at.hasFDerivAt.comp (t : ℂ)
        ((hasDerivAt_id' (t : ℂ)).prodMk (hasDerivAt_const (t : ℂ) (0 : ℂ))).hasFDerivAt).fst).hasDerivAt
      simpa [jacMat, ContinuousLinearMap.comp_apply] using h1
    have hre := (hasDerivAt_re_and_im_zero_of_real (δ := 1 / 2) (by norm_num) hd_c (fun x hx => by
      have hx3 : |x| < 3 := by
        have htri := abs_sub_le x t 0; rw [sub_zero, sub_zero] at htri; linarith
      exact (loc.hreal hK0 hKK' sgn hsgn x 0 hx3 (by simp [loc.hrE_pos])).1)).1
    have hJ := (hder ((t : ℂ), 0) (by simpa using ht1) (by simp)
      (by simp; exact div_nonneg loc.hrE_pos.le (by norm_num))).1
    have hJ_re : |(jacMat S ((t : ℂ), 0) 0 0).re - 1| ≤ 1 / 4 := by
      simpa using (Complex.abs_re_le_norm (jacMat S ((t : ℂ), 0) 0 0 - 1)).trans hJ
    exact ⟨hre.add (hasDerivAt_id t), by linarith [(abs_le.mp hJ_re).1]⟩
  have hφ_mono : StrictMonoOn φ (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hφ_deriv t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hφ_deriv t ht').1.deriv]; exact (hφ_deriv t ht').2)
  have hφ_neg : φ (-(1 / 2)) < 0 := by
    have h1 := (hlim ((-(1 / 2) : ℝ) : ℂ) (by norm_num) (by simp [hρ_pos.le])).1.trans (min_le_left _ _)
    have h2 : |((S (((-(1 / 2) : ℝ) : ℂ), 0)).1 - ((-(1 / 2) : ℝ) : ℂ)).re| ≤ 1 / 4 :=
      (Complex.abs_re_le_norm _).trans h1
    have hre_eq : ((S (((-(1 / 2) : ℝ) : ℂ), 0)).1 - ((-(1 / 2) : ℝ) : ℂ)).re =
        (S (((-(1 / 2) : ℝ) : ℂ), 0)).1.re - (-(1 / 2) : ℝ) := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [hre_eq] at h2
    dsimp only [φ]; linarith [(abs_le.mp h2).2]
  have hφ_pos : 0 < φ (1 / 2) := by
    have h1 := (hlim (((1 / 2 : ℝ) : ℂ)) (by norm_num) (by simp [hρ_pos.le])).1.trans (min_le_left _ _)
    have h2 : |((S (((1 / 2 : ℝ) : ℂ), 0)).1 - ((1 / 2 : ℝ) : ℂ)).re| ≤ 1 / 4 :=
      (Complex.abs_re_le_norm _).trans h1
    have hre_eq : ((S (((1 / 2 : ℝ) : ℂ), 0)).1 - ((1 / 2 : ℝ) : ℂ)).re =
        (S (((1 / 2 : ℝ) : ℂ), 0)).1.re - (1 / 2 : ℝ) := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [hre_eq] at h2
    dsimp only [φ]; linarith [(abs_le.mp h2).1]
  have hex : ∃ t : ℝ, |t| < 1 / 2 ∧ (S ((t : ℂ), 0)).1 = -(t : ℂ) := by
    have hcont : ContinuousOn φ (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      fun t ht => (hφ_deriv t ht).1.continuousAt.continuousWithinAt
    obtain ⟨t, ht_in, hφt⟩ := intermediate_value_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) hcont
      ⟨hφ_neg.le, hφ_pos.le⟩
    have ht_lt : |t| < 1 / 2 := by
      rw [abs_lt]; constructor
      · by_contra hle; push Not at hle
        have : t = -(1 / 2) := le_antisymm hle ht_in.1
        subst this; linarith
      · by_contra hle; push Not at hle
        have : t = 1 / 2 := le_antisymm ht_in.2 hle
        subst this; linarith
    refine ⟨t, ht_lt, Complex.ext ?_ ?_⟩
    · simp only [Complex.neg_re, Complex.ofReal_re]; dsimp only [φ] at hφt; linarith
    · simp only [Complex.neg_im, Complex.ofReal_im, neg_zero]
      exact (loc.hreal hK0 hKK' sgn hsgn t 0 (by linarith) (by simp [loc.hrE_pos])).1
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  have ht₀_spec : |t₀| < 1 / 2 ∧ (S ((t₀ : ℂ), 0)).1 = -(t₀ : ℂ) := by
    classical simpa only [t₀, symCrossingTime, S, dite_eq_left hex] using Classical.choose_spec hex
  have ht₀_uniq : ∀ t : ℝ, |t| < 1 / 2 → (S ((t : ℂ), 0)).1 = -(t : ℂ) → t = t₀ := by
    intro t ht heq
    have hφ1 : φ t = 0 := by
      dsimp only [φ]; have hre := congrArg Complex.re heq
      simp only [Complex.neg_re, Complex.ofReal_re] at hre; linarith
    have hφ2 : φ t₀ = 0 := by
      dsimp only [φ]; have hre := congrArg Complex.re ht₀_spec.2
      simp only [Complex.neg_re, Complex.ofReal_re] at hre; linarith
    exact hφ_mono.injOn ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.le⟩
      ⟨(abs_lt.mp ht₀_spec.1).1.le, (abs_lt.mp ht₀_spec.1).2.le⟩ (hφ1.trans hφ2.symm)
  -- Show `D₀ = (S (t₀, 0)).2.re = 0` via `flightMap_rev` and strict monotonicity in `E`
  set D₀ : ℝ := (S ((t₀ : ℂ), 0)).2.re
  have hD₀_im : (S ((t₀ : ℂ), 0)).2.im = 0 :=
    (loc.hreal hK0 hKK' sgn hsgn t₀ 0 (by linarith [ht₀_spec.1]) (by simp [loc.hrE_pos])).2
  have hD₀_eq : (S ((t₀ : ℂ), 0)).2 = (D₀ : ℂ) := Complex.ext rfl (by simpa using hD₀_im)
  have hD₀_le : |D₀| ≤ loc.r_E / 4 := by
    have h1 := (hlim (t₀ : ℂ) (by simp; linarith [ht₀_spec.1]) (by simp [hρ_pos.le])).2.trans (min_le_right _ _)
    exact (Complex.abs_re_le_norm _).trans h1
  set ψ : ℝ → ℝ := fun E => (S ((t₀ : ℂ), (E : ℂ))).2.re
  have hψ_deriv : ∀ E ∈ Icc (-(loc.r_E / 2)) (loc.r_E / 2),
      HasDerivAt ψ (jacMat S ((t₀ : ℂ), (E : ℂ)) 1 1).re E ∧
      0 < (jacMat S ((t₀ : ℂ), (E : ℂ)) 1 1).re := fun E hE => by
    have hE_abs : |E| ≤ loc.r_E / 2 := abs_le.mpr hE
    have hE_lt : ‖(E : ℂ)‖ < loc.r_E := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith [loc.hrE_pos]
    have hS_at := (loc.hloc hK0 hKK' sgn hsgn ((t₀ : ℂ), (E : ℂ))
      (by simp; linarith [ht₀_spec.1]) (by simp [hρ_pos]) hE_lt).2.2.2.2.2.2.2.1
    have hd_c : HasDerivAt (fun e : ℂ => (S ((t₀ : ℂ), e)).2) (jacMat S ((t₀ : ℂ), (E : ℂ)) 1 1) (E : ℂ) := by
      have h1 := ((hS_at.hasFDerivAt.comp (E : ℂ)
        ((hasDerivAt_const (E : ℂ) (t₀ : ℂ)).prodMk (hasDerivAt_id' (E : ℂ))).hasFDerivAt).snd).hasDerivAt
      simpa [jacMat, ContinuousLinearMap.comp_apply] using h1
    have hre := (hasDerivAt_re_and_im_zero_of_real (δ := loc.r_E / 4) (by linarith [loc.hrE_pos]) hd_c
      (fun x hx => by
        have hx_lt : |x| < loc.r_E := by
          have htri := abs_sub_le x E 0; rw [sub_zero, sub_zero] at htri; linarith [loc.hrE_pos]
        exact (loc.hreal hK0 hKK' sgn hsgn t₀ x (by linarith [ht₀_spec.1]) hx_lt).2)).1
    have hJ := (hder ((t₀ : ℂ), (E : ℂ)) (by simp; linarith [ht₀_spec.1]) (by simp)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hE_abs)).2
    have hJ_re : |(jacMat S ((t₀ : ℂ), (E : ℂ)) 1 1).re - 1| ≤ 1 / 4 := by
      simpa using (Complex.abs_re_le_norm (jacMat S ((t₀ : ℂ), (E : ℂ)) 1 1 - 1)).trans hJ
    exact ⟨hre, by linarith [(abs_le.mp hJ_re).1]⟩
  have hψ_mono : StrictMonoOn ψ (Icc (-(loc.r_E / 2)) (loc.r_E / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun E hE => (hψ_deriv E hE).1.continuousAt.continuousWithinAt)
      (fun E hE => by
        have hE' := interior_subset hE
        rw [(hψ_deriv E hE').1.deriv]; exact (hψ_deriv E hE').2)
  have hrev := flightMap_rev hρ_lt loc hK0 hKK' hsgn (p := ((t₀ : ℂ), 0))
    (by simp; linarith [ht₀_spec.1]) (by simp [hρ_pos]) (by simp [loc.hrE_pos])
  change S (-(S ((t₀ : ℂ), 0)).1, (S ((t₀ : ℂ), 0)).2) = (-(t₀ : ℂ), 0) at hrev
  rw [ht₀_spec.2, neg_neg, hD₀_eq] at hrev
  have hψ_D0 : ψ D₀ = 0 := by simpa [ψ] using congrArg (fun p : ℂ × ℂ => p.2.re) hrev
  have hψ_0 : ψ 0 = D₀ := by simp [ψ, D₀]
  have hD₀_zero : D₀ = 0 := by
    rcases lt_trichotomy D₀ 0 with hlt | heq | hgt
    · have h1 := hψ_mono ⟨by linarith [(abs_le.mp hD₀_le).1, loc.hrE_pos], by linarith [(abs_le.mp hD₀_le).2, loc.hrE_pos]⟩
        ⟨by linarith [loc.hrE_pos], by linarith [loc.hrE_pos]⟩ hlt
      linarith
    · exact heq
    · have h1 := hψ_mono ⟨by linarith [loc.hrE_pos], by linarith [loc.hrE_pos]⟩
        ⟨by linarith [(abs_le.mp hD₀_le).1, loc.hrE_pos], by linarith [(abs_le.mp hD₀_le).2, loc.hrE_pos]⟩ hgt
      linarith
  have hS_t₀ : S ((t₀ : ℂ), 0) = (-(t₀ : ℂ), 0) :=
    Prod.ext ht₀_spec.2 (by rw [hD₀_eq, hD₀_zero, Complex.ofReal_zero])
  -- Midpoint `z_mid` is fixed by `slowRevPi`, hence `z_mid.1 = π` and `(slowToRad K z_mid).1 = π`
  set M := flightHalfSteps loc.H K
  set u₀ := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0)
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₀
  set z_mid := (slowStep3 K)^[M] z₀
  set z_N := (slowStep3 K)^[flightSteps loc.H K] z₀
  obtain ⟨hdep_in, horb_box, hzN_ball, _, _, _, harr_inv, _, _, _, _⟩ :=
    loc.hloc hK0 hKK' sgn hsgn ((t₀ : ℂ), 0) (by simp; linarith [ht₀_spec.1]) (by simp [hρ_pos]) (by simp [loc.hrE_pos])
  have hΨ_warr : psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
      (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N) = z_N := by
    rcases hsgn with rfl | rfl
    · simpa [arrIdx] using (pack.Ψinv2_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
          (by simpa [arrCenter] using hzN_ball))).2.2.2
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [arrIdx, hne] using (pack.Ψinv1_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
          (by simpa [arrCenter, hne] using hzN_ball))).2.2.2
  have hzN_eq_rev : z_N = slowRevPi z₀ := by
    have h1 : z_N = psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
        (arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(t₀ : ℂ), 0)) := by
      rw [← hS_t₀, harr_inv, hΨ_warr]
    rw [h1, ← swap_depUV]
    have hmem : u₀ ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
      ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hdep_in
    rcases hsgn with rfl | rfl
    · simpa [z₀, u₀, depIdx, arrIdx] using ((pack.Ψ_rev hK0 hKK₀ u₀ hmem).2.1).symm
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [z₀, u₀, depIdx, arrIdx, hne] using ((pack.Ψ_rev hK0 hKK₀ u₀ hmem).2.2).symm
  have hzM_to_N : (slowStep3 K)^[M] z_mid = z_N := by
    dsimp only [z_mid, z_N]; rw [← Function.iterate_add_apply, show M + M = flightSteps loc.H K by
      unfold flightSteps; omega]
  have hzmid_rev : slowRevPi z_mid = z_mid := by
    have hrevM := slowStep3_iter_revPi (fun z hq hY => (loc.hK_box hK0 hKK' z hq hY).2.2) M z_mid
      (fun m hm => by
        have heq : (slowStep3 K)^[m] z_mid = (slowStep3 K)^[m + M] z₀ := by
          dsimp only [z_mid]; rw [← Function.iterate_add_apply]
        rw [heq]; exact horb_box (m + M) (by unfold flightSteps; omega))
    rw [hzM_to_N, hzN_eq_rev, slowRevPi_invol] at hrevM
    exact hrevM
  have hzmid_1 : z_mid.1 = (Real.pi : ℂ) := by
    have h1 := congrArg Prod.fst hzmid_rev
    unfold slowRevPi at h1; dsimp only at h1; linear_combination -h1 / 2
  have hzmid_real : z_mid.1.im = 0 ∧ z_mid.2.im = 0 := by
    have hu0_re : u₀ = (((sgn * loc.d * Real.exp t₀ : ℝ) : ℂ), (0 : ℂ)) := by
      dsimp only [u₀, depUV]
      rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one, zero_div, mul_zero, zero_mul]
      refine Prod.ext ?_ rfl; push_cast; rfl
    have hz0_real : z₀.1.im = 0 ∧ z₀.2.im = 0 := by
      have hu_lt : |sgn * loc.d * Real.exp t₀| < pack.ρ₂ := by
        have h1 : ‖u₀‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hdep_in).trans_le
          ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
        rw [hu0_re, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs] at h1
        exact h1
      have hψ := pack.Ψ_real hK0 hKK₀ (depIdx sgn) (sgn * loc.d * Real.exp t₀) 0 hu_lt (by simp [pack.hρ₂])
      simpa [z₀, hu0_re] using hψ
    have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
    exact slowStep3_iter_real hKinv5 M z₀ hz0_real.1 hz0_real.2
  have hK_s1 : |K| ≤ kMaxSlow 1 := by
    have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
    exact (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans
      (by unfold kMaxSlow; gcongr; norm_num)
  have hrad_rev : radianRevC K (slowToRad K z_mid) = slowToRad K z_mid := by
    have h1 := slowToRad_revPi (ρ := 1) (z := z_mid) (by rw [mem_strip, hzmid_1]; simp) hK_s1
    change slowToRad K (slowRevPi z_mid) = _ at h1
    rw [hzmid_rev] at h1; exact h1.symm
  have hrad_1 : (slowToRad K z_mid).1 = (Real.pi : ℂ) := by
    have h1 := congrArg Prod.fst hrad_rev
    unfold radianRevC at h1; dsimp only at h1; linear_combination -h1 / 2
  have hrad_2_im : (slowToRad K z_mid).2.im = 0 := by
    have hzm_eq : z_mid = ((z_mid.1.re : ℂ), (z_mid.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl (by simpa using hzmid_real.1)) (Complex.ext rfl (by simpa using hzmid_real.2))
    rw [hzm_eq]; exact (slowToRad_real_im hK_s1).2
  exact ⟨ht₀_spec.1, hS_t₀, ht₀_uniq, hzmid_rev, hzmid_1, hzmid_real.2, hrad_1, hrad_2_im⟩

/-- Uniform existence and uniqueness of the small real symmetric crossing `t₀(K, sgn)` and
symmetry of its half-flight midpoint `z_mid`. -/
theorem exists_unique_symCrossing {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) :
    ∃ K_sym > 0, ∀ {K : ℝ}, 0 < K → K ≤ min loc.K₀' K_sym →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        let t₀ := symCrossingTime pack ρ₂_s loc K sgn
        let M := flightHalfSteps loc.H K
        let u₀ := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0)
        let z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₀
        let z_mid := (slowStep3 K)^[M] z₀
        |t₀| < 1 / 2 ∧
        S ((t₀ : ℂ), 0) = (-(t₀ : ℂ), 0) ∧
        (∀ t : ℝ, |t| < 1 / 2 → (S ((t : ℂ), 0)).1 = -(t : ℂ) → t = t₀) ∧
        slowRevPi z_mid = z_mid ∧
        z_mid.1 = (Real.pi : ℂ) ∧ z_mid.2.im = 0 ∧
        (slowToRad K z_mid).1 = (Real.pi : ℂ) ∧ (slowToRad K z_mid).2.im = 0 := by
  obtain ⟨K_d, C_d, hKd, hCd, hder_all⟩ := flightMap_deriv_exp_bounds hρ_pos loc (L := 0) le_rfl
  obtain ⟨K_e, hKe, hexp_all⟩ := exists_K_exp_div_le hρ_pos hCd
  obtain ⟨K_l, hKl, hlim_all⟩ := loc.hlim0 (min (1 / 4) (loc.r_E / 4)) (by have := loc.hrE_pos; positivity)
  refine ⟨min (min K_d K_e) K_l, by positivity, fun {K} hK0 hKK sgn hsgn => ?_⟩
  have hKK' : K ≤ loc.K₀' := hKK.trans (min_le_left _ _)
  have hKKs : K ≤ min (min K_d K_e) K_l := hKK.trans (min_le_right _ _)
  have hKKd : K ≤ K_d := hKKs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKKe : K ≤ K_e := hKKs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKKl : K ≤ K_l := hKKs.trans (min_le_right _ _)
  have hce := (hexp_all hK0 hKKe).2
  refine symCrossing_at_K hρ_pos hρ_lt loc hK0 hKK' hsgn
    (fun t hre him => hlim_all hK0 (le_min hKK' hKKl) sgn hsgn t hre him)
    (fun p hre him hpE => ?_)
  have hb := hder_all hK0 (le_min hKK' hKKd) sgn hsgn p hre (by simpa using him) hpE
  exact ⟨hb.1.trans hce, hb.2.2.2.trans hce⟩

/-- The symmetric crossing time `t₀(K, sgn)` tends uniformly to `0` as `K ↓ 0`. -/
theorem symCrossingTime_tendsto_zero {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) :
    ∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min loc.K₀' K_ε →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → |symCrossingTime pack ρ₂_s loc K sgn| ≤ ε := by
  obtain ⟨K_sym, hKsym, hsym⟩ := exists_unique_symCrossing hρ_pos hρ_lt loc
  intro ε hε
  obtain ⟨K_l, hKl, hlim⟩ := loc.hlim0 (2 * ε) (by linarith)
  refine ⟨min K_sym K_l, by positivity, fun {K} hK0 hKK sgn hsgn => ?_⟩
  have hKK' : K ≤ loc.K₀' := hKK.trans (min_le_left _ _)
  have hKKs : K ≤ K_sym := hKK.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKKl : K ≤ K_l := hKK.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ht_lt, hSt, _, _, _, _, _, _⟩ := hsym hK0 (le_min hKK' hKKs) sgn hsgn
  have h1 := (hlim hK0 (le_min hKK' hKKl) sgn hsgn (symCrossingTime pack ρ₂_s loc K sgn : ℂ)
    (by simp; linarith) (by simp [hρ_pos.le])).1
  have h2 : (flightMapRaw pack K sgn loc.d (flightSteps loc.H K) ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0)).1 -
      (symCrossingTime pack ρ₂_s loc K sgn : ℂ) = ((-2 * symCrossingTime pack ρ₂_s loc K sgn : ℝ) : ℂ) := by
    rw [hSt]; push_cast; ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

end SmallParameterStandardMap.ReturnGeom.R02
