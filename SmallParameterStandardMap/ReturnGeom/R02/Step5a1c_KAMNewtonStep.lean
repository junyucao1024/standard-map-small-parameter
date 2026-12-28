module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5a1b_JacMatHolo

@[expose] public section

/-!
# R02 Stage 5a1c: Single Quadratic KAM Newton Step

Builds on Step5a1b_JacMatHolo to prove kam_newton_step (R02 Sec 6, L249-255).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Part 1 of the KAM Newton step: constructs the adapted frame corrections `dlam`, `η1`, `η2`,
and `dK = M η` on `strip (r - 2 δ)` with exact cohomological equations and `C⁰`/`C¹` bounds. -/
private lemma kam_newton_solve_cohom {m₀ r₀ R_z M_1 r δ e : ℝ}
    (hm₀1 : 1 ≤ m₀) (hm₀2 : m₀ ≤ 2) (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4)
    (hRz : 0 < R_z) (hM1 : 0 < M_1) (hδ : 0 < δ) (h4δ : 4 * δ < r) (hr_le : r ≤ r₀) (he : 0 ≤ e)
    {G : ℂ × ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z })
    (hG_per : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2))
    (hG_real : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → p.1.im = 0 → p.2.im = 0 →
      (G p).1.im = 0 ∧ (G p).2.im = 0)
    (hG_fd : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖fderiv ℂ G p‖ ≤ M_1)
    (hG_b' : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖jacMat G p 0 1 - (m₀ : ℂ)‖ ≤ 1 / 16)
    {K : ℂ → ℂ × ℂ} {lam : ℝ}
    (hu₁ : StripHolomorphic (fun t => (K t).1 - t) r)
    (hu₂ : StripHolomorphic (fun t => (K t).2) r)
    (hK_real : IsRealOnReals (fun t => (K t).1) ∧ IsRealOnReals (fun t => (K t).2))
    (hK_in : ∀ t ∈ strip r, |(K t).1.im| ≤ (3 / 2 : ℝ) * r₀ ∧ ‖(K t).2‖ ≤ R_z / 2)
    (hK_d1 : ∀ t ∈ strip r, ‖deriv (fun z => (K z).1 - z) t‖ ≤ 1 / 16 ∧ ‖deriv (fun z => (K z).2) t‖ ≤ 1 / 16)
    (hE_bd : ∀ t ∈ strip r, ‖G (K t) - K (t + (Real.sqrt 2 : ℂ)) - (0, (lam : ℂ))‖ ≤ e) :
    let α : ℂ := (Real.sqrt 2 : ℂ)
    let k1' : ℂ → ℂ := fun t => 1 + deriv (fun z => (K z).1 - z) t
    let k2' : ℂ → ℂ := fun t => deriv (fun z => (K z).2) t
    let E : ℂ → ℂ × ℂ := fun t => G (K t) - K (t + α) - (0, (lam : ℂ))
    let g : ℂ → ℂ × ℂ := fun t => matAppC (kamFrameInv (k1' (t + α)) (k2' (t + α))) (E t)
    let b' : ℂ → ℂ := fun t => (k1' (t + α))⁻¹ * jacMat G (K t) 0 1 * (k1' t)⁻¹
    ∃ (dlam : ℝ) (η1 η2 : ℂ → ℂ),
      |dlam| ≤ 4 * e ∧
      (∀ t ∈ strip r, ‖b' t‖ ≤ 3) ∧
      StripHolomorphic (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).1) (r - 2 * δ) ∧
      StripHolomorphic (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).2) (r - 2 * δ) ∧
      IsRealOnReals (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).1) ∧
      IsRealOnReals (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).2) ∧
      (∀ t ∈ strip (r - 2 * δ), ‖(η1 t, η2 t)‖ ≤ 280 * e / δ ^ 4) ∧
      (∀ t ∈ strip (r - 2 * δ), ‖matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)‖ ≤ 1120 * e / δ ^ 4) ∧
      (∀ t ∈ strip (r - 2 * δ), η1 (t + α) - η1 t = (g t).1 + b' t * η2 t) ∧
      (∀ t ∈ strip (r - δ), η2 (t + α) - η2 t = (g t).2 - k1' (t + α) * (dlam : ℂ)) := by
  set α : ℂ := (Real.sqrt 2 : ℂ)
  have hr_pos : 0 < r := by linarith
  have hδ1 : δ < 1 := by linarith
  let Ω : Set (ℂ × ℂ) := { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z }
  have hK_Ω : ∀ t ∈ strip r, K t ∈ Ω := fun t ht =>
    ⟨by linarith [(hK_in t ht).1], by linarith [(hK_in t ht).2]⟩
  let u₁ : ℂ → ℂ := fun t => (K t).1 - t
  let u₂ : ℂ → ℂ := fun t => (K t).2
  let k1' : ℂ → ℂ := fun t => 1 + deriv u₁ t
  let k2' : ℂ → ℂ := fun t => deriv u₂ t
  have hK1_diff : DifferentiableOn ℂ (fun t => (K t).1) (strip r) :=
    (hu₁.differentiableOn.add differentiableOn_id).congr fun t _ => by dsimp [u₁]; ring
  have hK_diff : DifferentiableOn ℂ K (strip r) := hK1_diff.prodMk hu₂.differentiableOn
  have hK_per : ∀ t ∈ strip r, K (t + 1) = ((K t).1 + 1, (K t).2) := fun t ht => by
    have h1 := hu₁.periodic t ht
    have h2 := hu₂.periodic t ht
    ext
    · linear_combination h1
    · exact h2
  have hk1'_bds : ∀ t ∈ strip r, 15 / 16 ≤ ‖k1' t‖ ∧ ‖k1' t‖ ≤ 17 / 16 ∧
      k1' t ≠ 0 ∧ ‖(k1' t)⁻¹‖ ≤ 16 / 15 ∧ ‖(k1' t)⁻¹ - 1‖ ≤ 1 / 15 := fun t ht => by
    have hsub : ‖k1' t - 1‖ ≤ 1 / 16 := by simpa [k1'] using (hK_d1 t ht).1
    have hlo : 15 / 16 ≤ ‖k1' t‖ := by
      have ht1 := norm_sub_norm_le (1 : ℂ) (-(k1' t - 1))
      rw [sub_neg_eq_add, norm_one, norm_neg, show (1 : ℂ) + (k1' t - 1) = k1' t by ring] at ht1; linarith
    have hhi : ‖k1' t‖ ≤ 17 / 16 := by
      have ht1 := norm_add_le (k1' t - 1) 1; rw [sub_add_cancel, norm_one] at ht1; linarith
    have hne : k1' t ≠ 0 := by intro h0; rw [h0, norm_zero] at hlo; linarith
    have hinv : ‖(k1' t)⁻¹‖ ≤ 16 / 15 := by
      rw [norm_inv]; exact (inv_le_comm₀ (by positivity) (by positivity)).mp (by linarith)
    have hinv1 : ‖(k1' t)⁻¹ - 1‖ ≤ 1 / 15 := by
      have heq : (k1' t)⁻¹ - 1 = -(k1' t - 1) / k1' t := by field_simp [hne]; ring
      rw [heq, norm_div, norm_neg]
      calc ‖k1' t - 1‖ / ‖k1' t‖ ≤ (1 / 16) / (15 / 16) := div_le_div₀ (by positivity) hsub (by positivity) hlo
        _ = 1 / 15 := by norm_num
    exact ⟨hlo, hhi, hne, hinv, hinv1⟩
  have hM_bd : ∀ t ∈ strip r, ∀ row col : Fin 2, ‖kamFrame (k1' t) (k2' t) row col‖ ≤ 2 := fun t ht row col => by
    have hk1 := hk1'_bds t ht; have hk2 := (hK_d1 t ht).2
    have hinv : ‖k1' t‖⁻¹ ≤ 16 / 15 := by rw [← norm_inv]; exact hk1.2.2.2.1
    fin_cases row <;> fin_cases col <;> simp [kamFrame] <;> linarith [hk1.2.1, hinv]
  have hMinv_bd : ∀ t ∈ strip r, ∀ row col : Fin 2, ‖kamFrameInv (k1' t) (k2' t) row col‖ ≤ 2 := fun t ht row col => by
    have hk1 := hk1'_bds t ht; have hk2 := (hK_d1 t ht).2
    have hinv : ‖k1' t‖⁻¹ ≤ 16 / 15 := by rw [← norm_inv]; exact hk1.2.2.2.1
    fin_cases row <;> fin_cases col <;> simp [kamFrameInv, norm_neg] <;> linarith [hk1.2.1, hinv]
  have hk1'_holo : StripHolomorphic k1' r := by
    refine ⟨(differentiableOn_const 1).add (hu₁.differentiableOn.deriv (isOpen_strip r)), fun t ht => ?_,
      ⟨2, by norm_num, fun t ht => by linarith [(hk1'_bds t ht).2.1]⟩⟩
    have hev : (fun w => u₁ (w + 1)) =ᶠ[𝓝 t] u₁ := by
      filter_upwards [(isOpen_strip r).mem_nhds ht] with w hw; exact hu₁.periodic w hw
    have h1 : HasDerivAt (fun w => u₁ (w + 1)) (deriv u₁ (t + 1)) t := by
      have ht1 : t + 1 ∈ strip r := by simpa using add_ofReal_mem_strip ht 1
      have hfd := (hu₁.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds ht1)).hasFDerivAt
      simpa [Function.comp_def] using (hfd.comp t ((hasFDerivAt_id (𝕜 := ℂ) t).add_const (1 : ℂ))).hasDerivAt
    dsimp [k1']; rw [(h1.congr_of_eventuallyEq hev.symm).deriv]
  have hk2'_holo : StripHolomorphic k2' r := by
    refine ⟨hu₂.differentiableOn.deriv (isOpen_strip r), fun t ht => ?_,
      ⟨1 / 16, by norm_num, fun t ht => (hK_d1 t ht).2⟩⟩
    have hev : (fun w => u₂ (w + 1)) =ᶠ[𝓝 t] u₂ := by
      filter_upwards [(isOpen_strip r).mem_nhds ht] with w hw; exact hu₂.periodic w hw
    have h1 : HasDerivAt (fun w => u₂ (w + 1)) (deriv u₂ (t + 1)) t := by
      have ht1 : t + 1 ∈ strip r := by simpa using add_ofReal_mem_strip ht 1
      have hfd := (hu₂.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds ht1)).hasFDerivAt
      simpa [Function.comp_def] using (hfd.comp t ((hasFDerivAt_id (𝕜 := ℂ) t).add_const (1 : ℂ))).hasDerivAt
    dsimp [k2']; rw [(h1.congr_of_eventuallyEq hev.symm).deriv]
  have hk1'_real : IsRealOnReals k1' := fun x => by
    have hu1_real : IsRealOnReals u₁ := fun y => by
      change ((K (y : ℂ)).1 - (y : ℂ)).im = 0; rw [Complex.sub_im, hK_real.1 y, Complex.ofReal_im, sub_zero]
    have h := isRealOnReals_deriv hr_pos hu₁ hu1_real x
    change (1 + deriv u₁ (x : ℂ)).im = 0; rw [Complex.add_im, Complex.one_im, h, zero_add]
  have hk2'_real : IsRealOnReals k2' := isRealOnReals_deriv hr_pos hu₂ hK_real.2
  have hk1'_inv_holo : StripHolomorphic (fun t => (k1' t)⁻¹) r :=
    ⟨hk1'_holo.differentiableOn.inv (fun t ht => (hk1'_bds t ht).2.2.1),
      fun t ht => by rw [hk1'_holo.periodic t ht],
      ⟨2, by norm_num, fun t ht => by linarith [(hk1'_bds t ht).2.2.2.1]⟩⟩
  have hk1'_inv_real : IsRealOnReals (fun t => (k1' t)⁻¹) := fun x => by
    change ((k1' (x : ℂ))⁻¹).im = 0
    rw [show k1' (x : ℂ) = ((k1' (x : ℂ)).re : ℂ) from Complex.ext rfl (hk1'_real x),
      ← Complex.ofReal_inv, Complex.ofReal_im]
  -- Error `E` and adapted error `g`
  let E : ℂ → ℂ × ℂ := fun t => G (K t) - K (t + α) - (0, (lam : ℂ))
  have hGK_diff : DifferentiableOn ℂ (fun t => G (K t)) (strip r) := hG_diff.comp hK_diff (fun t ht => hK_Ω t ht)
  have hKα_diff : DifferentiableOn ℂ (fun t => K (t + α)) (strip r) :=
    hK_diff.comp (differentiableOn_id.add (differentiableOn_const α)) (fun t ht => add_ofReal_mem_strip ht (Real.sqrt 2))
  have hE_holo1 : StripHolomorphic (fun t => (E t).1) r :=
    ⟨((differentiableOn_fst.comp hGK_diff (mapsTo_univ _ _)).sub
        (differentiableOn_fst.comp hKα_diff (mapsTo_univ _ _))).sub (differentiableOn_const 0),
     fun t ht => by
       have htα : t + α ∈ strip r := add_ofReal_mem_strip ht (Real.sqrt 2)
       have hadd : t + 1 + α = t + α + 1 := by ring
       dsimp [E]; rw [hK_per t ht, hG_per (K t) (hK_Ω t ht).1 (hK_Ω t ht).2, hadd, hK_per (t + α) htα]; ring,
     ⟨e, he, fun t ht => (le_max_left _ _).trans (hE_bd t ht)⟩⟩
  have hE_holo2 : StripHolomorphic (fun t => (E t).2) r :=
    ⟨((differentiableOn_snd.comp hGK_diff (mapsTo_univ _ _)).sub
        (differentiableOn_snd.comp hKα_diff (mapsTo_univ _ _))).sub (differentiableOn_const (lam : ℂ)),
     fun t ht => by
       have htα : t + α ∈ strip r := add_ofReal_mem_strip ht (Real.sqrt 2)
       have hadd : t + 1 + α = t + α + 1 := by ring
       dsimp [E]; rw [hK_per t ht, hG_per (K t) (hK_Ω t ht).1 (hK_Ω t ht).2, hadd, hK_per (t + α) htα],
     ⟨e, he, fun t ht => (le_max_right _ _).trans (hE_bd t ht)⟩⟩
  have hE_real : IsRealOnReals (fun t => (E t).1) ∧ IsRealOnReals (fun t => (E t).2) := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hΩ := hK_Ω (x : ℂ) (ofReal_mem_strip hr_pos x)
      have hGr := hG_real (K (x : ℂ)) hΩ.1 hΩ.2 (hK_real.1 x) (hK_real.2 x)
      have hKαr := hK_real.1 (x + Real.sqrt 2); rw [Complex.ofReal_add] at hKαr
      dsimp [E, α]; simp [hGr.1, hKαr]
    · have hΩ := hK_Ω (x : ℂ) (ofReal_mem_strip hr_pos x)
      have hGr := hG_real (K (x : ℂ)) hΩ.1 hΩ.2 (hK_real.1 x) (hK_real.2 x)
      have hKαr := hK_real.2 (x + Real.sqrt 2); rw [Complex.ofReal_add] at hKαr
      dsimp [E, α]; simp [hGr.2, hKαr]
  let g : ℂ → ℂ × ℂ := fun t => matAppC (kamFrameInv (k1' (t + α)) (k2' (t + α))) (E t)
  have hg_bd : ∀ t ∈ strip r, ‖g t‖ ≤ 4 * e := fun t ht =>
    (norm_matAppC_le (by norm_num) (hMinv_bd (t + α) (add_ofReal_mem_strip ht (Real.sqrt 2))) (E t)).trans
      (by linarith [hE_bd t ht])
  have hg1_holo : StripHolomorphic (fun t => (g t).1) r := by
    have heq : (fun t => (g t).1) = fun t => (k1' (t + α))⁻¹ * (E t).1 := by
      funext t; simp [g, matAppC, kamFrameInv]
    rw [heq]; exact (stripHolomorphic_shiftα hk1'_inv_holo).mul hE_holo1
  have hg2_holo : StripHolomorphic (fun t => (g t).2) r := by
    have heq : (fun t => (g t).2) = fun t => -(k2' (t + α)) * (E t).1 + k1' (t + α) * (E t).2 := by
      funext t; simp [g, matAppC, kamFrameInv]
    rw [heq]; exact ((stripHolomorphic_shiftα hk2'_holo).neg.mul hE_holo1).add ((stripHolomorphic_shiftα hk1'_holo).mul hE_holo2)
  have hg1_real : IsRealOnReals (fun t => (g t).1) := fun x => by
    have h1 := isRealOnReals_shiftα hk1'_inv_real x; have h2 := hE_real.1 x
    change ((k1' ((x : ℂ) + α))⁻¹ * (E (x : ℂ)).1 + 0 * (E (x : ℂ)).2).im = 0
    rw [zero_mul, add_zero, Complex.mul_im, h1, h2]; ring
  have hg2_real : IsRealOnReals (fun t => (g t).2) := fun x => by
    have h1 := isRealOnReals_shiftα hk2'_real x; have h2 := hE_real.1 x
    have h3 := isRealOnReals_shiftα hk1'_real x; have h4 := hE_real.2 x
    change (-(k2' ((x : ℂ) + α)) * (E (x : ℂ)).1 + k1' ((x : ℂ) + α) * (E (x : ℂ)).2).im = 0
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.neg_im, h1, h2, h3, h4]; ring
  -- `dlam`, `rhs2`, `η20`
  set dlam : ℝ := (fourierCoeffStrip (fun t => (g t).2) 0).re
  have hdlam_eq : (dlam : ℂ) = fourierCoeffStrip (fun t => (g t).2) 0 :=
    Complex.ext rfl (by simpa [dlam] using (fourierCoeffStrip_real_im_zero hg2_real).symm)
  have hdlam_bd : |dlam| ≤ 4 * e :=
    (Complex.abs_re_le_norm _).trans (norm_fourierCoeffStrip_zero_le hr_pos hg2_holo
      (fun t ht => (le_max_right _ _).trans (hg_bd t ht)))
  let rhs2 : ℂ → ℂ := fun t => (g t).2 - k1' (t + α) * (dlam : ℂ)
  have hrhs2_holo : StripHolomorphic rhs2 r :=
    hg2_holo.sub ((stripHolomorphic_shiftα hk1'_holo).mul (stripHolomorphic_const_val (dlam : ℂ) r))
  have hrhs2_bd : ∀ t ∈ strip r, ‖rhs2 t‖ ≤ 12 * e := fun t ht => by
    have h1 : ‖(g t).2‖ ≤ 4 * e := (le_max_right _ _).trans (hg_bd t ht)
    have h2 : ‖k1' (t + α)‖ ≤ 2 := by linarith [(hk1'_bds (t + α) (add_ofReal_mem_strip ht (Real.sqrt 2))).2.1]
    have h3 : ‖(dlam : ℂ)‖ ≤ 4 * e := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hdlam_bd
    have htri := norm_sub_le (g t).2 (k1' (t + α) * (dlam : ℂ))
    rw [norm_mul] at htri
    have hm := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
    linarith
  have hrhs2_real : IsRealOnReals rhs2 := fun x => by
    change ((g (x : ℂ)).2 - k1' ((x : ℂ) + α) * (dlam : ℂ)).im = 0
    rw [Complex.sub_im, Complex.mul_im, hg2_real x, isRealOnReals_shiftα hk1'_real x, Complex.ofReal_im]; ring
  have hk1'α_mean : fourierCoeffStrip (fun t => k1' (t + α)) 0 = 1 := by
    have hshift_u1 : StripHolomorphic (fun t => u₁ (t + α)) r := stripHolomorphic_shiftα hu₁
    have h0 := fourierCoeffStrip_deriv_eq_zero hr_pos hshift_u1
    have hcongr : fourierCoeffStrip (fun t => k1' (t + α)) 0 =
        ∫ x in (0 : ℝ)..(1 : ℝ), ((1 : ℂ) + deriv (fun w => u₁ (w + α)) (x : ℂ)) := by
      unfold fourierCoeffStrip
      simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hxα : (x : ℂ) + α ∈ strip r := add_ofReal_mem_strip (ofReal_mem_strip hr_pos x) (Real.sqrt 2)
      have hfd := (hu₁.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds hxα)).hasFDerivAt
      have hd : HasDerivAt (fun w => u₁ (w + α)) (deriv u₁ ((x : ℂ) + α)) (x : ℂ) := by
        simpa [Function.comp_def] using (hfd.comp (x : ℂ) ((hasFDerivAt_id (𝕜 := ℂ) (x : ℂ)).add_const α)).hasDerivAt
      dsimp [k1']; rw [hd.deriv]
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const]
    · have h1 : (∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℂ)) = 1 := by simp
      have h2 : (∫ x in (0 : ℝ)..(1 : ℝ), deriv (fun w => u₁ (w + α)) (x : ℂ)) =
          fourierCoeffStrip (deriv (fun w => u₁ (w + α))) 0 := by unfold fourierCoeffStrip; simp
      rw [h1, h2, h0, add_zero]
    · exact ((hshift_u1.differentiableOn.deriv (isOpen_strip r)).continuousOn.comp
        Complex.continuous_ofReal.continuousOn (fun x _ => ofReal_mem_strip hr_pos x)).intervalIntegrable
  have hrhs2_mean : fourierCoeffStrip rhs2 0 = 0 := by
    unfold fourierCoeffStrip
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have hi1 : IntervalIntegrable (fun x : ℝ => (g (x : ℂ)).2) MeasureTheory.volume 0 1 :=
      (hg2_holo.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x _ => ofReal_mem_strip hr_pos x)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x : ℝ => k1' ((x : ℂ) + α) * (dlam : ℂ)) MeasureTheory.volume 0 1 :=
      (((stripHolomorphic_shiftα hk1'_holo).differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x _ => ofReal_mem_strip hr_pos x)).mul continuousOn_const).intervalIntegrable
    change (∫ x in (0 : ℝ)..(1 : ℝ), ((g (x : ℂ)).2 - k1' ((x : ℂ) + α) * (dlam : ℂ))) = 0
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const]
    have h1 : (∫ x in (0 : ℝ)..(1 : ℝ), (g (x : ℂ)).2) = fourierCoeffStrip (fun t => (g t).2) 0 := by unfold fourierCoeffStrip; simp
    have h2 : (∫ x in (0 : ℝ)..(1 : ℝ), k1' ((x : ℂ) + α)) = fourierCoeffStrip (fun t => k1' (t + α)) 0 := by unfold fourierCoeffStrip; simp
    rw [h1, h2, hk1'α_mean, one_mul, ← hdlam_eq, sub_self]
  obtain ⟨hη20_holo, hη20_bd, hη20_eq, hη20_real, _⟩ :=
    cohomSolve_props hr_pos hδ (by linarith) hδ1 (by positivity) hrhs2_holo hrhs2_bd hrhs2_mean hrhs2_real
  let η20 : ℂ → ℂ := cohomSolve rhs2
  -- `b'`, `c2`, `η2`, `η1`
  let b' : ℂ → ℂ := fun t => (k1' (t + α))⁻¹ * jacMat G (K t) 0 1 * (k1' t)⁻¹
  have hb'_close : ∀ t ∈ strip r, ‖b' t - (m₀ : ℂ)‖ ≤ 78 / 225 ∧ ‖b' t‖ ≤ 3 := fun t ht => by
    have hk := hk1'_bds t ht; have hkα := hk1'_bds (t + α) (add_ofReal_mem_strip ht (Real.sqrt 2))
    have hG01 := hG_b' (K t) (hK_Ω t ht).1 (hK_Ω t ht).2
    have hprod_sub : ‖(k1' (t + α))⁻¹ * (k1' t)⁻¹ - 1‖ ≤ 31 / 225 := by
      have heq : (k1' (t + α))⁻¹ * (k1' t)⁻¹ - 1 = ((k1' (t + α))⁻¹ - 1) * (k1' t)⁻¹ + ((k1' t)⁻¹ - 1) := by ring
      rw [heq]
      have htri := norm_add_le (((k1' (t + α))⁻¹ - 1) * (k1' t)⁻¹) ((k1' t)⁻¹ - 1)
      rw [norm_mul] at htri
      have hm := mul_le_mul hkα.2.2.2.2 hk.2.2.2.1 (norm_nonneg _) (by positivity)
      linarith [hk.2.2.2.2]
    have hprod_le : ‖(k1' (t + α))⁻¹ * (k1' t)⁻¹‖ ≤ 256 / 225 := by
      rw [norm_mul]
      calc ‖(k1' (t + α))⁻¹‖ * ‖(k1' t)⁻¹‖ ≤ (16 / 15) * (16 / 15) :=
            mul_le_mul hkα.2.2.2.1 hk.2.2.2.1 (norm_nonneg _) (by positivity)
        _ = 256 / 225 := by norm_num
    have hsub_eq : b' t - (m₀ : ℂ) =
        ((k1' (t + α))⁻¹ * (k1' t)⁻¹) * (jacMat G (K t) 0 1 - (m₀ : ℂ)) +
          ((k1' (t + α))⁻¹ * (k1' t)⁻¹ - 1) * (m₀ : ℂ) := by dsimp [b']; ring
    have hcl : ‖b' t - (m₀ : ℂ)‖ ≤ 78 / 225 := by
      rw [hsub_eq]
      have htri := norm_add_le (((k1' (t + α))⁻¹ * (k1' t)⁻¹) * (jacMat G (K t) 0 1 - (m₀ : ℂ)))
        (((k1' (t + α))⁻¹ * (k1' t)⁻¹ - 1) * (m₀ : ℂ))
      have hm1 : ‖((k1' (t + α))⁻¹ * (k1' t)⁻¹) * (jacMat G (K t) 0 1 - (m₀ : ℂ))‖ ≤ (256 / 225) * (1 / 16) := by
        rw [norm_mul]; exact mul_le_mul hprod_le hG01 (norm_nonneg _) (by positivity)
      have hm2 : ‖((k1' (t + α))⁻¹ * (k1' t)⁻¹ - 1) * (m₀ : ℂ)‖ ≤ (31 / 225) * 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact mul_le_mul hprod_sub hm₀2 (by linarith) (by positivity)
      linarith
    have hbd : ‖b' t‖ ≤ 3 := by
      have htri := norm_add_le (b' t - (m₀ : ℂ)) (m₀ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at htri
      linarith
    exact ⟨hcl, hbd⟩
  obtain ⟨hG01_holo, hG01_real⟩ := jacMat_G01_stripHolomorphic hr₀ hRz hM1 hr_pos hG_diff hG_per hG_real hG_fd
    hK_diff hK_per hK_real hK_in
  have hb'_holo : StripHolomorphic b' r := ((stripHolomorphic_shiftα hk1'_inv_holo).mul hG01_holo).mul hk1'_inv_holo
  have hb'_real : IsRealOnReals b' := fun x => by
    change ((k1' ((x : ℂ) + α))⁻¹ * jacMat G (K (x : ℂ)) 0 1 * (k1' (x : ℂ))⁻¹).im = 0
    have h1 := isRealOnReals_shiftα hk1'_inv_real x; have h2 := hG01_real x; have h3 := hk1'_inv_real x
    rw [Complex.mul_im, Complex.mul_im, h1, h2, h3]; ring
  have hb'_mean_im : (fourierCoeffStrip b' 0).im = 0 := fourierCoeffStrip_real_im_zero hb'_real
  have hb'_mean_ge : 1 / 2 ≤ (fourierCoeffStrip b' 0).re := by
    unfold fourierCoeffStrip
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have heq : (fun x : ℝ => b' (x : ℂ)) = fun x : ℝ => ((b' (x : ℂ)).re : ℂ) := by
      funext x; exact Complex.ext rfl (by simpa using hb'_real x)
    rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (b' (x : ℂ)).re := fun x _ => by
      have h1 := (Complex.abs_re_le_norm _).trans (hb'_close (x : ℂ) (ofReal_mem_strip hr_pos x)).1
      rw [Complex.sub_re, Complex.ofReal_re] at h1; linarith [(abs_le.mp h1).1]
    have hi : IntervalIntegrable (fun x : ℝ => (b' (x : ℂ)).re) MeasureTheory.volume 0 1 :=
      (Complex.continuous_re.comp_continuousOn (hb'_holo.differentiableOn.continuousOn.comp
        Complex.continuous_ofReal.continuousOn (fun x _ => ofReal_mem_strip hr_pos x))).intervalIntegrable
    simpa using intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) intervalIntegrable_const hi hpt
  let num1 : ℂ → ℂ := fun t => (g t).1 + b' t * η20 t
  have hnum1_holo : StripHolomorphic num1 (r - δ) :=
    (hg1_holo.mono (by linarith)).add ((hb'_holo.mono (by linarith)).mul hη20_holo)
  have hnum1_real : IsRealOnReals num1 := fun x => by
    change ((g (x : ℂ)).1 + b' (x : ℂ) * η20 (x : ℂ)).im = 0
    rw [Complex.add_im, Complex.mul_im, hg1_real x, hb'_real x, hη20_real x]; ring
  have hnum1_bd : ∀ t ∈ strip (r - δ), ‖num1 t‖ ≤ 40 * e / δ ^ 2 := fun t ht => by
    have htr : t ∈ strip r := strip_mono (by linarith) ht
    have h1 : ‖(g t).1‖ ≤ 4 * e := (le_max_left _ _).trans (hg_bd t htr)
    have h2 : ‖b' t‖ ≤ 3 := (hb'_close t htr).2
    have h3 : ‖η20 t‖ ≤ 12 * e / δ ^ 2 := by have h := hη20_bd t ht; rwa [inv_pow, ← div_eq_mul_inv] at h
    have htri := norm_add_le (g t).1 (b' t * η20 t); rw [norm_mul] at htri
    have hm := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    have h4e : 4 * e ≤ 4 * e / δ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hδ)]; nlinarith
    change ‖(g t).1 + b' t * η20 t‖ ≤ 40 * e / δ ^ 2
    linarith [show 4 * e / δ ^ 2 + 3 * (12 * e / δ ^ 2) = 40 * e / δ ^ 2 by ring]
  set c2 : ℝ := -(fourierCoeffStrip num1 0).re / (fourierCoeffStrip b' 0).re
  have hc2_bd : |c2| ≤ 80 * e / δ ^ 2 := by
    have h1 : |(fourierCoeffStrip num1 0).re| ≤ 40 * e / δ ^ 2 :=
      (Complex.abs_re_le_norm _).trans (norm_fourierCoeffStrip_zero_le (by linarith) hnum1_holo hnum1_bd)
    dsimp [c2]; rw [abs_div, abs_neg]
    rw [abs_of_pos (by linarith [hb'_mean_ge] : 0 < (fourierCoeffStrip b' 0).re)]
    calc |(fourierCoeffStrip num1 0).re| / (fourierCoeffStrip b' 0).re
        ≤ (40 * e / δ ^ 2) / (1 / 2) := div_le_div₀ (by positivity) h1 (by norm_num) hb'_mean_ge
      _ = 80 * e / δ ^ 2 := by ring
  let η2 : ℂ → ℂ := fun t => η20 t + (c2 : ℂ)
  have hη2_holo : StripHolomorphic η2 (r - δ) := hη20_holo.add (stripHolomorphic_const_val (c2 : ℂ) (r - δ))
  have hη2_real : IsRealOnReals η2 := fun x => by
    change (η20 (x : ℂ) + (c2 : ℂ)).im = 0; rw [Complex.add_im, hη20_real x, Complex.ofReal_im, add_zero]
  have hη2_bd : ∀ t ∈ strip (r - δ), ‖η2 t‖ ≤ 92 * e / δ ^ 2 := fun t ht => by
    have h1 : ‖η20 t‖ ≤ 12 * e / δ ^ 2 := by have h := hη20_bd t ht; rwa [inv_pow, ← div_eq_mul_inv] at h
    have h2 : ‖(c2 : ℂ)‖ ≤ 80 * e / δ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc2_bd
    have htri := norm_add_le (η20 t) (c2 : ℂ)
    change ‖η20 t + (c2 : ℂ)‖ ≤ 92 * e / δ ^ 2
    linarith [show 12 * e / δ ^ 2 + 80 * e / δ ^ 2 = 92 * e / δ ^ 2 by ring]
  have hη2_eq : ∀ t ∈ strip (r - δ), η2 (t + α) - η2 t = rhs2 t := fun t ht => by
    dsimp [η2]; rw [add_sub_add_right_eq_sub]; exact hη20_eq t ht
  let rhs1 : ℂ → ℂ := fun t => (g t).1 + b' t * η2 t
  have hrhs1_holo : StripHolomorphic rhs1 (r - δ) :=
    (hg1_holo.mono (by linarith)).add ((hb'_holo.mono (by linarith)).mul hη2_holo)
  have hrhs1_real : IsRealOnReals rhs1 := fun x => by
    change ((g (x : ℂ)).1 + b' (x : ℂ) * η2 (x : ℂ)).im = 0
    rw [Complex.add_im, Complex.mul_im, hg1_real x, hb'_real x, hη2_real x]; ring
  have hrhs1_bd : ∀ t ∈ strip (r - δ), ‖rhs1 t‖ ≤ 280 * e / δ ^ 2 := fun t ht => by
    have htr : t ∈ strip r := strip_mono (by linarith) ht
    have h1 : ‖(g t).1‖ ≤ 4 * e := (le_max_left _ _).trans (hg_bd t htr)
    have h2 : ‖b' t‖ ≤ 3 := (hb'_close t htr).2
    have h3 : ‖η2 t‖ ≤ 92 * e / δ ^ 2 := hη2_bd t ht
    have htri := norm_add_le (g t).1 (b' t * η2 t); rw [norm_mul] at htri
    have hm := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    have h4e : 4 * e ≤ 4 * e / δ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hδ)]; nlinarith
    change ‖(g t).1 + b' t * η2 t‖ ≤ 280 * e / δ ^ 2
    linarith [show 4 * e / δ ^ 2 + 3 * (92 * e / δ ^ 2) = 280 * e / δ ^ 2 by ring]
  have hrhs1_mean : fourierCoeffStrip rhs1 0 = 0 := by
    have hsplit : rhs1 = fun t => num1 t + b' t * (c2 : ℂ) := by funext t; dsimp [rhs1, num1, η2]; ring
    rw [hsplit]; unfold fourierCoeffStrip
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have hi1 : IntervalIntegrable (fun x : ℝ => num1 (x : ℂ)) MeasureTheory.volume 0 1 :=
      (hnum1_holo.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x _ => ofReal_mem_strip (by linarith) x)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x : ℝ => b' (x : ℂ) * (c2 : ℂ)) MeasureTheory.volume 0 1 :=
      ((hb'_holo.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x _ => ofReal_mem_strip hr_pos x)).mul continuousOn_const).intervalIntegrable
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
    have h1 : (∫ x in (0 : ℝ)..(1 : ℝ), num1 (x : ℂ)) = fourierCoeffStrip num1 0 := by unfold fourierCoeffStrip; simp
    have h2 : (∫ x in (0 : ℝ)..(1 : ℝ), b' (x : ℂ)) = fourierCoeffStrip b' 0 := by unfold fourierCoeffStrip; simp
    rw [h1, h2]
    have hnum_eq : fourierCoeffStrip num1 0 = ((fourierCoeffStrip num1 0).re : ℂ) :=
      Complex.ext rfl (by simpa using fourierCoeffStrip_real_im_zero hnum1_real)
    have hb_eq : fourierCoeffStrip b' 0 = ((fourierCoeffStrip b' 0).re : ℂ) :=
      Complex.ext rfl (by simpa using hb'_mean_im)
    rw [hnum_eq, hb_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hne : (fourierCoeffStrip b' 0).re ≠ 0 := by linarith
    have h0 : (fourierCoeffStrip num1 0).re + (fourierCoeffStrip b' 0).re * c2 = 0 := by
      dsimp [c2]; field_simp [hne]; ring
    rw [h0, Complex.ofReal_zero]
  obtain ⟨hη1_holo, hη1_bd, hη1_eq, hη1_real, _⟩ :=
    cohomSolve_props (by linarith) hδ (by linarith) hδ1 (by positivity) hrhs1_holo hrhs1_bd hrhs1_mean hrhs1_real
  let η1 : ℂ → ℂ := cohomSolve rhs1
  have hη_bd : ∀ t ∈ strip (r - 2 * δ), ‖(η1 t, η2 t)‖ ≤ 280 * e / δ ^ 4 := fun t ht => by
    have ht1 : t ∈ strip (r - δ) := strip_mono (by linarith) ht
    have h1 : ‖η1 t‖ ≤ 280 * e / δ ^ 4 := by
      have h := hη1_bd t (by simpa [sub_sub, two_mul] using ht)
      calc ‖η1 t‖ ≤ (280 * e / δ ^ 2) * δ⁻¹ ^ 2 := h
        _ = 280 * e / δ ^ 4 := by field_simp [hδ.ne']
    have h2 : ‖η2 t‖ ≤ 280 * e / δ ^ 4 := by
      have h := hη2_bd t ht1
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith
      have h92 : 92 * e / δ ^ 2 ≤ 280 * e / δ ^ 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hδ) (pow_pos hδ 4)]
        have hpos : 0 ≤ e * δ ^ 2 := by positivity
        nlinarith [show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring]
      exact h.trans h92
    exact max_le h1 h2
  have hdK1_holo : StripHolomorphic (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).1) (r - 2 * δ) := by
    have heq : (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).1) = fun t => k1' t * η1 t := by
      funext t; simp [matAppC, kamFrame]
    rw [heq]; exact (hk1'_holo.mono (by linarith)).mul (by simpa [sub_sub, two_mul] using hη1_holo)
  have hdK2_holo : StripHolomorphic (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).2) (r - 2 * δ) := by
    have heq : (fun t => (matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)).2) =
        fun t => k2' t * η1 t + (k1' t)⁻¹ * η2 t := by funext t; simp [matAppC, kamFrame]
    rw [heq]
    exact ((hk2'_holo.mono (by linarith)).mul (by simpa [sub_sub, two_mul] using hη1_holo)).add
      ((hk1'_inv_holo.mono (by linarith)).mul (hη2_holo.mono (by linarith)))
  refine ⟨dlam, η1, η2, hdlam_bd, fun t ht => (hb'_close t ht).2, hdK1_holo, hdK2_holo,
    fun x => by
      change (k1' (x : ℂ) * η1 (x : ℂ) + 0 * η2 (x : ℂ)).im = 0
      rw [zero_mul, add_zero, Complex.mul_im, hk1'_real x, hη1_real x]; ring,
    fun x => by
      change (k2' (x : ℂ) * η1 (x : ℂ) + (k1' (x : ℂ))⁻¹ * η2 (x : ℂ)).im = 0
      rw [Complex.add_im, Complex.mul_im, Complex.mul_im, hk2'_real x, hη1_real x, hk1'_inv_real x, hη2_real x]; ring,
    hη_bd,
    fun t ht => by
      have h1 := norm_matAppC_le (by norm_num) (hM_bd t (strip_mono (by linarith) ht)) (η1 t, η2 t)
      have h2 := hη_bd t ht
      linarith [show 2 * 2 * (280 * e / δ ^ 4) = 1120 * e / δ ^ 4 by ring],
    fun t ht => hη1_eq t (by simpa [sub_sub, two_mul] using ht), hη2_eq⟩

/-- One quadratic KAM Newton step shrinking `strip r` to `strip (r - 4 δ)` (`R02` Sec 6, L249–255). -/
theorem kam_newton_step {m₀ r₀ R_z M_1 r δ e : ℝ}
    (hm₀1 : 1 ≤ m₀) (hm₀2 : m₀ ≤ 2) (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4)
    (hRz : 0 < R_z) (hM1 : 0 < M_1) (hδ : 0 < δ) (h4δ : 4 * δ < r) (hr_le : r ≤ r₀) (he : 0 ≤ e)
    {G : ℂ × ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z })
    (hG_det : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → (jacMat G p).det = 1)
    (hG_per : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2))
    (hG_real : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → p.1.im = 0 → p.2.im = 0 →
      (G p).1.im = 0 ∧ (G p).2.im = 0)
    (hG_fd : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖fderiv ℂ G p‖ ≤ M_1)
    (hG_b' : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖jacMat G p 0 1 - (m₀ : ℂ)‖ ≤ 1 / 16)
    {K : ℂ → ℂ × ℂ} {lam : ℝ}
    (hu₁ : StripHolomorphic (fun t => (K t).1 - t) r)
    (hu₂ : StripHolomorphic (fun t => (K t).2) r)
    (hK_real : IsRealOnReals (fun t => (K t).1) ∧ IsRealOnReals (fun t => (K t).2))
    (hK_in : ∀ t ∈ strip r, |(K t).1.im| ≤ (3 / 2 : ℝ) * r₀ ∧ ‖(K t).2‖ ≤ R_z / 2)
    (hK_d1 : ∀ t ∈ strip r, ‖deriv (fun z => (K z).1 - z) t‖ ≤ 1 / 16 ∧ ‖deriv (fun z => (K z).2) t‖ ≤ 1 / 16)
    (hE_bd : ∀ t ∈ strip r, ‖G (K t) - K (t + (Real.sqrt 2 : ℂ)) - (0, (lam : ℂ))‖ ≤ e)
    (hsmall : 1120 * e / δ ^ 4 ≤ min (min (r₀ / 2) (R_z / 2) / 4) (1 / 16)) :
    let ρ_G : ℝ := min (r₀ / 2) (R_z / 2)
    let C₃ : ℝ := 80000 + (8 * M_1 / ρ_G) * 1120 ^ 2
    ∃ (K_new : ℂ → ℂ × ℂ) (lam_new : ℝ),
      StripHolomorphic (fun t => (K_new t).1 - t) (r - 4 * δ) ∧
      StripHolomorphic (fun t => (K_new t).2) (r - 4 * δ) ∧
      IsRealOnReals (fun t => (K_new t).1) ∧
      IsRealOnReals (fun t => (K_new t).2) ∧
      |lam_new - lam| ≤ 4 * e ∧
      (∀ t ∈ strip (r - 3 * δ), ‖K_new t - K t‖ ≤ 1120 * e / δ ^ 4) ∧
      (∀ t ∈ strip (r - 4 * δ),
        ‖deriv (fun z => (K_new z).1 - (K z).1) t‖ ≤ 1120 * e / δ ^ 5 ∧
        ‖deriv (fun z => (K_new z).2 - (K z).2) t‖ ≤ 1120 * e / δ ^ 5) ∧
      (∀ t ∈ strip (r - 4 * δ),
        ‖G (K_new t) - K_new (t + (Real.sqrt 2 : ℂ)) - (0, (lam_new : ℂ))‖ ≤ C₃ * e ^ 2 / δ ^ 8) := by
  set α : ℂ := (Real.sqrt 2 : ℂ)
  set ρ_G : ℝ := min (r₀ / 2) (R_z / 2)
  have hρG_pos : 0 < ρ_G := lt_min (by positivity) (by positivity)
  have hδ1 : δ < 1 := by linarith
  let Ω : Set (ℂ × ℂ) := { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z }
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hK_ball : ∀ t ∈ strip r, ball (K t) ρ_G ⊆ Ω := fun t ht q hq => by
    rw [mem_ball, dist_eq_norm] at hq
    have h1 : |q.1.im - (K t).1.im| < ρ_G := (Complex.abs_im_le_norm _).trans_lt ((le_max_left _ _).trans_lt hq)
    have h2 : ‖q.2 - (K t).2‖ < ρ_G := (le_max_right _ _).trans_lt hq
    refine ⟨by have := abs_add_le (q.1.im - (K t).1.im) (K t).1.im; rw [sub_add_cancel] at this
               linarith [(hK_in t ht).1, min_le_left (r₀ / 2) (R_z / 2)],
            by have := norm_add_le (q.2 - (K t).2) (K t).2; rw [sub_add_cancel] at this
               linarith [(hK_in t ht).2, min_le_right (r₀ / 2) (R_z / 2)]⟩
  have hK_Ω : ∀ t ∈ strip r, K t ∈ Ω := fun t ht => hK_ball t ht (mem_ball_self hρG_pos)
  let u₁ : ℂ → ℂ := fun t => (K t).1 - t
  let u₂ : ℂ → ℂ := fun t => (K t).2
  let k1' : ℂ → ℂ := fun t => 1 + deriv u₁ t
  let k2' : ℂ → ℂ := fun t => deriv u₂ t
  let E : ℂ → ℂ × ℂ := fun t => G (K t) - K (t + α) - (0, (lam : ℂ))
  let g : ℂ → ℂ × ℂ := fun t => matAppC (kamFrameInv (k1' (t + α)) (k2' (t + α))) (E t)
  let b' : ℂ → ℂ := fun t => (k1' (t + α))⁻¹ * jacMat G (K t) 0 1 * (k1' t)⁻¹
  obtain ⟨dlam, η1, η2, hdlam_bd, hb'_bd, hdK1_holo, hdK2_holo, hdK1_real, hdK2_real, hη_bd, hdK_bd, hη1_eq, hη2_eq⟩ :=
    kam_newton_solve_cohom hm₀1 hm₀2 hr₀ hr₀_le hRz hM1 hδ h4δ hr_le he hG_diff hG_per hG_real hG_fd hG_b'
      hu₁ hu₂ hK_real hK_in hK_d1 hE_bd
  let dK : ℂ → ℂ × ℂ := fun t => matAppC (kamFrame (k1' t) (k2' t)) (η1 t, η2 t)
  let K_new : ℂ → ℂ × ℂ := fun t => K t + dK t
  set lam_new : ℝ := lam + dlam
  have hKnew1_holo : StripHolomorphic (fun t => (K_new t).1 - t) (r - 4 * δ) := by
    have heq : (fun t => (K_new t).1 - t) = fun t => u₁ t + (dK t).1 := by funext t; dsimp [K_new, u₁]; ring
    rw [heq]; exact (hu₁.mono (by linarith)).add (hdK1_holo.mono (by linarith))
  have hKnew2_holo : StripHolomorphic (fun t => (K_new t).2) (r - 4 * δ) :=
    (hu₂.mono (by linarith)).add (hdK2_holo.mono (by linarith))
  have hder1 := (stripHolomorphic_deriv hδ (by positivity)
    (hdK1_holo.mono (by linarith : r - 3 * δ ≤ r - 2 * δ))
    (fun t ht => (le_max_left _ _).trans (hdK_bd t (strip_mono (by linarith) ht)))).2
  have hder2 := (stripHolomorphic_deriv hδ (by positivity)
    (hdK2_holo.mono (by linarith : r - 3 * δ ≤ r - 2 * δ))
    (fun t ht => (le_max_right _ _).trans (hdK_bd t (strip_mono (by linarith) ht)))).2
  -- Quadratic error bound on `strip (r - 4 δ)`
  have hK_diff : DifferentiableOn ℂ K (strip r) :=
    ((hu₁.differentiableOn.add differentiableOn_id).congr fun t _ => by dsimp [u₁]; ring).prodMk hu₂.differentiableOn
  have hK_per : ∀ t ∈ strip r, K (t + 1) = ((K t).1 + 1, (K t).2) := fun t ht => by
    ext
    · linear_combination hu₁.periodic t ht
    · exact hu₂.periodic t ht
  have hE_holo1 : StripHolomorphic (fun t => (E t).1) r :=
    ⟨((differentiableOn_fst.comp (hG_diff.comp hK_diff (fun t ht => hK_Ω t ht)) (mapsTo_univ _ _)).sub
        (differentiableOn_fst.comp (hK_diff.comp (differentiableOn_id.add (differentiableOn_const α))
          (fun t ht => add_ofReal_mem_strip ht (Real.sqrt 2))) (mapsTo_univ _ _))).sub (differentiableOn_const 0),
     fun t ht => by
       have hadd : t + 1 + α = t + α + 1 := by ring
       dsimp [E]; rw [hK_per t ht, hG_per (K t) (hK_Ω t ht).1 (hK_Ω t ht).2, hadd,
         hK_per (t + α) (add_ofReal_mem_strip ht (Real.sqrt 2))]; ring,
     ⟨e, he, fun t ht => (le_max_left _ _).trans (hE_bd t ht)⟩⟩
  have hE_holo2 : StripHolomorphic (fun t => (E t).2) r :=
    ⟨((differentiableOn_snd.comp (hG_diff.comp hK_diff (fun t ht => hK_Ω t ht)) (mapsTo_univ _ _)).sub
        (differentiableOn_snd.comp (hK_diff.comp (differentiableOn_id.add (differentiableOn_const α))
          (fun t ht => add_ofReal_mem_strip ht (Real.sqrt 2))) (mapsTo_univ _ _))).sub (differentiableOn_const (lam : ℂ)),
     fun t ht => by
       have hadd : t + 1 + α = t + α + 1 := by ring
       dsimp [E]; rw [hK_per t ht, hG_per (K t) (hK_Ω t ht).1 (hK_Ω t ht).2, hadd,
         hK_per (t + α) (add_ofReal_mem_strip ht (Real.sqrt 2))],
     ⟨e, he, fun t ht => (le_max_right _ _).trans (hE_bd t ht)⟩⟩
  have hk1'_bds : ∀ t ∈ strip r, k1' t ≠ 0 ∧ ∀ row col : Fin 2,
      ‖kamFrame (k1' t) (k2' t) row col‖ ≤ 2 ∧ ‖kamFrameInv (k1' t) (k2' t) row col‖ ≤ 2 := fun t ht => by
    have hsub : ‖k1' t - 1‖ ≤ 1 / 16 := by simpa [k1'] using (hK_d1 t ht).1
    have hlo : 15 / 16 ≤ ‖k1' t‖ := by
      have ht1 := norm_sub_norm_le (1 : ℂ) (-(k1' t - 1))
      rw [sub_neg_eq_add, norm_one, norm_neg, show (1 : ℂ) + (k1' t - 1) = k1' t by ring] at ht1; linarith
    have hhi : ‖k1' t‖ ≤ 17 / 16 := by
      have ht1 := norm_add_le (k1' t - 1) 1; rw [sub_add_cancel, norm_one] at ht1; linarith
    have hne : k1' t ≠ 0 := by intro h0; rw [h0, norm_zero] at hlo; linarith
    have hinv : ‖(k1' t)⁻¹‖ ≤ 16 / 15 := by
      rw [norm_inv]; exact (inv_le_comm₀ (by positivity) (by positivity)).mp (by linarith)
    have hinv' : ‖k1' t‖⁻¹ ≤ 16 / 15 := by rw [← norm_inv]; exact hinv
    have hk2 := (hK_d1 t ht).2
    refine ⟨hne, fun row col => ⟨?_, ?_⟩⟩
    · fin_cases row <;> fin_cases col <;> simp [kamFrame] <;> linarith [hhi, hinv']
    · fin_cases row <;> fin_cases col <;> simp [kamFrameInv, norm_neg] <;> linarith [hhi, hinv']
  have hEnew_bd : ∀ t ∈ strip (r - 4 * δ),
      ‖G (K_new t) - K_new (t + α) - (0, (lam_new : ℂ))‖ ≤
        (80000 + (8 * M_1 / ρ_G) * 1120 ^ 2) * e ^ 2 / δ ^ 8 := by
    intro t ht4
    have ht2 : t ∈ strip (r - 2 * δ) := strip_mono (by linarith) ht4
    have ht1 : t ∈ strip (r - δ) := strip_mono (by linarith) ht4
    have htr : t ∈ strip r := strip_mono (by linarith) ht4
    have htαr : t + α ∈ strip r := add_ofReal_mem_strip htr (Real.sqrt 2)
    have hsplit_E : G (K_new t) - K_new (t + α) - (0, (lam_new : ℂ)) =
        (G (K t + dK t) - G (K t) - fderiv ℂ G (K t) (dK t)) +
          (E t + fderiv ℂ G (K t) (dK t) - dK (t + α) - (0, (dlam : ℂ))) := by
      ext <;> simp [K_new, E, lam_new] <;> ring
    rw [hsplit_E]
    have hdK_le : ‖dK t‖ ≤ 1120 * e / δ ^ 4 := hdK_bd t ht2
    have hTaylor : ‖G (K t + dK t) - G (K t) - fderiv ℂ G (K t) (dK t)‖ ≤
        (8 * M_1 / ρ_G) * 1120 ^ 2 * e ^ 2 / δ ^ 8 := by
      have hT := complex_taylor_quad_2d hρG_pos hM1.le (hdK_le.trans (hsmall.trans (min_le_left _ _)))
        (hG_diff.mono (hK_ball t htr)) (fun q hq => hG_fd q (hK_ball t htr hq).1 (hK_ball t htr hq).2)
      calc ‖G (K t + dK t) - G (K t) - fderiv ℂ G (K t) (dK t)‖
          ≤ (8 * M_1 / ρ_G) * ‖dK t‖ ^ 2 := hT
        _ ≤ (8 * M_1 / ρ_G) * (1120 * e / δ ^ 4) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdK_le 2) (by positivity)
        _ = (8 * M_1 / ρ_G) * 1120 ^ 2 * e ^ 2 / δ ^ 8 := by ring
    set M := kamFrame (k1' t) (k2' t)
    set M_p := kamFrame (k1' (t + α)) (k2' (t + α))
    set M_pinv := kamFrameInv (k1' (t + α)) (k2' (t + α))
    set A : Matrix (Fin 2) (Fin 2) ℂ := M_pinv * jacMat G (K t) * M
    set A_err : Matrix (Fin 2) (Fin 2) ℂ := A - !![1, b' t; 0, 1]
    have hk1α_ne : k1' (t + α) ≠ 0 := (hk1'_bds (t + α) htαr).1
    have hk1_ne : k1' t ≠ 0 := (hk1'_bds t htr).1
    have hlin_id : E t + fderiv ℂ G (K t) (dK t) - dK (t + α) - (0, (dlam : ℂ)) =
        matAppC M_p (matAppC A_err (η1 t, η2 t)) := by
      have h1 : matAppC M_pinv (E t + fderiv ℂ G (K t) (dK t) - dK (t + α) - (0, (dlam : ℂ))) =
          matAppC A_err (η1 t, η2 t) := by
        rw [matAppC_map_sub, matAppC_map_sub, matAppC_map_add]
        have h_fd : matAppC M_pinv (fderiv ℂ G (K t) (dK t)) = matAppC A (η1 t, η2 t) := by
          rw [← matAppC_jacMat]; dsimp [dK, A]; rw [← matAppC_mul, ← matAppC_mul, Matrix.mul_assoc]
        have h_dKα : matAppC M_pinv (dK (t + α)) = (η1 (t + α), η2 (t + α)) := by
          dsimp [dK]; rw [← matAppC_mul, kamFrameInv_mul_kamFrame hk1α_ne, matAppC_one]
        have h_dl : matAppC M_pinv (0, (dlam : ℂ)) = (0, k1' (t + α) * (dlam : ℂ)) := by
          ext <;> simp [matAppC, M_pinv, kamFrameInv]
        rw [h_fd, h_dKα, h_dl]
        have hη1_t := hη1_eq t ht2
        have hη2_t := hη2_eq t ht1
        ext
        · change (g t).1 + (matAppC A (η1 t, η2 t)).1 - η1 (t + α) - 0 =
              (A 0 0 - 1) * η1 t + (A 0 1 - b' t) * η2 t
          have : (matAppC A (η1 t, η2 t)).1 = A 0 0 * η1 t + A 0 1 * η2 t := rfl
          linear_combination this - hη1_t
        · change (g t).2 + (matAppC A (η1 t, η2 t)).2 - η2 (t + α) - k1' (t + α) * (dlam : ℂ) =
              (A 1 0 - 0) * η1 t + (A 1 1 - 1) * η2 t
          have : (matAppC A (η1 t, η2 t)).2 = A 1 0 * η1 t + A 1 1 * η2 t := rfl
          linear_combination this - hη2_t
      calc E t + fderiv ℂ G (K t) (dK t) - dK (t + α) - (0, (dlam : ℂ))
          = matAppC 1 _ := (matAppC_one _).symm
        _ = matAppC M_p (matAppC M_pinv _) := by rw [← matAppC_mul, kamFrame_mul_kamFrameInv hk1α_ne]
        _ = matAppC M_p (matAppC A_err (η1 t, η2 t)) := by rw [h1]
    have hE'_bd : ‖(deriv (fun z => (E z).1) t, deriv (fun z => (E z).2) t)‖ ≤ e / δ :=
      max_le ((stripHolomorphic_deriv hδ he hE_holo1 (fun z hz => (le_max_left _ _).trans (hE_bd z hz))).2 t ht1)
        ((stripHolomorphic_deriv hδ he hE_holo2 (fun z hz => (le_max_right _ _).trans (hE_bd z hz))).2 t ht1)
    have hE'_eq : (deriv (fun z => (E z).1) t, deriv (fun z => (E z).2) t) =
        fderiv ℂ G (K t) (k1' t, k2' t) - (k1' (t + α), k2' (t + α)) := by
      have hK_hd : ∀ z ∈ strip r, HasDerivAt K (k1' z, k2' z) z := fun z hz => by
        have h1 : HasDerivAt (fun w => (K w).1) (k1' z) z := by
          have ha := (hu₁.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds hz)).hasDerivAt.add (hasDerivAt_id z)
          have hb : HasDerivAt (fun w => (K w).1) (deriv u₁ z + 1) z :=
            ha.congr_of_eventuallyEq (Eventually.of_forall fun w => by change (K w).1 = ((K w).1 - w) + w; ring)
          exact hb.congr_deriv (by dsimp [k1']; ring)
        have h2 := (hu₂.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds hz)).hasDerivAt
        exact h1.prodMk h2
      have hGK_hd := (hG_diff.differentiableAt (hΩ_open.mem_nhds (hK_Ω t htr))).hasFDerivAt.comp t
        (hK_hd t htr).hasFDerivAt
      have hKα_hd := (hK_hd (t + α) htαr).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℂ) t).add_const α)
      have hE_hd := ((hGK_hd.sub hKα_hd).sub_const (0, (lam : ℂ)))
      have h1 := ((hasFDerivAt_fst (𝕜 := ℂ)).comp t hE_hd).hasDerivAt.deriv
      have h2 := ((hasFDerivAt_snd (𝕜 := ℂ)).comp t hE_hd).hasDerivAt.deriv
      exact Prod.ext (by simpa [E, Function.comp_def] using h1) (by simpa [E, Function.comp_def] using h2)
    have hcol0 : (A 0 0 - 1, A 1 0) = matAppC M_pinv (deriv (fun z => (E z).1) t, deriv (fun z => (E z).2) t) := by
      rw [hE'_eq, matAppC_map_sub, ← matAppC_jacMat]
      have h1 : matAppC M_pinv (matAppC (jacMat G (K t)) (k1' t, k2' t)) = (A 0 0, A 1 0) := by
        have hMe1 : matAppC M (1, 0) = (k1' t, k2' t) := by ext <;> simp [matAppC, M, kamFrame]
        rw [← hMe1, ← matAppC_mul, ← matAppC_mul]; ext <;> simp [matAppC, A]
      have h2 : matAppC M_pinv (k1' (t + α), k2' (t + α)) = (1, 0) := by
        have hMe1 : matAppC M_p (1, 0) = (k1' (t + α), k2' (t + α)) := by ext <;> simp [matAppC, M_p, kamFrame]
        rw [← hMe1, ← matAppC_mul, kamFrameInv_mul_kamFrame hk1α_ne, matAppC_one]
      rw [h1, h2]; ext <;> simp
    have hA01_eq : A 0 1 = b' t := by
      dsimp [A, M_pinv, M, kamFrameInv, kamFrame, b']
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hdetA : A.det = 1 := by
      dsimp [A]; rw [Matrix.det_mul, Matrix.det_mul, kamFrameInv_det hk1α_ne,
        hG_det (K t) (hK_Ω t htr).1 (hK_Ω t htr).2, kamFrame_det hk1_ne]; ring
    have ha_col0 : ‖A 0 0 - 1‖ ≤ 4 * e / δ ∧ ‖A 1 0‖ ≤ 4 * e / δ := by
      have hnorm : ‖(A 0 0 - 1, A 1 0)‖ ≤ 4 * e / δ := by
        rw [hcol0]
        have h1 := norm_matAppC_le (by norm_num) (fun r c => ((hk1'_bds (t + α) htαr).2 r c).2)
          (deriv (fun z => (E z).1) t, deriv (fun z => (E z).2) t)
        linarith [show 2 * 2 * (e / δ) = 4 * e / δ by ring]
      exact ⟨(le_max_left _ _).trans hnorm, (le_max_right _ _).trans hnorm⟩
    have hA00_ge : 1 / 2 ≤ ‖A 0 0‖ := by
      have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
      have h1 : 4 * e / δ ≤ 1120 * e / δ ^ 4 := by
        rw [div_le_div_iff₀ hδ (pow_pos hδ 4)]
        have : 0 ≤ e * δ := by positivity
        nlinarith [show δ ^ 4 = δ * δ ^ 3 by ring]
      have h16 := hsmall.trans (min_le_right _ _)
      have ht1 := norm_sub_norm_le (1 : ℂ) (-(A 0 0 - 1))
      rw [sub_neg_eq_add, norm_one, norm_neg, show (1 : ℂ) + (A 0 0 - 1) = A 0 0 by ring] at ht1
      linarith [ha_col0.1]
    have hA00_ne : A 0 0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hA00_ge; linarith
    have ha22 : ‖A 1 1 - 1‖ ≤ 32 * e / δ := by
      have hdet_exp : A 0 0 * A 1 1 - b' t * A 1 0 = 1 := by
        rw [← hA01_eq]; simpa [Matrix.det_fin_two] using hdetA
      have heq : A 1 1 - 1 = (b' t * A 1 0 - (A 0 0 - 1)) / A 0 0 := by
        field_simp [hA00_ne]; linear_combination hdet_exp
      rw [heq, norm_div]
      have hnum : ‖b' t * A 1 0 - (A 0 0 - 1)‖ ≤ 16 * e / δ := by
        have htri := norm_sub_le (b' t * A 1 0) (A 0 0 - 1); rw [norm_mul] at htri
        have hm := mul_le_mul (hb'_bd t htr) ha_col0.2 (norm_nonneg _) (by norm_num)
        linarith [ha_col0.1, show 3 * (4 * e / δ) + 4 * e / δ = 16 * e / δ by ring]
      calc ‖b' t * A 1 0 - (A 0 0 - 1)‖ / ‖A 0 0‖
          ≤ (16 * e / δ) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hA00_ge
        _ = 32 * e / δ := by ring
    have hAerr_ent : ∀ row col : Fin 2, ‖A_err row col‖ ≤ 32 * e / δ := fun row col => by
      have h4_32 : 4 * e / δ ≤ 32 * e / δ := by
        have : 0 ≤ e / δ := by positivity
        linarith [show 32 * e / δ = 32 * (e / δ) by ring, show 4 * e / δ = 4 * (e / δ) by ring]
      fin_cases row <;> fin_cases col <;> simp [A_err, hA01_eq]
      · exact ha_col0.1.trans h4_32
      · positivity
      · exact ha_col0.2.trans h4_32
      · exact ha22
    have hlin_bd : ‖E t + fderiv ℂ G (K t) (dK t) - dK (t + α) - (0, (dlam : ℂ))‖ ≤ 80000 * e ^ 2 / δ ^ 8 := by
      rw [hlin_id]
      have h1 := norm_matAppC_le (by norm_num) (fun r c => ((hk1'_bds (t + α) htαr).2 r c).1) (matAppC A_err (η1 t, η2 t))
      have h2 := norm_matAppC_le (by positivity) hAerr_ent (η1 t, η2 t)
      have hprod : (2 * (32 * e / δ)) * ‖(η1 t, η2 t)‖ ≤ 17920 * e ^ 2 / δ ^ 5 := by
        calc (2 * (32 * e / δ)) * ‖(η1 t, η2 t)‖ ≤ (2 * (32 * e / δ)) * (280 * e / δ ^ 4) :=
              mul_le_mul_of_nonneg_left (hη_bd t ht2) (by positivity)
          _ = 17920 * e ^ 2 / δ ^ 5 := by ring
      have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
      have hpow58 : 71680 * e ^ 2 / δ ^ 5 ≤ 80000 * e ^ 2 / δ ^ 8 := by
        rw [div_le_div_iff₀ (pow_pos hδ 5) (pow_pos hδ 8)]
        have : 0 ≤ e ^ 2 * δ ^ 5 := by positivity
        nlinarith [show δ ^ 8 = δ ^ 5 * δ ^ 3 by ring]
      change ‖matAppC (kamFrame (k1' (t + α)) (k2' (t + α))) (matAppC A_err (η1 t, η2 t))‖ ≤ 80000 * e ^ 2 / δ ^ 8
      linarith [show 2 * 2 * (17920 * e ^ 2 / δ ^ 5) = 71680 * e ^ 2 / δ ^ 5 by ring]
    have htri := norm_add_le (G (K t + dK t) - G (K t) - fderiv ℂ G (K t) (dK t))
      (E t + fderiv ℂ G (K t) (dK t) - dK (t + α) - (0, (dlam : ℂ)))
    have hsum_eq : (8 * M_1 / ρ_G) * 1120 ^ 2 * e ^ 2 / δ ^ 8 + 80000 * e ^ 2 / δ ^ 8 =
        (80000 + (8 * M_1 / ρ_G) * 1120 ^ 2) * e ^ 2 / δ ^ 8 := by ring
    linarith
  refine ⟨K_new, lam_new, hKnew1_holo, hKnew2_holo,
    fun x => by change ((K (x : ℂ)).1 + (dK (x : ℂ)).1).im = 0; rw [Complex.add_im, hK_real.1 x, hdK1_real x, add_zero],
    fun x => by change ((K (x : ℂ)).2 + (dK (x : ℂ)).2).im = 0; rw [Complex.add_im, hK_real.2 x, hdK2_real x, add_zero],
    by simpa [lam_new] using hdlam_bd,
    fun t ht => by simpa [K_new] using hdK_bd t (strip_mono (by linarith) ht),
    fun t ht => ⟨?_, ?_⟩, hEnew_bd⟩
  · have h1 := hder1 t (by simpa [show r - 3 * δ - δ = r - 4 * δ by ring] using ht)
    have heq : (fun z => (K_new z).1 - (K z).1) = fun z => (dK z).1 := by funext z; dsimp [K_new]; ring
    rw [heq]; calc ‖deriv (fun z => (dK z).1) t‖ ≤ (1120 * e / δ ^ 4) / δ := h1
      _ = 1120 * e / δ ^ 5 := by ring
  · have h2 := hder2 t (by simpa [show r - 3 * δ - δ = r - 4 * δ by ring] using ht)
    have heq : (fun z => (K_new z).2 - (K z).2) = fun z => (dK z).2 := by funext z; dsimp [K_new]; ring
    rw [heq]; calc ‖deriv (fun z => (dK z).2) t‖ ≤ (1120 * e / δ ^ 4) / δ := h2
      _ = 1120 * e / δ ^ 5 := by ring

end SmallParameterStandardMap.ReturnGeom.R02
