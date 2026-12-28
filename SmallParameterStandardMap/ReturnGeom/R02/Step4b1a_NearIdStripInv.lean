module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b3b_UniformFrameBounds

@[expose] public section

/-!
# `R02` Stage 4b1a: Cauchy Bounds and Global Near-Identity Strip Inverse

Builds on `Step4a2b3b_UniformFrameBounds` (and `holo_inv_2d` from `Step2c2c1`) to prove:
1. `norm_fderiv_le_two_mul_jacMat`: operator norm bound from the 2×2 complex `jacMat`.
2. `jacMat_cauchy_bound_ball`: Cauchy derivative estimate on a complex `l∞`-closed ball.
3. `holo_near_id_inv_strip`: global holomorphic inverse, injectivity, realness, 1-periodicity,
   and Cauchy derivative bounds for any near-identity `det = 1` map on a complex strip.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

lemma norm_fderiv_le_two_mul_jacMat {F : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ r c : Fin 2, ‖jacMat F p r c‖ ≤ M) :
    ‖fderiv ℂ F p‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv_eq : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have hL : fderiv ℂ F p v = v.1 • fderiv ℂ F p (1, 0) + v.2 • fderiv ℂ F p (0, 1) := by
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, map_smul]
  rw [hL, Prod.norm_def]
  have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  refine max_le ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have h1 := norm_add_le (v.1 * (fderiv ℂ F p (1, 0)).1) (v.2 * (fderiv ℂ F p (0, 1)).1)
    rw [norm_mul, norm_mul] at h1
    have h00 : ‖(fderiv ℂ F p (1, 0)).1‖ ≤ M := hJ 0 0
    have h01 : ‖(fderiv ℂ F p (0, 1)).1‖ ≤ M := hJ 0 1
    have hm1 : ‖v.1‖ * ‖(fderiv ℂ F p (1, 0)).1‖ ≤ ‖v‖ * M := mul_le_mul hv1 h00 (norm_nonneg _) (norm_nonneg _)
    have hm2 : ‖v.2‖ * ‖(fderiv ℂ F p (0, 1)).1‖ ≤ ‖v‖ * M := mul_le_mul hv2 h01 (norm_nonneg _) (norm_nonneg _)
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have h1 := norm_add_le (v.1 * (fderiv ℂ F p (1, 0)).2) (v.2 * (fderiv ℂ F p (0, 1)).2)
    rw [norm_mul, norm_mul] at h1
    have h10 : ‖(fderiv ℂ F p (1, 0)).2‖ ≤ M := hJ 1 0
    have h11 : ‖(fderiv ℂ F p (0, 1)).2‖ ≤ M := hJ 1 1
    have hm1 : ‖v.1‖ * ‖(fderiv ℂ F p (1, 0)).2‖ ≤ ‖v‖ * M := mul_le_mul hv1 h10 (norm_nonneg _) (norm_nonneg _)
    have hm2 : ‖v.2‖ * ‖(fderiv ℂ F p (0, 1)).2‖ ≤ ‖v‖ * M := mul_le_mul hv2 h11 (norm_nonneg _) (norm_nonneg _)
    linarith

lemma jacMat_cauchy_bound_ball {F : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} {r M : ℝ} (hr : 0 < r)
    (hdiff : ∀ q ∈ closedBall p r, DifferentiableAt ℂ F q)
    (hbd : ∀ q ∈ closedBall p r, ‖F q‖ ≤ M) :
    ∀ row col : Fin 2, ‖jacMat F p row col‖ ≤ M / r := by
  have hFp := hdiff p (mem_closedBall_self hr.le)
  intro row col
  fin_cases col
  · dsimp only
    let g : ℂ → ℂ := fun z => if row = 0 then (F (z, p.2)).1 else (F (z, p.2)).2
    have hder : deriv g p.1 = jacMat F p row 0 := by
      have hinj : HasFDerivAt (fun z : ℂ => (z, p.2))
          ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) p.1 :=
        (hasFDerivAt_id (𝕜 := ℂ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have hcomp := hFp.hasFDerivAt.comp p.1 hinj
      fin_cases row
      · have hfd := (hasFDerivAt_fst (𝕜 := ℂ)).comp p.1 hcomp
        simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
      · have hfd := (hasFDerivAt_snd (𝕜 := ℂ)).comp p.1 hcomp
        simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
    change ‖jacMat F p row 0‖ ≤ M / r
    rw [← hder]
    refine norm_deriv_le_of_closedBall (fun z hz => ?_) hr Subset.rfl (fun z hz => ?_)
    · have hdz := hdiff (z, p.2) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
      have hcomp := hdz.comp z ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const p.2))
      fin_cases row
      · exact (differentiableAt_fst.comp z hcomp).differentiableWithinAt
      · exact (differentiableAt_snd.comp z hcomp).differentiableWithinAt
    · have hqz := hbd (z, p.2) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
      fin_cases row
      · exact (le_max_left _ _).trans hqz
      · exact (le_max_right _ _).trans hqz
  · dsimp only
    let g : ℂ → ℂ := fun z => if row = 0 then (F (p.1, z)).1 else (F (p.1, z)).2
    have hder : deriv g p.2 = jacMat F p row 1 := by
      have hinj : HasFDerivAt (fun z : ℂ => (p.1, z))
          ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p.2)
      have hcomp := hFp.hasFDerivAt.comp p.2 hinj
      fin_cases row
      · have hfd := (hasFDerivAt_fst (𝕜 := ℂ)).comp p.2 hcomp
        simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
      · have hfd := (hasFDerivAt_snd (𝕜 := ℂ)).comp p.2 hcomp
        simpa [g, jacMat, Function.comp_def] using hfd.hasDerivAt.deriv
    change ‖jacMat F p row 1‖ ≤ M / r
    rw [← hder]
    refine norm_deriv_le_of_closedBall (fun z hz => ?_) hr Subset.rfl (fun z hz => ?_)
    · have hdz := hdiff (p.1, z) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
      have hcomp := hdz.comp z ((differentiableAt_const p.1).prodMk (differentiableAt_id (𝕜 := ℂ)))
      fin_cases row
      · exact (differentiableAt_fst.comp z hcomp).differentiableWithinAt
      · exact (differentiableAt_snd.comp z hcomp).differentiableWithinAt
    · have hqz := hbd (p.1, z) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
      fin_cases row
      · exact (le_max_left _ _).trans hqz
      · exact (le_max_right _ _).trans hqz

private lemma norm_h_mul_le_add {h : ℝ} (hh0 : 0 < h) (a b : ℂ) :
    ‖(h : ℂ) * a‖ ≤ ‖(h : ℂ) * b‖ + h * ‖a - b‖ := by
  have h1 := norm_add_le ((h : ℂ) * b) ((h : ℂ) * (a - b))
  rw [← mul_add, add_sub_cancel] at h1
  have h2 : ‖(h : ℂ) * (a - b)‖ = h * ‖a - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
  linarith

/-- Global holomorphic inverse on a complex strip `{ |Im u| ≤ L, ‖h v‖ ≤ B_s }` for any `det = 1`
near-identity map `F` on `{ |Im u| < L + 2, ‖h v‖ < B_s + 2 }` with `‖F - id‖ < δ ≤ 1 / 32`. -/
theorem holo_near_id_inv_strip {h L B_s δ : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hδ0 : 0 < δ) (hδ32 : δ ≤ 1 / 32)
    {F : ℂ × ℂ → ℂ × ℂ}
    (hdiff : ∀ p : ℂ × ℂ, |p.1.im| < L + 2 → ‖(h : ℂ) * p.2‖ < B_s + 2 →
      DifferentiableAt ℂ F p ∧ (jacMat F p).det = 1 ∧ ‖F p - p‖ < δ)
    (hper : ∀ p : ℂ × ℂ, |p.1.im| < L + 2 → ‖(h : ℂ) * p.2‖ < B_s + 2 →
      F (p.1 + 1, p.2) = ((F p).1 + 1, (F p).2))
    (hreal : ∀ p : ℂ × ℂ, |p.1.im| < L + 2 → ‖(h : ℂ) * p.2‖ < B_s + 2 →
      p.1.im = 0 → p.2.im = 0 → (F p).1.im = 0 ∧ (F p).2.im = 0) :
    let Ω_in : Set (ℂ × ℂ) := { p | |p.1.im| ≤ L + 1 / 2 ∧ ‖(h : ℂ) * p.2‖ ≤ B_s + 1 / 2 }
    (∀ p ∈ Ω_in, ∀ r c : Fin 2, ‖jacMat (fun z => F z - z) p r c‖ ≤ 2 * δ) ∧
    InjOn F Ω_in ∧
    ∃ F_inv : ℂ × ℂ → ℂ × ℂ,
      (∀ q ∈ Ω_in, ‖F_inv q - q‖ ≤ 2 * δ ∧ F (F_inv q) = q ∧
        |((F_inv q).1).im| < L + 1 ∧ ‖(h : ℂ) * (F_inv q).2‖ < B_s + 1) ∧
      (∀ p : ℂ × ℂ, |p.1.im| ≤ L → ‖(h : ℂ) * p.2‖ ≤ B_s → F p ∈ Ω_in ∧ F_inv (F p) = p) ∧
      (∀ q : ℂ × ℂ, |q.1.im| ≤ L → ‖(h : ℂ) * q.2‖ ≤ B_s →
        DifferentiableAt ℂ F_inv q ∧ jacMat F (F_inv q) * jacMat F_inv q = 1 ∧
        (jacMat F_inv q).det = 1 ∧
        (∀ r c : Fin 2, ‖jacMat F_inv q r c‖ ≤ 2)) ∧
      (∀ q ∈ Ω_in, q.1.im = 0 → q.2.im = 0 → (F_inv q).1.im = 0 ∧ (F_inv q).2.im = 0) ∧
      (∀ q ∈ Ω_in, F_inv (q.1 + 1, q.2) = ((F_inv q).1 + 1, (F_inv q).2)) := by
  let Ω_in : Set (ℂ × ℂ) := { p | |p.1.im| ≤ L + 1 / 2 ∧ ‖(h : ℂ) * p.2‖ ≤ B_s + 1 / 2 }
  let Ω_mid : Set (ℂ × ℂ) := { p | |p.1.im| ≤ L + 1 ∧ ‖(h : ℂ) * p.2‖ ≤ B_s + 1 }
  have hcb_big : ∀ p ∈ Ω_mid, ∀ q ∈ closedBall p (1 / 2),
      |q.1.im| < L + 2 ∧ ‖(h : ℂ) * q.2‖ < B_s + 2 := fun p hp q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq
    have h1 : |q.1.im - p.1.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hq)
    have h2 : ‖q.2 - p.2‖ ≤ 1 / 2 := (le_max_right _ _).trans hq
    refine ⟨by have := abs_add_le (q.1.im - p.1.im) p.1.im; rw [sub_add_cancel] at this; linarith [hp.1], ?_⟩
    have ht := norm_h_mul_le_add hh0 q.2 p.2
    nlinarith [hp.2, hh0, hh1, h2]
  have hJ_mid : ∀ p ∈ Ω_mid, ∀ r c : Fin 2, ‖jacMat (fun z => F z - z) p r c‖ ≤ 2 * δ := fun p hp r c => by
    have hc := jacMat_cauchy_bound_ball (F := fun z => F z - z) (p := p) (r := 1 / 2) (M := δ)
      (by norm_num)
      (fun q hq => ((hdiff q (hcb_big p hp q hq).1 (hcb_big p hp q hq).2).1).sub differentiableAt_id)
      (fun q hq => (hdiff q (hcb_big p hp q hq).1 (hcb_big p hp q hq).2).2.2.le) r c
    linarith [show δ / (1 / 2 : ℝ) = 2 * δ by ring]
  have hfd_mid : ∀ p ∈ Ω_mid, ‖fderiv ℂ F p - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 4 * δ := fun p hp => by
    have hdF : DifferentiableAt ℂ F p := (hdiff p (by linarith [hp.1]) (by linarith [hp.2])).1
    have hsub : fderiv ℂ (fun z => F z - z) p = fderiv ℂ F p - ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
      (hdF.hasFDerivAt.sub (hasFDerivAt_id p)).fderiv
    rw [← hsub]
    have h1 := norm_fderiv_le_two_mul_jacMat (F := fun z => F z - z) (p := p) (M := 2 * δ) (by positivity) (hJ_mid p hp)
    linarith
  have hloc_inv : ∀ q₀ ∈ Ω_in, ∃ G : ℂ × ℂ → ℂ × ℂ,
      (∀ w ∈ closedBall (0 : ℂ × ℂ) (1 / 8), G w ∈ closedBall (0 : ℂ × ℂ) (1 / 4) ∧
        ‖G w‖ ≤ 2 * ‖w‖ ∧ F (q₀ + G w) - F q₀ = w) ∧
      (∀ z ∈ closedBall (0 : ℂ × ℂ) (1 / 16), G (F (q₀ + z) - F q₀) = z) ∧
      DifferentiableOn ℂ G (ball (0 : ℂ × ℂ) (1 / 8)) ∧
      (∀ w ∈ ball (0 : ℂ × ℂ) (1 / 8), jacMat F (q₀ + G w) * jacMat G w = 1) ∧
      (q₀.1.im = 0 → q₀.2.im = 0 → ∀ x y : ℝ, |x| ≤ 1 / 8 → |y| ≤ 1 / 8 →
        (G (x, y)).1.im = 0 ∧ (G (x, y)).2.im = 0) := fun q₀ hq₀ => by
    let Floc : ℂ × ℂ → ℂ × ℂ := fun ζ => F (q₀ + ζ) - F q₀
    have hsub_mid : ∀ ζ ∈ ball (0 : ℂ × ℂ) (1 / 2), q₀ + ζ ∈ Ω_mid := fun ζ hζ => by
      rw [mem_ball_zero_iff] at hζ
      have h1 : |ζ.1.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hζ.le)
      have h2 : ‖ζ.2‖ ≤ 1 / 2 := (le_max_right _ _).trans hζ.le
      refine ⟨by rw [Prod.fst_add, Complex.add_im]; linarith [abs_add_le q₀.1.im ζ.1.im, hq₀.1], ?_⟩
      have ht := norm_h_mul_le_add hh0 (q₀.2 + ζ.2) q₀.2
      rw [add_sub_cancel_left] at ht
      rw [Prod.snd_add]
      nlinarith [hq₀.2, hh0, hh1, h2]
    have hFloc_diff : DifferentiableOn ℂ Floc (ball (0 : ℂ × ℂ) (1 / 2)) := fun ζ hζ => by
      have hm := hsub_mid ζ hζ
      exact (((hdiff (q₀ + ζ) (by linarith [hm.1]) (by linarith [hm.2])).1.comp ζ
        ((differentiableAt_const q₀).add differentiableAt_id)).sub (differentiableAt_const _)).differentiableWithinAt
    have hFloc_fd : ∀ ζ ∈ ball (0 : ℂ × ℂ) (1 / 2), fderiv ℂ Floc ζ = fderiv ℂ F (q₀ + ζ) := fun ζ hζ => by
      have hm := hsub_mid ζ hζ
      have hdF := (hdiff (q₀ + ζ) (by linarith [hm.1]) (by linarith [hm.2])).1
      have h1 : HasFDerivAt Floc (fderiv ℂ F (q₀ + ζ)) ζ := by
        have hcomp := hdF.hasFDerivAt.comp ζ ((hasFDerivAt_const q₀ ζ).add (hasFDerivAt_id ζ))
        simpa [Floc] using hcomp.sub_const (F q₀)
      exact h1.fderiv
    have hFloc0 : Floc (0, 0) = (0, 0) := by
      dsimp [Floc]; rw [show q₀ + ((0 : ℂ), (0 : ℂ)) = q₀ by ext <;> simp, sub_self]; rfl
    obtain ⟨G, hG1, hG2, _, hG4, hG5, _, hG7⟩ := holo_inv_2d (R := 1 / 2) (by norm_num) hFloc_diff hFloc0
      (fun ζ hζ => by rw [hFloc_fd ζ hζ]; exact (hfd_mid _ (hsub_mid ζ hζ)).trans (by linarith))
    have h18 : (1 / 2 : ℝ) / 4 = 1 / 8 := by norm_num
    have h14 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    have h116 : (1 / 2 : ℝ) / 8 = 1 / 16 := by norm_num
    rw [h18, h14] at hG1; rw [h116] at hG2; rw [h18] at hG4 hG5 hG7
    refine ⟨G, hG1, hG2, hG4, fun w hw => ?_, fun him1 him2 => hG7 (fun x y hx hy => ?_)⟩
    · have hGw_b : G w ∈ ball (0 : ℂ × ℂ) (1 / 2) :=
        closedBall_subset_ball (by norm_num) (hG1 w (ball_subset_closedBall hw)).1
      have hJeq : jacMat Floc (G w) = jacMat F (q₀ + G w) := by
        ext r c; unfold jacMat; rw [hFloc_fd (G w) hGw_b]
      rw [← hJeq]; exact hG5 w hw
    · have hζ_b : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) (1 / 2) := by
        rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt hx hy
      have hm := hsub_mid ((x : ℂ), (y : ℂ)) hζ_b
      have hr1 := hreal (q₀ + ((x : ℂ), (y : ℂ))) (by linarith [hm.1]) (by linarith [hm.2])
        (by simp [him1]) (by simp [him2])
      have hr0 := hreal q₀ (by linarith [hq₀.1]) (by linarith [hq₀.2]) him1 him2
      exact ⟨by dsimp [Floc]; rw [hr1.1, hr0.1, sub_self],
        by dsimp [Floc]; rw [hr1.2, hr0.2, sub_self]⟩
  have hF_inj_mid : InjOn F Ω_mid := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hconv : Convex ℝ Ω_mid := by
      intro a ha b hb s t hs ht hst
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have htri := abs_add_le (s * a.1.im) (t * b.1.im)
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at htri
        have h1 := mul_le_mul_of_nonneg_left (show |a.1.im| ≤ L + 1 from ha.1) hs
        have h2 := mul_le_mul_of_nonneg_left (show |b.1.im| ≤ L + 1 from hb.1) ht
        linarith [show s * (L + 1) + t * (L + 1) = L + 1 by rw [← add_mul, hst, one_mul]]
      · simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
        rw [show (h : ℂ) * ((s : ℂ) * a.2 + (t : ℂ) * b.2) =
            (s : ℂ) * ((h : ℂ) * a.2) + (t : ℂ) * ((h : ℂ) * b.2) by ring]
        have htri := norm_add_le ((s : ℂ) * ((h : ℂ) * a.2)) ((t : ℂ) * ((h : ℂ) * b.2))
        have hns : ‖(s : ℂ) * ((h : ℂ) * a.2)‖ = s * ‖(h : ℂ) * a.2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
        have hnt : ‖(t : ℂ) * ((h : ℂ) * b.2)‖ = t * ‖(h : ℂ) * b.2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
        rw [hns, hnt] at htri
        have h1 := mul_le_mul_of_nonneg_left (show ‖(h : ℂ) * a.2‖ ≤ B_s + 1 from ha.2) hs
        have h2 := mul_le_mul_of_nonneg_left (show ‖(h : ℂ) * b.2‖ ≤ B_s + 1 from hb.2) ht
        linarith [show s * (B_s + 1) + t * (B_s + 1) = B_s + 1 by rw [← add_mul, hst, one_mul]]
    have hH_lip : ‖(F p₂ - p₂) - (F p₁ - p₁)‖ ≤ (4 * δ) * ‖p₂ - p₁‖ := by
      have hfd_R : ∀ z ∈ Ω_mid, DifferentiableAt ℝ (fun w => F w - w) z ∧ ‖fderiv ℝ (fun w => F w - w) z‖ ≤ 4 * δ := fun z hz => by
        have hdC : DifferentiableAt ℂ (fun w => F w - w) z :=
          (hdiff z (by linarith [hz.1]) (by linarith [hz.2])).1.sub differentiableAt_id
        have hfdR := hdC.hasFDerivAt.restrictScalars ℝ
        refine ⟨hfdR.differentiableAt, ?_⟩
        rw [hfdR.fderiv]
        have hle : ‖(fderiv ℂ (fun w => F w - w) z).restrictScalars ℝ‖ ≤ ‖fderiv ℂ (fun w => F w - w) z‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
            (fderiv ℂ (fun w => F w - w) z).le_opNorm v
        have hsub : fderiv ℂ (fun w => F w - w) z = fderiv ℂ F z - ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
          ((hdiff z (by linarith [hz.1]) (by linarith [hz.2])).1.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
        exact hle.trans (by rw [hsub]; exact hfd_mid z hz)
      exact hconv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hfd_R z hz).1)
        (fun z hz => (hfd_R z hz).2) hp₁ hp₂
    have hrew : (F p₂ - p₂) - (F p₁ - p₁) = p₁ - p₂ := by rw [heq]; abel
    rw [hrew, norm_sub_rev p₂ p₁] at hH_lip
    have h0 : ‖p₁ - p₂‖ = 0 := by nlinarith [norm_nonneg (p₁ - p₂), hδ32]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hin_sub_mid : Ω_in ⊆ Ω_mid := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  let F_inv : ℂ × ℂ → ℂ × ℂ := fun q =>
    if hq : q ∈ Ω_in then q + (hloc_inv q hq).choose (q - F q) else q
  have hFinv_spec : ∀ q (hq : q ∈ Ω_in),
      ‖F_inv q - q‖ ≤ 2 * δ ∧ F (F_inv q) = q ∧
      |((F_inv q).1).im| < L + 1 ∧ ‖(h : ℂ) * (F_inv q).2‖ < B_s + 1 := by
    intro q hq
    have hG := (hloc_inv q hq).choose_spec
    have hq_dist : ‖q - F q‖ < δ := by rw [norm_sub_rev]; exact (hdiff q (by linarith [hq.1]) (by linarith [hq.2])).2.2
    have hq_cb : q - F q ∈ closedBall (0 : ℂ × ℂ) (1 / 8) :=
      mem_closedBall_zero_iff.mpr (hq_dist.le.trans (by linarith))
    have h1 := hG.1 (q - F q) hq_cb
    have hval : F_inv q = q + (hloc_inv q hq).choose (q - F q) := dite_eq_left hq
    have hnorm : ‖F_inv q - q‖ ≤ 2 * δ := by rw [hval, add_sub_cancel_left]; linarith [h1.2.1, hq_dist]
    have hFeq : F (F_inv q) = q := by rw [hval]; exact sub_left_inj.mp h1.2.2
    have him : |((F_inv q).1).im| < L + 1 := by
      have hsub : |((F_inv q).1).im - q.1.im| ≤ 2 * δ := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hnorm)
      have := abs_add_le (((F_inv q).1).im - q.1.im) q.1.im; rw [sub_add_cancel] at this; linarith [hq.1, hδ32]
    have hhw : ‖(h : ℂ) * (F_inv q).2‖ < B_s + 1 := by
      have hsub : ‖(F_inv q).2 - q.2‖ ≤ 2 * δ := (le_max_right _ _).trans hnorm
      have ht := norm_h_mul_le_add hh0 (F_inv q).2 q.2
      nlinarith [hq.2, hh0, hh1, hδ32, hsub]
    exact ⟨hnorm, hFeq, him, hhw⟩
  refine ⟨fun p hp => hJ_mid p (hin_sub_mid hp), hF_inj_mid.mono hin_sub_mid, F_inv, hFinv_spec, ?_, ?_, ?_, ?_⟩
  · intro p hp1 hp2
    have hFp_dist : ‖F p - p‖ < δ := (hdiff p (by linarith) (by linarith)).2.2
    have hFp_in : F p ∈ Ω_in := by
      refine ⟨?_, ?_⟩
      · have hsub : |(F p).1.im - p.1.im| ≤ δ := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hFp_dist.le)
        have := abs_add_le ((F p).1.im - p.1.im) p.1.im; rw [sub_add_cancel] at this; linarith [hδ32]
      · have hsub : ‖(F p).2 - p.2‖ ≤ δ := (le_max_right _ _).trans hFp_dist.le
        have ht := norm_h_mul_le_add hh0 (F p).2 p.2
        nlinarith [hh0, hh1, hδ32, hsub]
    have hsp := hFinv_spec (F p) hFp_in
    refine ⟨hFp_in, hF_inj_mid ⟨hsp.2.2.1.le, hsp.2.2.2.le⟩ ⟨by linarith, by linarith⟩ hsp.2.1⟩
  · intro q hq1 hq2
    have hq_in : q ∈ Ω_in := ⟨by linarith, by linarith⟩
    obtain ⟨G, hG1, _, hG4, hG5, _⟩ := hloc_inv q hq_in
    have hq_dist : ‖q - F q‖ < δ := by rw [norm_sub_rev]; exact (hdiff q (by linarith) (by linarith)).2.2
    have hev : F_inv =ᶠ[𝓝 q] fun z => q + G (z - F q) := by
      filter_upwards [Metric.ball_mem_nhds q (by norm_num : (0 : ℝ) < 1 / 16)] with z hz
      rw [mem_ball, dist_eq_norm] at hz
      have hz_in : z ∈ Ω_in := by
        refine ⟨?_, ?_⟩
        · have hsub : |z.1.im - q.1.im| ≤ 1 / 16 := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hz.le)
          have := abs_add_le (z.1.im - q.1.im) q.1.im; rw [sub_add_cancel] at this; linarith
        · have hsub : ‖z.2 - q.2‖ ≤ 1 / 16 := (le_max_right _ _).trans hz.le
          have ht := norm_h_mul_le_add hh0 z.2 q.2
          nlinarith [hh0, hh1, hsub]
      have hzw_cb : z - F q ∈ closedBall (0 : ℂ × ℂ) (1 / 8) := by
        rw [mem_closedBall_zero_iff]
        have ht := norm_add_le (z - q) (q - F q); rw [sub_add_sub_cancel] at ht; linarith [hδ32]
      have hGz := hG1 (z - F q) hzw_cb
      have hGz_mid : q + G (z - F q) ∈ Ω_mid := by
        have hgn : ‖G (z - F q)‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hGz.1
        refine ⟨?_, ?_⟩
        · have h1 : |(G (z - F q)).1.im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hgn)
          rw [Prod.fst_add, Complex.add_im]; linarith [abs_add_le q.1.im (G (z - F q)).1.im]
        · have h1 : ‖(G (z - F q)).2‖ ≤ 1 / 4 := (le_max_right _ _).trans hgn
          have ht := norm_h_mul_le_add hh0 (q.2 + (G (z - F q)).2) q.2
          rw [add_sub_cancel_left] at ht
          rw [Prod.snd_add]
          nlinarith [hh0, hh1, h1]
      have hFz_eq : F (q + G (z - F q)) = z := sub_left_inj.mp hGz.2.2
      have hspz := hFinv_spec z hz_in
      exact hF_inj_mid ⟨hspz.2.2.1.le, hspz.2.2.2.le⟩ hGz_mid (hspz.2.1.trans hFz_eq.symm)
    have hq_w_b : q - F q ∈ ball (0 : ℂ × ℂ) (1 / 8) := mem_ball_zero_iff.mpr (hq_dist.trans_le (by linarith))
    have hG_diff_q : DifferentiableAt ℂ (fun z => q + G (z - F q)) q :=
      (differentiableAt_const q).add ((hG4.differentiableAt (isOpen_ball.mem_nhds hq_w_b)).comp q
        (differentiableAt_id.sub (differentiableAt_const _)))
    have hFinv_diff : DifferentiableAt ℂ F_inv q := hG_diff_q.congr_of_eventuallyEq hev
    have hFinv_q_eq : F_inv q = q + G (q - F q) := hev.self_of_nhds
    have hJ_eq : jacMat F_inv q = jacMat G (q - F q) := by
      have hfd1 : fderiv ℂ F_inv q = fderiv ℂ (fun z => q + G (z - F q)) q := hev.fderiv_eq
      have hfd2 : HasFDerivAt (fun z => q + G (z - F q)) (fderiv ℂ G (q - F q)) q := by
        have h1 := (hG4.differentiableAt (isOpen_ball.mem_nhds hq_w_b)).hasFDerivAt.comp q
          ((hasFDerivAt_id q).sub_const (F q))
        simpa using h1.const_add q
      ext r c; unfold jacMat; rw [hfd1, hfd2.fderiv]
    have hmul1 : jacMat F (F_inv q) * jacMat F_inv q = 1 := by
      rw [hFinv_q_eq, hJ_eq]; exact hG5 (q - F q) hq_w_b
    have hsp := hFinv_spec q hq_in
    have hdetF : (jacMat F (F_inv q)).det = 1 :=
      (hdiff (F_inv q) (by linarith [hsp.2.2.1]) (by linarith [hsp.2.2.2])).2.1
    have hdetInv : (jacMat F_inv q).det = 1 := by
      have h1 := congrArg Matrix.det hmul1
      rw [Matrix.det_mul, hdetF, one_mul, Matrix.det_one] at h1; exact h1
    have hInv_ent : ∀ r c : Fin 2, ‖jacMat F_inv q r c‖ ≤ 2 := by
      have hJ_adj : jacMat F_inv q = Matrix.adjugate (jacMat F (F_inv q)) := by
        have h1 : Matrix.adjugate (jacMat F (F_inv q)) * jacMat F (F_inv q) = 1 := by
          rw [Matrix.adjugate_mul, hdetF, one_smul]
        calc jacMat F_inv q = 1 * jacMat F_inv q := (Matrix.one_mul _).symm
          _ = (Matrix.adjugate (jacMat F (F_inv q)) * jacMat F (F_inv q)) * jacMat F_inv q := by rw [h1]
          _ = Matrix.adjugate (jacMat F (F_inv q)) * (jacMat F (F_inv q) * jacMat F_inv q) := Matrix.mul_assoc _ _ _
          _ = Matrix.adjugate (jacMat F (F_inv q)) := by rw [hmul1, Matrix.mul_one]
      have hF_ent : ∀ r c : Fin 2, ‖jacMat F (F_inv q) r c‖ ≤ 2 := fun r c => by
        have hsub := hJ_mid (F_inv q) ⟨hsp.2.2.1.le, hsp.2.2.2.le⟩ r c
        have hdF := (hdiff (F_inv q) (by linarith [hsp.2.2.1]) (by linarith [hsp.2.2.2])).1
        have hfd_sub : fderiv ℂ (fun z => F z - z) (F_inv q) = fderiv ℂ F (F_inv q) - ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
          (hdF.hasFDerivAt.sub (hasFDerivAt_id _)).fderiv
        have hJ_id : jacMat (fun z => F z - z) (F_inv q) r c = jacMat F (F_inv q) r c - (1 : Matrix (Fin 2) (Fin 2) ℂ) r c := by
          unfold jacMat; rw [hfd_sub]; fin_cases r <;> fin_cases c <;> simp
        rw [hJ_id] at hsub
        have h1_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 1 := by fin_cases r <;> fin_cases c <;> simp
        have ht := norm_add_le (jacMat F (F_inv q) r c - (1 : Matrix (Fin 2) (Fin 2) ℂ) r c) ((1 : Matrix (Fin 2) (Fin 2) ℂ) r c)
        rw [sub_add_cancel] at ht; linarith [hδ32]
      intro r c; rw [hJ_adj, Matrix.adjugate_fin_two]
      fin_cases r <;> fin_cases c <;> simp [norm_neg, hF_ent]
    exact ⟨hFinv_diff, hmul1, hdetInv, hInv_ent⟩
  · intro q hq him1 him2
    have hG := (hloc_inv q hq).choose_spec
    have hrq := hreal q (by linarith [hq.1]) (by linarith [hq.2]) him1 him2
    have hq_dist : ‖q - F q‖ < δ := by rw [norm_sub_rev]; exact (hdiff q (by linarith [hq.1]) (by linarith [hq.2])).2.2
    have h1 : |(q - F q).1.re| ≤ 1 / 8 := ((Complex.abs_re_le_norm _).trans ((le_max_left _ _).trans hq_dist.le)).trans (by linarith)
    have h2 : |(q - F q).2.re| ≤ 1 / 8 := ((Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hq_dist.le)).trans (by linarith)
    have hq_eq : q - F q = (((q - F q).1.re : ℂ), ((q - F q).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl (by simp [him1, hrq.1])) (Complex.ext rfl (by simp [him2, hrq.2]))
    have hGr := hG.2.2.2.2 him1 him2 (q - F q).1.re (q - F q).2.re h1 h2
    have hval : F_inv q = q + (hloc_inv q hq).choose (q - F q) := dite_eq_left hq
    rw [hval, hq_eq]
    exact ⟨by rw [Prod.fst_add, Complex.add_im, hGr.1, add_zero]; exact him1,
      by rw [Prod.snd_add, Complex.add_im, hGr.2, add_zero]; exact him2⟩
  · intro q hq
    have hq1_in : (q.1 + 1, q.2) ∈ Ω_in := by
      refine ⟨?_, hq.2⟩; simpa using hq.1
    have hsp := hFinv_spec q hq
    have hsp1 := hFinv_spec (q.1 + 1, q.2) hq1_in
    have hF1 : F ((F_inv q).1 + 1, (F_inv q).2) = (q.1 + 1, q.2) := by
      rw [hper (F_inv q) (by linarith [hsp.2.2.1]) (by linarith [hsp.2.2.2]), hsp.2.1]
    exact hF_inj_mid ⟨hsp1.2.2.1.le, hsp1.2.2.2.le⟩ ⟨by simpa using hsp.2.2.1.le, hsp.2.2.2.le⟩
      (hsp1.2.1.trans hF1.symm)

end SmallParameterStandardMap.ReturnGeom.R02
