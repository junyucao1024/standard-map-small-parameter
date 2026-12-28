module

public import SmallParameterStandardMap.Splitting.R01.Step6c2b1b_SampledEq10Bounds

@[expose] public section

/-!
# `R01` Stage 7a1: Real Frozen-Periodic Derivative Bounds and `(L_Y B)_n` Expansion

Establishes the real-axis `C^2` bounds for `bFrozen K q r = 1 + ∂_q v^c_r(q)`, the differentiated
frozen-row identity (`R01` L211–212), and the uniform expansion (`R01` L214–219)
```
(L_Y B)_n = -a^2 * (2 / cosh(a n)^2 - 1) + (θ_{n-1} - θ_{n+1}) + O(a^{7/3}),
```
with `B_n = 1 + O(a^{2/3})` and `θ_n = O(a^{5/3})`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric
open scoped Topology

noncomputable def vFrozenR (K : ℝ) (q : ℝ) (r : ZMod 3) : ℝ :=
  (vFrozen K (q : ℂ) r).re

noncomputable def bFrozen (K : ℝ) (q : ℝ) (r : ZMod 3) : ℝ :=
  1 + (deriv (fun z => vFrozen K z r) (q : ℂ)).re

noncomputable def bFrozen' (K : ℝ) (q : ℝ) (r : ZMod 3) : ℝ :=
  (deriv (deriv (fun w => vFrozen K w r)) (q : ℂ)).re

noncomputable def wProfile (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (x : ℝ) : ℝ :=
  (fStrip a (x : ℂ) + (uSol (r01KernelPack eps heps) a).1 (x : ℂ)).re

noncomputable def wProfile' (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (x : ℝ) : ℝ :=
  (phiStrip a (x : ℂ) + (uSol (r01KernelPack eps heps) a).2.1 (x : ℂ)).re

noncomputable def Bseq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  bFrozen (2 * a ^ ((2 : ℝ) / 3)) (wProfile eps heps a n) (epsMod3 eps * (n : ZMod 3))

noncomputable def thetaSeq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  wProfile' eps heps a n * bFrozen' (2 * a ^ ((2 : ℝ) / 3)) (wProfile eps heps a n) (epsMod3 eps * (n : ZMod 3))

noncomputable def LYOp (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  -Δseq u n - (2 * a ^ ((2 : ℝ) / 3)) * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * u n

/-! ## 1. Elementary real MVT & 1st-order Taylor remainder helpers -/

private lemma real_lipschitz_of_deriv_bound {f f' : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hb : ∀ x : ℝ, |f' x| ≤ M) (x y : ℝ) :
    |f x - f y| ≤ M * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Set.univ)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => by simpa [Real.norm_eq_abs] using hb t)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma real_taylor1_of_deriv_lip {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hlip : ∀ x y : ℝ, |f' x - f' y| ≤ M * |x - y|)
    (x y : ℝ) : |f x - f y - f' y * (x - y)| ≤ M * (x - y) ^ 2 := by
  let g : ℝ → ℝ := fun t => f t - f y - f' y * (t - y)
  have hgd : ∀ t : ℝ, HasDerivAt g (f' t - f' y) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => f' y * (s - y)) (f' y) t := by
      simpa using ((hasDerivAt_id t).sub_const y).const_mul (f' y)
    exact ((hd t).sub_const (f y)).sub hlin
  let s : Set ℝ := Icc (min x y) (max x y)
  have hgb : ∀ t ∈ s, ‖f' t - f' y‖ ≤ M * |x - y| := fun t ht => by
    rw [Real.norm_eq_abs]
    have hty : |t - y| ≤ |x - y| := by
      rw [abs_le]
      rcases le_total x y with hxy | hyx
      · have h1 : x ≤ t := by simpa [s, min_eq_left hxy] using ht.1
        have h2 : t ≤ y := by simpa [s, max_eq_right hxy] using ht.2
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; constructor <;> linarith
      · have h1 : y ≤ t := by simpa [s, min_eq_right hyx] using ht.1
        have h2 : t ≤ x := by simpa [s, max_eq_left hyx] using ht.2
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; constructor <;> linarith
    exact (hlip t y).trans (mul_le_mul_of_nonneg_left hty hM)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun t => f' t - f' y) (s := s)
    (fun t _ => (hgd t).hasDerivWithinAt) hgb (convex_Icc _ _)
    ⟨min_le_right x y, le_max_right x y⟩ ⟨min_le_left x y, le_max_left x y⟩
  have hgy : g y = 0 := by dsimp [g]; ring
  rw [hgy, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h
  exact h

private lemma real_deriv_im_zero' {f : ℂ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ)) (him : ∀ u : ℝ, (f (u : ℂ)).im = 0) :
    (deriv f (x : ℂ)).im = 0 := by
  have hd : HasDerivAt (fun u : ℝ => (f (u : ℂ)).im) ((deriv f (x : ℂ)).im) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.hasDerivAt.comp_ofReal)
  have hz : HasDerivAt (fun u : ℝ => (f (u : ℂ)).im) 0 x := by
    have : (fun u : ℝ => (f (u : ℂ)).im) = fun _ => (0 : ℝ) := funext him
    rw [this]; exact hasDerivAt_const x (0 : ℝ)
  exact hd.unique hz

/-! ## 2. Real-axis `C^2` bounds and differentiated frozen-row equation -/

theorem bFrozen_real_deriv_and_row_eq :
    ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ {K : ℝ}, |K| ≤ 1 / 64 → ∀ (r : ZMod 3),
      (∀ q : ℝ, |bFrozen K q r - 1| ≤ 64 * |K|) ∧
      (∀ q : ℝ, |bFrozen' K q r| ≤ 256 * |K|) ∧
      (∀ q₁ q₂ : ℝ, |bFrozen K q₁ r - bFrozen K q₂ r - bFrozen' K q₂ r * (q₁ - q₂)| ≤ 2048 * |K| * (q₁ - q₂) ^ 2) ∧
      (∀ q₁ q₂ : ℝ, |bFrozen' K q₁ r - bFrozen' K q₂ r| ≤ 2048 * |K| * |q₁ - q₂|) ∧
      (∀ q : ℝ,
        |-K * Real.cos ((r.val : ℝ) * ω + q + vFrozenR K q r) * bFrozen K q r -
          (bFrozen K q (r + 1) - 2 * bFrozen K q r + bFrozen K q (r - 1)) -
          (-(K ^ 3 / 8) * Real.cos (3 * q))| ≤ C_d * |K| ^ 5) := by
  obtain ⟨C_d, hCd_nn, hvf_all⟩ := vFrozen_differentiableOn_and_deriv_bounds
  refine ⟨C_d, hCd_nn, fun {K} hK => ?_⟩
  obtain ⟨hv_diff, hv_d_all⟩ := hvf_all hK
  obtain ⟨hv_real, -, -, -, -⟩ := vFrozen_symmetries hK
  let U : Set ℂ := {q : ℂ | |q.im| < 1}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hv_d1_diff : ∀ s : ZMod 3, DifferentiableOn ℂ (deriv (fun z => vFrozen K z s)) U :=
    fun s => (hv_diff s).deriv hU_open
  have hv_d2_diff : ∀ s : ZMod 3, DifferentiableOn ℂ (deriv (deriv (fun z => vFrozen K z s))) U :=
    fun s => (hv_d1_diff s).deriv hU_open
  have hcauchy_r : ∀ {g : ℂ → ℂ} {q : ℂ} {ρ δ M : ℝ}, 0 < ρ → 0 < δ → ρ + δ < 1 →
      |q.im| ≤ δ → DifferentiableOn ℂ g U → (∀ z : ℂ, |z.im| ≤ δ + ρ → ‖g z‖ ≤ M) →
      ‖deriv g q‖ ≤ M / ρ := by
    intro g q ρ δ M hρ hδ hlt hq hg hM
    have hsub : closedBall q ρ ⊆ U := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      have him : |(z - q).im| ≤ ρ := (Complex.abs_im_le_norm _).trans hz
      have hzim : |z.im| ≤ δ + ρ := by
        have := abs_add_le (z - q).im q.im; rw [show (z - q).im + q.im = z.im by simp] at this; linarith
      exact lt_of_le_of_lt hzim (by linarith)
    rw [← Complex.cderiv_eq_deriv hU_open hg hρ hsub]
    refine Complex.norm_cderiv_le hρ fun z hz => hM z ?_
    have hz' : dist z q ≤ ρ := sphere_subset_closedBall hz
    rw [dist_eq_norm] at hz'
    have him : |(z - q).im| ≤ ρ := (Complex.abs_im_le_norm _).trans hz'
    have := abs_add_le (z - q).im q.im; rw [show (z - q).im + q.im = z.im by simp] at this; linarith
  have hd2_bd : ∀ (s : ZMod 3) (q : ℂ), |q.im| ≤ 1 / 4 →
      ‖deriv (deriv (fun z => vFrozen K z s)) q‖ ≤ 256 * |K| := fun s q hq => by
    have h := hcauchy_r (g := deriv (fun z => vFrozen K z s)) (ρ := 1 / 4) (δ := 1 / 4) (M := 64 * |K|)
      (by norm_num) (by norm_num) (by norm_num) hq (hv_d1_diff s) fun z hz =>
        (hv_d_all (by linarith : |z.im| ≤ 1 / 2)).1 s
    linarith
  have hd3_bd : ∀ (s : ZMod 3) (q : ℝ),
      ‖deriv (deriv (deriv (fun z => vFrozen K z s))) (q : ℂ)‖ ≤ 2048 * |K| := fun s q => by
    have h := hcauchy_r (g := deriv (deriv (fun z => vFrozen K z s))) (q := (q : ℂ)) (ρ := 1 / 8) (δ := 1 / 8) (M := 256 * |K|)
      (by norm_num) (by norm_num) (by norm_num) (by simp) (hv_d2_diff s) fun z hz =>
        hd2_bd s z (by linarith)
    linarith
  have hd1_im0 : ∀ (s : ZMod 3) (x : ℝ), (deriv (fun z => vFrozen K z s) (x : ℂ)).im = 0 := fun s x =>
    real_deriv_im_zero' ((hv_diff s).differentiableAt (hU_open.mem_nhds (by simp [U]))) (fun u => hv_real u s)
  have hd2_im0 : ∀ (s : ZMod 3) (x : ℝ), (deriv (deriv (fun z => vFrozen K z s)) (x : ℂ)).im = 0 := fun s x =>
    real_deriv_im_zero' ((hv_d1_diff s).differentiableAt (hU_open.mem_nhds (by simp [U]))) (hd1_im0 s)
  have hb_hd : ∀ (s : ZMod 3) (x : ℝ), HasDerivAt (fun t : ℝ => bFrozen K t s) (bFrozen' K x s) x := fun s x => by
    have hxU : (x : ℂ) ∈ U := by simp [U]
    have h1 := ((hv_d1_diff s).differentiableAt (hU_open.mem_nhds hxU)).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (deriv (fun z => vFrozen K z s) (t : ℂ)).re) (bFrozen' K x s) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    simpa [bFrozen] using h2.const_add (1 : ℝ)
  have hb'_hd : ∀ (s : ZMod 3) (x : ℝ),
      HasDerivAt (fun t : ℝ => bFrozen' K t s) ((deriv (deriv (deriv (fun z => vFrozen K z s))) (x : ℂ)).re) x := fun s x => by
    have hxU : (x : ℂ) ∈ U := by simp [U]
    have h1 := ((hv_d2_diff s).differentiableAt (hU_open.mem_nhds hxU)).hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  intro r
  have hb'_lip : ∀ q₁ q₂ : ℝ, |bFrozen' K q₁ r - bFrozen' K q₂ r| ≤ 2048 * |K| * |q₁ - q₂| :=
    real_lipschitz_of_deriv_bound (by positivity) (hb'_hd r) fun x =>
      (Complex.abs_re_le_norm _).trans (hd3_bd r x)
  refine ⟨fun q => ?_, fun q => ?_, real_taylor1_of_deriv_lip (by positivity) (hb_hd r) hb'_lip, hb'_lip, fun q => ?_⟩
  · have h := (hv_d_all (by simp : |(q : ℂ).im| ≤ 1 / 2)).1 r
    have hsub : bFrozen K q r - 1 = (deriv (fun z => vFrozen K z r) (q : ℂ)).re := by unfold bFrozen; ring
    rw [hsub]; exact (Complex.abs_re_le_norm _).trans h
  · exact (Complex.abs_re_le_norm _).trans (hd2_bd r (q : ℂ) (by simp))
  · -- Differentiated frozen-row identity at `q ∈ ℝ`
    have hqU : (q : ℂ) ∈ U := by simp [U]
    have hrow_eq : ∀ z ∈ U,
        frozenForce K z (vFrozen K z) r - (vFrozen K z (r + 1) - 2 * vFrozen K z r + vFrozen K z (r - 1)) =
          avg3 (frozenForce K z (vFrozen K z)) := fun z hz => by
      have hz1 : |z.im| ≤ 1 := le_of_lt hz
      have hfix := congrFun (vFrozen_spec hK hz1).2 r
      have havg := avg3_vFrozen hK hz1
      have hsum3_all : ∀ s : ZMod 3, vFrozen K z (s + 1) + vFrozen K z s + vFrozen K z (s - 1) = 0 := by
        have h0 : vFrozen K z 0 + vFrozen K z 1 + vFrozen K z 2 = 0 := by
          dsimp [avg3] at havg; linear_combination (3 : ℂ) * havg
        refine zmod3_cases _ ?_ ?_ ?_ <;>
          (simp only [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide,
            show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide,
            show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide]; linear_combination h0)
      have hsum3 := hsum3_all r
      dsimp [frozenStep, projP] at hfix
      linear_combination -(3 : ℂ) * hfix - hsum3
    have hd_v : ∀ s : ZMod 3, HasDerivAt (fun z => vFrozen K z s) (deriv (fun z => vFrozen K z s) (q : ℂ)) (q : ℂ) :=
      fun s => ((hv_diff s).differentiableAt (hU_open.mem_nhds hqU)).hasDerivAt
    have hd_lhs : HasDerivAt
        (fun z => frozenForce K z (vFrozen K z) r - (vFrozen K z (r + 1) - 2 * vFrozen K z r + vFrozen K z (r - 1)))
        (-(K : ℂ) * Complex.cos (phase3 r (q : ℂ) + vFrozen K (q : ℂ) r) * (1 + deriv (fun z => vFrozen K z r) (q : ℂ)) -
          (deriv (fun z => vFrozen K z (r + 1)) (q : ℂ) - 2 * deriv (fun z => vFrozen K z r) (q : ℂ) +
            deriv (fun z => vFrozen K z (r - 1)) (q : ℂ))) (q : ℂ) := by
      have harg : HasDerivAt (fun z => phase3 r z + vFrozen K z r) (1 + deriv (fun z => vFrozen K z r) (q : ℂ)) (q : ℂ) := by
        unfold phase3; exact ((hasDerivAt_id (q : ℂ)).const_add _).add (hd_v r)
      have hnf : HasDerivAt (fun z => frozenForce K z (vFrozen K z) r)
          (-(K : ℂ) * Complex.cos (phase3 r (q : ℂ) + vFrozen K (q : ℂ) r) * (1 + deriv (fun z => vFrozen K z r) (q : ℂ))) (q : ℂ) := by
        unfold frozenForce; exact ((harg.csin).const_mul (-(K : ℂ))).congr_deriv (by ring)
      exact hnf.sub (((hd_v (r + 1)).sub ((hd_v r).const_mul 2)).add (hd_v (r - 1)))
    have hd_eq : deriv (fun z => avg3 (frozenForce K z (vFrozen K z))) (q : ℂ) =
        -(K : ℂ) * Complex.cos (phase3 r (q : ℂ) + vFrozen K (q : ℂ) r) * (1 + deriv (fun z => vFrozen K z r) (q : ℂ)) -
          (deriv (fun z => vFrozen K z (r + 1)) (q : ℂ) - 2 * deriv (fun z => vFrozen K z r) (q : ℂ) +
            deriv (fun z => vFrozen K z (r - 1)) (q : ℂ)) := by
      have hev : (fun z => avg3 (frozenForce K z (vFrozen K z))) =ᶠ[𝓝 (q : ℂ)]
          (fun z => frozenForce K z (vFrozen K z) r - (vFrozen K z (r + 1) - 2 * vFrozen K z r + vFrozen K z (r - 1))) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun z hz => (hrow_eq z hz).symm
      exact (hd_lhs.congr_of_eventuallyEq hev).deriv
    have hmean_bd := (hv_d_all (by simp : |(q : ℂ).im| ≤ 1 / 2)).2.2
    rw [hd_eq] at hmean_bd
    have hvr_c : vFrozen K (q : ℂ) r = (vFrozenR K q r : ℂ) := by
      apply Complex.ext <;> simp [vFrozenR, hv_real q r]
    have hdv_c : ∀ s : ZMod 3, deriv (fun z => vFrozen K z s) (q : ℂ) = ((bFrozen K q s - 1 : ℝ) : ℂ) := fun s => by
      apply Complex.ext <;> simp [bFrozen, hd1_im0 s q]
    have hre_id : (-(K : ℂ) * Complex.cos (phase3 r (q : ℂ) + vFrozen K (q : ℂ) r) *
          (1 + deriv (fun z => vFrozen K z r) (q : ℂ)) -
          (deriv (fun z => vFrozen K z (r + 1)) (q : ℂ) - 2 * deriv (fun z => vFrozen K z r) (q : ℂ) +
            deriv (fun z => vFrozen K z (r - 1)) (q : ℂ)) -
          (-(K : ℂ) ^ 3 / 8) * Complex.cos (3 * (q : ℂ))).re =
        -K * Real.cos ((r.val : ℝ) * ω + q + vFrozenR K q r) * bFrozen K q r -
          (bFrozen K q (r + 1) - 2 * bFrozen K q r + bFrozen K q (r - 1)) -
          (-(K ^ 3 / 8) * Real.cos (3 * q)) := by
      rw [hvr_c, hdv_c r, hdv_c (r + 1), hdv_c (r - 1)]
      have hph_r : phase3 r (q : ℂ) + (vFrozenR K q r : ℂ) = (((r.val : ℝ) * ω + q + vFrozenR K q r : ℝ) : ℂ) := by
        unfold phase3 omega3 ω; push_cast; ring
      rw [hph_r, ← Complex.ofReal_cos, show (3 : ℂ) * (q : ℂ) = ((3 * q : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos]
      norm_cast; ring
    rw [← hre_id]; exact (Complex.abs_re_le_norm _).trans hmean_bd

/-! ## 3. Uniform `(L_Y B)_n` expansion (`R01` L214–219) -/

theorem LYOp_Bseq_approx {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_B C_B : ℝ, 0 < a_B ∧ 1 ≤ C_B ∧ ∀ {a : ℝ}, 0 < a → a ≤ a_B → ∀ n : ℤ,
      |Bseq eps heps a n - 1| ≤ 128 * a ^ ((2 : ℝ) / 3) ∧
      |thetaSeq eps heps a n| ≤ C_B * a ^ ((5 : ℝ) / 3) ∧
      |LYOp eps heps a (Bseq eps heps a) n -
        (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) +
          (thetaSeq eps heps a (n - 1) - thetaSeq eps heps a (n + 1)))| ≤
        C_B * a ^ ((7 : ℝ) / 3) := by
  let P := r01KernelPack eps heps
  obtain ⟨C_d, hCd_nn, hbf_all⟩ := bFrozen_real_deriv_and_row_eq
  obtain ⟨b_u, R_u, hbu1024, hRu1, hsmall_u, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_vf, C_vf, hbvf1024, hCvf1, hvf_all⟩ := vSol_sub_vFrozen_real_bound P
  let b : ℝ := max b_u b_vf + 1
  have hb_u : b_u ≤ b := le_trans (le_max_left _ _) (by linarith)
  have hb_vf : b_vf ≤ b := le_trans (le_max_right _ _) (by linarith)
  have hb1024 : 1024 ≤ b := le_trans hbu1024 hb_u
  have hb1 : 1 ≤ b := by linarith
  have hsmall_b : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb_u (by norm_num)) (by linarith)).trans hsmall_u
  let a_B : ℝ := 1 / (2 * b)
  have haB_pos : 0 < a_B := by dsimp [a_B]; positivity
  let C_w1 : ℝ := 2 / 3 + R_u
  let C_w2 : ℝ := 2 / 3 + R_u
  let C_θ : ℝ := 512 * C_w1
  let C_B : ℝ := max 1 (max C_θ (4 * C_vf + 32 * C_d + 3 * R_u + 16384 * C_w1 ^ 2 + 2048 * C_w2))
  refine ⟨a_B, C_B, haB_pos, le_max_left _ _, fun {a} ha0 ha_le => ?_⟩
  have hab : a * b ≤ 1 / 2 := by
    have : a ≤ 1 / (2 * b) := ha_le
    rw [le_div_iff₀ (by positivity : 0 < 2 * b)] at this; linarith
  obtain ⟨ha1, hK64⟩ := a_rpow_small_of_b_ge_1024 ha0 hb1024 hab
  have ha_le1 : a ≤ 1 := ha1
  set K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hK_abs : |K| = K := abs_of_nonneg hK_nn
  have hK_le1 : K ≤ 1 := by linarith
  obtain ⟨hU_ball, _, _, _, _, hU_real, hU_deriv⟩ := hu_all ha0 hb_u hab
  have hreal_mem : ∀ x : ℝ, (x : ℂ) ∈ openStripS a b := fun x => by
    rw [mem_openStripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1
  have hreal_smem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b := fun x => (openStripS_props ha0 hab).2.2.2.2 (hreal_mem x)
  have hrpow_x : ∀ (x : ℝ) (d : ℝ), (rhoS a (x : ℂ)) ^ (-d) = a ^ d := fun x d => by
    rw [rhoS_ofReal ha0 x, one_div, Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv]
  -- Derivatives and bounds of `wProfile` and `wProfile'` on `ℝ`
  have hw_hd : ∀ x : ℝ, HasDerivAt (wProfile eps heps a) (wProfile' eps heps a x) x := fun x => by
    unfold wProfile wProfile'
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hU_deriv (x : ℂ) (hreal_mem x)).1.comp_ofReal)
  have hw'_hd : ∀ x : ℝ, HasDerivAt (wProfile' eps heps a)
      ((-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (x : ℂ)) + (uSol P a).2.2 (x : ℂ)).re) x := fun x => by
    unfold wProfile'
    have hphi := (hasDerivAt_phiStrip (a := a) (t := (x : ℂ)) (by simp [Real.pi_pos])).1
    have hu := (hU_ball.2.2.2.1 (x : ℂ) (hreal_mem x)).2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hphi.add hu).comp_ofReal)
  have hw1_bd : ∀ x : ℝ, |wProfile' eps heps a x| ≤ C_w1 * a := fun x => by
    have hphi : |(phiStrip a (x : ℂ)).re| ≤ 2 * a / 3 := by
      rw [phiStrip_ofReal, Complex.ofReal_re, abs_div, abs_of_pos (by positivity : 0 < 2 * a / 3),
        abs_of_pos (Real.cosh_pos _)]
      exact div_le_self (by positivity) (Real.one_le_cosh _)
    have hu1 : |((uSol P a).2.1 (x : ℂ)).re| ≤ R_u * a ^ ((7 : ℝ) / 3) := by
      have h := (hU_ball.2.2.2.2 (x : ℂ) (hreal_smem x)).2.1
      rw [show -(7 : ℝ) / 3 = -((7 : ℝ) / 3) by ring, hrpow_x] at h
      exact (Complex.abs_re_le_norm _).trans ((h.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity))).trans_eq (mul_one _))
    have ha73 : a ^ ((7 : ℝ) / 3) ≤ a := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num : (1 : ℝ) ≤ 7 / 3)
    have hre : wProfile' eps heps a x = (phiStrip a (x : ℂ)).re + ((uSol P a).2.1 (x : ℂ)).re := rfl
    rw [hre]
    calc |(phiStrip a (x : ℂ)).re + ((uSol P a).2.1 (x : ℂ)).re|
        ≤ |(phiStrip a (x : ℂ)).re| + |((uSol P a).2.1 (x : ℂ)).re| := abs_add_le _ _
      _ ≤ 2 * a / 3 + R_u * a := by nlinarith [hRu1]
      _ = C_w1 * a := by dsimp [C_w1]; ring
  have hw2_bd : ∀ x : ℝ,
      |((-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (x : ℂ)) + (uSol P a).2.2 (x : ℂ)).re)| ≤ C_w2 * a ^ 2 := fun x => by
    have hfs : |(-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (x : ℂ))).re| ≤ a ^ 2 / 3 := by
      have him0 : (fStrip a (x : ℂ)).im = 0 := by rw [fStrip_ofReal]; exact Complex.ofReal_im _
      have hf_eq : fStrip a (x : ℂ) = (((fStrip a (x : ℂ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him0]
      rw [hf_eq, show (3 : ℂ) * (((fStrip a (x : ℂ)).re : ℝ) : ℂ) = ((3 * (fStrip a (x : ℂ)).re : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 3)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hu2 : |((uSol P a).2.2 (x : ℂ)).re| ≤ R_u * a ^ ((10 : ℝ) / 3) := by
      have h := (hU_ball.2.2.2.2 (x : ℂ) (hreal_smem x)).2.2
      rw [show -(10 : ℝ) / 3 = -((10 : ℝ) / 3) by ring, hrpow_x] at h
      exact (Complex.abs_re_le_norm _).trans ((h.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity))).trans_eq (mul_one _))
    have ha10 : a ^ ((10 : ℝ) / 3) ≤ a ^ 2 := by
      simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num : (2 : ℝ) ≤ 10 / 3)
    have hre : (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (x : ℂ)) + (uSol P a).2.2 (x : ℂ)).re =
        (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (x : ℂ))).re + ((uSol P a).2.2 (x : ℂ)).re := rfl
    rw [hre]
    calc _ ≤ a ^ 2 / 3 + R_u * a ^ 2 := (abs_add_le _ _).trans (by nlinarith [hRu1])
      _ ≤ C_w2 * a ^ 2 := by dsimp [C_w2]; nlinarith [sq_nonneg a]
  have hw_lip : ∀ x y : ℝ, |wProfile eps heps a x - wProfile eps heps a y| ≤ C_w1 * a * |x - y| :=
    real_lipschitz_of_deriv_bound (by dsimp [C_w1]; positivity) hw_hd hw1_bd
  have hw'_lip : ∀ x y : ℝ, |wProfile' eps heps a x - wProfile' eps heps a y| ≤ C_w2 * a ^ 2 * |x - y| :=
    real_lipschitz_of_deriv_bound (by dsimp [C_w2]; positivity) hw'_hd hw2_bd
  have hw_t1 : ∀ x y : ℝ, |wProfile eps heps a x - wProfile eps heps a y - wProfile' eps heps a y * (x - y)| ≤
      C_w2 * a ^ 2 * (x - y) ^ 2 :=
    real_taylor1_of_deriv_lip (by dsimp [C_w2]; positivity) hw_hd hw'_lip
  have hK_a2 : K * a ^ 2 ≤ 2 * a ^ ((7 : ℝ) / 3) := by
    have h1 : a ^ ((2 : ℝ) / 3) * a ^ 2 = a ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
    have h2 : a ^ ((8 : ℝ) / 3) ≤ a ^ ((7 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
    dsimp [K]; rw [mul_assoc, h1]; linarith
  have ha10_7 : a ^ ((10 : ℝ) / 3) ≤ a ^ ((7 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
  have hK5_eq : |K| ^ 5 = 32 * a ^ ((10 : ℝ) / 3) := by
    rw [hK_abs]; dsimp [K]
    rw [mul_pow, ← Real.rpow_natCast (a ^ ((2 : ℝ) / 3)) 5, ← Real.rpow_mul ha0.le]; norm_num
  have hK3_eq : K ^ 3 / 8 = a ^ 2 := by
    dsimp [K]; rw [mul_pow, ← Real.rpow_natCast (a ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul ha0.le]; norm_num
  intro n
  let r : ZMod 3 := epsMod3 eps * (n : ZMod 3)
  let r_p : ZMod 3 := epsMod3 eps * ((n + 1 : ℤ) : ZMod 3)
  let r_m : ZMod 3 := epsMod3 eps * ((n - 1 : ℤ) : ZMod 3)
  have hrp_eq : r_p = r + epsMod3 eps := by dsimp [r_p, r]; push_cast; ring
  have hrm_eq : r_m = r - epsMod3 eps := by dsimp [r_m, r]; push_cast; ring
  have hcyc_eq : bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r +
      bFrozen K (wProfile eps heps a n) r_m =
      bFrozen K (wProfile eps heps a n) (r + 1) - 2 * bFrozen K (wProfile eps heps a n) r +
      bFrozen K (wProfile eps heps a n) (r - 1) := by
    rw [hrp_eq, hrm_eq]; rcases heps with rfl | rfl
    · simp [epsMod3]
    · simp only [epsMod3, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      rw [show r + -1 = r - 1 by ring, show r - -1 = r + 1 by ring]; ring
  have hB_bd : |Bseq eps heps a n - 1| ≤ 128 * a ^ ((2 : ℝ) / 3) := by
    have h := (hbf_all hK64 r).1 (wProfile eps heps a n)
    rw [hK_abs] at h; dsimp [Bseq, K] at h ⊢; linarith
  have hθ_bd : |thetaSeq eps heps a n| ≤ C_B * a ^ ((5 : ℝ) / 3) := by
    have h1 := hw1_bd n
    have h2 := (hbf_all hK64 r).2.1 (wProfile eps heps a n); rw [hK_abs] at h2
    have ha53 : a * a ^ ((2 : ℝ) / 3) = a ^ ((5 : ℝ) / 3) := by
      rw [show a * a ^ ((2 : ℝ) / 3) = a ^ (1 : ℝ) * a ^ ((2 : ℝ) / 3) by rw [Real.rpow_one],
        ← Real.rpow_add ha0]; norm_num
    have hle : |thetaSeq eps heps a n| ≤ C_θ * a ^ ((5 : ℝ) / 3) := by
      unfold thetaSeq; rw [abs_mul]
      calc _ ≤ (C_w1 * a) * (256 * K) := mul_le_mul h1 h2 (abs_nonneg _) (by dsimp [C_w1]; positivity)
        _ = (512 * C_w1) * (a * a ^ ((2 : ℝ) / 3)) := by dsimp [K]; ring
        _ = C_θ * a ^ ((5 : ℝ) / 3) := by rw [ha53]
    exact hle.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg ha0.le _))
  refine ⟨hB_bd, hθ_bd, ?_⟩
  -- 1. Potential difference: `-K cos(eps n ω + Y_n) B_n` vs `-K cos(r ω + w_n + v^c_r(w_n)) B_n`
  have hpot_err : |-K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Bseq eps heps a n -
      (-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n)| ≤
      4 * C_vf * a ^ ((7 : ℝ) / 3) := by
    rw [← (phase3_eps_mod_sin_cos heps n (Yseq eps heps a n)).2]
    have hnc : ((n : ℝ) : ℂ) = (n : ℂ) := Complex.ofReal_intCast n
    have hY_eq : Yseq eps heps a n = wProfile eps heps a n + (vSol P a (uSol P a) (n : ℂ) r).re := by
      unfold Yseq ySol wProfile; dsimp [P, r]
    have hB_le2 : |Bseq eps heps a n| ≤ 2 := by
      have ha23 : a ^ ((2 : ℝ) / 3) ≤ 1 / 128 := by dsimp [K] at hK64; rw [hK_abs] at hK64; linarith
      have := abs_sub_abs_le_abs_sub (Bseq eps heps a n) 1; rw [abs_one] at this; linarith
    have hvf := hvf_all ha0 hb_vf hab (by linarith) hsmall_b hU_ball (fun x => (hU_real x).1) (n : ℝ) r
    rw [hnc] at hvf
    have hwf_eq : (wProfile eps heps a n : ℂ) = fStrip a (n : ℂ) + (uSol P a).1 (n : ℂ) := by
      have hf_im : (fStrip a (n : ℂ)).im = 0 := by rw [← hnc, fStrip_ofReal]; exact Complex.ofReal_im _
      have hu_im : ((uSol P a).1 (n : ℂ)).im = 0 := by rw [← hnc]; exact (hU_real n).1
      apply Complex.ext
      · unfold wProfile; dsimp [P]
      · rw [Complex.ofReal_im, Complex.add_im, hf_im, hu_im, add_zero]
    have hdiff_v : |(vSol P a (uSol P a) (n : ℂ) r).re - vFrozenR K (wProfile eps heps a n) r| ≤
        C_vf * a ^ ((5 : ℝ) / 3) := by
      unfold vFrozenR; rw [hwf_eq]
      exact (Complex.abs_re_le_norm (vSol P a (uSol P a) (n : ℂ) r - vFrozen K (fStrip a (n : ℂ) + (uSol P a).1 (n : ℂ)) r)).trans hvf
    have hcos_lip : |Real.cos ((r.val : ℝ) * ω + Yseq eps heps a n) -
        Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r)| ≤
        C_vf * a ^ ((5 : ℝ) / 3) := by
      calc _ ≤ |((r.val : ℝ) * ω + Yseq eps heps a n) -
            ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r)| := Real.abs_cos_sub_cos_le _ _
        _ = |(vSol P a (uSol P a) (n : ℂ) r).re - vFrozenR K (wProfile eps heps a n) r| := by rw [hY_eq]; congr 1; ring
        _ ≤ C_vf * a ^ ((5 : ℝ) / 3) := hdiff_v
    have hfac : -K * Real.cos ((r.val : ℝ) * ω + Yseq eps heps a n) * Bseq eps heps a n -
        (-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n) =
        (-K * Bseq eps heps a n) * (Real.cos ((r.val : ℝ) * ω + Yseq eps heps a n) -
          Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_neg, hK_abs]
    have ha73 : a ^ ((2 : ℝ) / 3) * a ^ ((5 : ℝ) / 3) = a ^ ((7 : ℝ) / 3) := by
      rw [← Real.rpow_add ha0]; norm_num
    calc K * |Bseq eps heps a n| * |Real.cos _ - Real.cos _|
        ≤ (K * 2) * (C_vf * a ^ ((5 : ℝ) / 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB_le2 hK_nn) hcos_lip (abs_nonneg _) (by positivity)
      _ = 4 * C_vf * (a ^ ((2 : ℝ) / 3) * a ^ ((5 : ℝ) / 3)) := by dsimp [K]; ring
      _ = 4 * C_vf * a ^ ((7 : ℝ) / 3) := by rw [ha73]
  -- 2. Frozen-row identity + replacing `w(n)` by `f(n)` in `-a^2 cos(3 q)`
  have hrow_err : |-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
      (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
      (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1))| ≤ (32 * C_d + 3 * R_u) * a ^ ((7 : ℝ) / 3) := by
    have h1 := (hbf_all hK64 r).2.2.2.2 (wProfile eps heps a n)
    rw [hK5_eq, hK3_eq, ← hcyc_eq] at h1
    have hnc : ((n : ℝ) : ℂ) = (n : ℂ) := Complex.ofReal_intCast n
    have hcos_f : Real.cos (3 * (fStrip a (n : ℂ)).re) = 2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1 := by
      have him0 : (fStrip a (n : ℂ)).im = 0 := by rw [← hnc, fStrip_ofReal]; exact Complex.ofReal_im _
      have hf_eq : fStrip a (n : ℂ) = (((fStrip a (n : ℂ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him0]
      have hcs := (cos_sin_three_fStrip (a := a) (t := (n : ℂ)) (by simp [Real.pi_pos])).1
      have hre := congrArg Complex.re hcs
      rw [hf_eq, show (3 : ℂ) * (((fStrip a (n : ℂ)).re : ℝ) : ℂ) = ((3 * (fStrip a (n : ℂ)).re : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Complex.ofReal_re, show (a : ℂ) * (n : ℂ) = ((a * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cosh, ← Complex.ofReal_pow,
        show (2 : ℂ) / ((Real.cosh (a * (n : ℝ)) ^ 2 : ℝ) : ℂ) - 1 =
          ((2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at hre
      exact hre
    have hwf_err : |-a ^ 2 * Real.cos (3 * wProfile eps heps a n) - (-a ^ 2 * Real.cos (3 * (fStrip a (n : ℂ)).re))| ≤
        3 * R_u * a ^ ((7 : ℝ) / 3) := by
      have hu0 : |wProfile eps heps a n - (fStrip a (n : ℂ)).re| ≤ R_u * a ^ ((4 : ℝ) / 3) := by
        have hsub : wProfile eps heps a n - (fStrip a (n : ℂ)).re = ((uSol P a).1 (n : ℂ)).re := by
          unfold wProfile; dsimp [P]; ring
        rw [hsub]
        have h := (hU_ball.2.2.2.2 ((n : ℝ) : ℂ) (hreal_smem n)).1
        rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, hrpow_x, hnc] at h
        exact (Complex.abs_re_le_norm _).trans ((h.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity))).trans_eq (mul_one _))
      rw [show -a ^ 2 * Real.cos (3 * wProfile eps heps a n) - (-a ^ 2 * Real.cos (3 * (fStrip a (n : ℂ)).re)) =
          -(a ^ 2) * (Real.cos (3 * wProfile eps heps a n) - Real.cos (3 * (fStrip a (n : ℂ)).re)) by ring,
        abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a)]
      have hc3 : |Real.cos (3 * wProfile eps heps a n) - Real.cos (3 * (fStrip a (n : ℂ)).re)| ≤ 3 * R_u * a ^ ((4 : ℝ) / 3) :=
        (Real.abs_cos_sub_cos_le _ _).trans (by
          rw [show 3 * wProfile eps heps a n - 3 * (fStrip a (n : ℂ)).re = 3 * (wProfile eps heps a n - (fStrip a (n : ℂ)).re) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
      have ha10 : a ^ 2 * a ^ ((4 : ℝ) / 3) = a ^ ((10 : ℝ) / 3) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
      calc a ^ 2 * |Real.cos _ - Real.cos _|
          ≤ a ^ 2 * (3 * R_u * a ^ ((4 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hc3 (sq_nonneg a)
        _ = 3 * R_u * a ^ ((10 : ℝ) / 3) := by rw [← ha10]; ring
        _ ≤ 3 * R_u * a ^ ((7 : ℝ) / 3) := mul_le_mul_of_nonneg_left ha10_7 (by positivity)
    rw [← hcos_f]
    have htri := abs_add_le
      (-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
        (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
        (-a ^ 2 * Real.cos (3 * wProfile eps heps a n)))
      (-a ^ 2 * Real.cos (3 * wProfile eps heps a n) - (-a ^ 2 * Real.cos (3 * (fStrip a (n : ℂ)).re)))
    have h1' : |-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
        (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
        (-a ^ 2 * Real.cos (3 * wProfile eps heps a n))| ≤ 32 * C_d * a ^ ((7 : ℝ) / 3) := by
      have : C_d * (32 * a ^ ((10 : ℝ) / 3)) ≤ 32 * C_d * a ^ ((7 : ℝ) / 3) := by
        nlinarith [ha10_7, hCd_nn]
      exact (show |-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
          (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
          (-a ^ 2 * Real.cos (3 * wProfile eps heps a n))| ≤ C_d * (32 * a ^ ((10 : ℝ) / 3)) by
        simpa [Bseq, r] using h1).trans this
    have heq_sub : -K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
        (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
        (-a ^ 2 * Real.cos (3 * (fStrip a (n : ℂ)).re)) =
        (-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
          (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
          (-a ^ 2 * Real.cos (3 * wProfile eps heps a n))) +
        (-a ^ 2 * Real.cos (3 * wProfile eps heps a n) - (-a ^ 2 * Real.cos (3 * (fStrip a (n : ℂ)).re))) := by ring
    rw [heq_sub]; linarith
  -- 3. Neighbor shift error: `Δseq B n - Δ_cyc b(w_n) r` vs `θ_{n+1} - θ_{n-1}`
  have hshift_one : ∀ (s : ZMod 3) (m : ℤ) (δ : ℝ), (m : ℝ) - (n : ℝ) = δ → |δ| = 1 →
      |bFrozen K (wProfile eps heps a m) s - bFrozen K (wProfile eps heps a n) s -
        δ * (wProfile' eps heps a m * bFrozen' K (wProfile eps heps a m) s)| ≤
      (4096 * C_w1 ^ 2 + 512 * C_w2) * (K * a ^ 2) := fun s m δ hδ hδ1 => by
    have hmn_abs : |(m : ℝ) - (n : ℝ)| = 1 := by rw [hδ, hδ1]
    have hdw_lip : |wProfile eps heps a m - wProfile eps heps a n| ≤ C_w1 * a := by
      simpa [hmn_abs] using hw_lip m n
    have hdw_t1 : |wProfile eps heps a m - wProfile eps heps a n - δ * wProfile' eps heps a n| ≤ C_w2 * a ^ 2 := by
      have h := hw_t1 m n; rw [hδ, mul_comm (wProfile' eps heps a n) δ] at h
      have hδsq : δ ^ 2 = 1 := by rw [← sq_abs, hδ1]; norm_num
      simpa [hδsq] using h
    have hb_t1 : |bFrozen K (wProfile eps heps a m) s - bFrozen K (wProfile eps heps a n) s -
        bFrozen' K (wProfile eps heps a n) s * (wProfile eps heps a m - wProfile eps heps a n)| ≤
        2048 * C_w1 ^ 2 * (K * a ^ 2) := by
      have h := (hbf_all hK64 s).2.2.1 (wProfile eps heps a m) (wProfile eps heps a n)
      rw [hK_abs] at h
      have hsq : (wProfile eps heps a m - wProfile eps heps a n) ^ 2 ≤ (C_w1 * a) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdw_lip 2
      calc _ ≤ 2048 * K * (C_w1 * a) ^ 2 := h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = 2048 * C_w1 ^ 2 * (K * a ^ 2) := by ring
    have hterm2 : |bFrozen' K (wProfile eps heps a n) s * (wProfile eps heps a m - wProfile eps heps a n) -
        δ * (wProfile' eps heps a n * bFrozen' K (wProfile eps heps a n) s)| ≤ 256 * C_w2 * (K * a ^ 2) := by
      rw [show bFrozen' K (wProfile eps heps a n) s * (wProfile eps heps a m - wProfile eps heps a n) -
          δ * (wProfile' eps heps a n * bFrozen' K (wProfile eps heps a n) s) =
          bFrozen' K (wProfile eps heps a n) s * (wProfile eps heps a m - wProfile eps heps a n - δ * wProfile' eps heps a n) by ring,
        abs_mul]
      have hb' := (hbf_all hK64 s).2.1 (wProfile eps heps a n); rw [hK_abs] at hb'
      calc _ ≤ (256 * K) * (C_w2 * a ^ 2) := mul_le_mul hb' hdw_t1 (abs_nonneg _) (by positivity)
        _ = 256 * C_w2 * (K * a ^ 2) := by ring
    have hterm3 : |δ * (wProfile' eps heps a n * bFrozen' K (wProfile eps heps a n) s) -
        δ * (wProfile' eps heps a m * bFrozen' K (wProfile eps heps a m) s)| ≤
        (256 * C_w2 + 2048 * C_w1 ^ 2) * (K * a ^ 2) := by
      rw [← mul_sub, abs_mul, hδ1, one_mul]
      have hsplit : wProfile' eps heps a n * bFrozen' K (wProfile eps heps a n) s -
          wProfile' eps heps a m * bFrozen' K (wProfile eps heps a m) s =
          (wProfile' eps heps a n - wProfile' eps heps a m) * bFrozen' K (wProfile eps heps a n) s +
          wProfile' eps heps a m * (bFrozen' K (wProfile eps heps a n) s - bFrozen' K (wProfile eps heps a m) s) := by ring
      rw [hsplit]
      have hp1 : |(wProfile' eps heps a n - wProfile' eps heps a m) * bFrozen' K (wProfile eps heps a n) s| ≤
          256 * C_w2 * (K * a ^ 2) := by
        rw [abs_mul]
        have h1 : |wProfile' eps heps a n - wProfile' eps heps a m| ≤ C_w2 * a ^ 2 := by
          have := hw'_lip n m; rw [abs_sub_comm (n : ℝ) (m : ℝ), hmn_abs, mul_one] at this; exact this
        have h2 := (hbf_all hK64 s).2.1 (wProfile eps heps a n); rw [hK_abs] at h2
        calc _ ≤ (C_w2 * a ^ 2) * (256 * K) := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by dsimp [C_w2]; linarith) (sq_nonneg a))
          _ = 256 * C_w2 * (K * a ^ 2) := by ring
      have hp2 : |wProfile' eps heps a m * (bFrozen' K (wProfile eps heps a n) s - bFrozen' K (wProfile eps heps a m) s)| ≤
          2048 * C_w1 ^ 2 * (K * a ^ 2) := by
        rw [abs_mul]
        have h2 : |bFrozen' K (wProfile eps heps a n) s - bFrozen' K (wProfile eps heps a m) s| ≤ 2048 * K * (C_w1 * a) := by
          have h := (hbf_all hK64 s).2.2.2.1 (wProfile eps heps a n) (wProfile eps heps a m)
          rw [hK_abs, abs_sub_comm (wProfile eps heps a n) (wProfile eps heps a m)] at h
          exact h.trans (mul_le_mul_of_nonneg_left hdw_lip (by positivity))
        calc _ ≤ (C_w1 * a) * (2048 * K * (C_w1 * a)) := mul_le_mul (hw1_bd m) h2 (abs_nonneg _) (by dsimp [C_w1]; positivity)
          _ = 2048 * C_w1 ^ 2 * (K * a ^ 2) := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hsum_id : bFrozen K (wProfile eps heps a m) s - bFrozen K (wProfile eps heps a n) s -
        δ * (wProfile' eps heps a m * bFrozen' K (wProfile eps heps a m) s) =
        (bFrozen K (wProfile eps heps a m) s - bFrozen K (wProfile eps heps a n) s -
          bFrozen' K (wProfile eps heps a n) s * (wProfile eps heps a m - wProfile eps heps a n)) +
        (bFrozen' K (wProfile eps heps a n) s * (wProfile eps heps a m - wProfile eps heps a n) -
          δ * (wProfile' eps heps a n * bFrozen' K (wProfile eps heps a n) s)) +
        (δ * (wProfile' eps heps a n * bFrozen' K (wProfile eps heps a n) s) -
          δ * (wProfile' eps heps a m * bFrozen' K (wProfile eps heps a m) s)) := by ring
    rw [hsum_id]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    linarith
  have hsh_p := hshift_one r_p (n + 1) 1 (by push_cast; ring) (by norm_num)
  have hsh_m := hshift_one r_m (n - 1) (-1) (by push_cast; ring) (by norm_num)
  -- Combine all 3 error pieces
  have hdecomp : LYOp eps heps a (Bseq eps heps a) n -
      (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1) +
        (thetaSeq eps heps a (n - 1) - thetaSeq eps heps a (n + 1))) =
      (-K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Bseq eps heps a n -
        (-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n)) +
      (-K * Real.cos ((r.val : ℝ) * ω + wProfile eps heps a n + vFrozenR K (wProfile eps heps a n) r) * Bseq eps heps a n -
        (bFrozen K (wProfile eps heps a n) r_p - 2 * bFrozen K (wProfile eps heps a n) r + bFrozen K (wProfile eps heps a n) r_m) -
        (-a ^ 2 * (2 / (Real.cosh (a * (n : ℝ))) ^ 2 - 1))) -
      (bFrozen K (wProfile eps heps a (n + 1)) r_p - bFrozen K (wProfile eps heps a n) r_p -
        1 * (wProfile' eps heps a (n + 1) * bFrozen' K (wProfile eps heps a (n + 1)) r_p)) -
      (bFrozen K (wProfile eps heps a (n - 1)) r_m - bFrozen K (wProfile eps heps a n) r_m -
        (-1) * (wProfile' eps heps a (n - 1) * bFrozen' K (wProfile eps heps a (n - 1)) r_m)) := by
    unfold LYOp Δseq Bseq thetaSeq; dsimp [K, r, r_p, r_m]; push_cast; ring
  rw [hdecomp]
  have hsh_sum : (4096 * C_w1 ^ 2 + 512 * C_w2) * (K * a ^ 2) +
      (4096 * C_w1 ^ 2 + 512 * C_w2) * (K * a ^ 2) ≤
      (16384 * C_w1 ^ 2 + 2048 * C_w2) * a ^ ((7 : ℝ) / 3) := by
    have hcoeff_nn : 0 ≤ 2 * (4096 * C_w1 ^ 2 + 512 * C_w2) := by dsimp [C_w1, C_w2]; positivity
    calc _ = (2 * (4096 * C_w1 ^ 2 + 512 * C_w2)) * (K * a ^ 2) := by ring
      _ ≤ (2 * (4096 * C_w1 ^ 2 + 512 * C_w2)) * (2 * a ^ ((7 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hK_a2 hcoeff_nn
      _ = (16384 * C_w1 ^ 2 + 2048 * C_w2) * a ^ ((7 : ℝ) / 3) := by ring
  have hCB_ge : 4 * C_vf + 32 * C_d + 3 * R_u + 16384 * C_w1 ^ 2 + 2048 * C_w2 ≤ C_B :=
    (le_max_right _ _).trans (le_max_right _ _)
  have htot := mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ha0.le ((7 : ℝ) / 3))
  push_cast at hsh_p hsh_m
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  linarith

end R01
end Splitting
end SmallParameterStandardMap
