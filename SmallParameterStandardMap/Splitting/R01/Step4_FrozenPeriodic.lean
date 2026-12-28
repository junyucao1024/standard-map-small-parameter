module

public import SmallParameterStandardMap.Splitting.R01.Step3_MeanCubic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! # `R01` / `R02` Stage 4: Frozen Periodic Contraction, Holomorphicity, and Derivative Bounds -/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter Metric
open scoped Topology

/-! ## 1. Frozen periodic contraction on `|Im q| ≤ 1` (`|K| ≤ 1 / 64`) -/
noncomputable def frozenForce (K : ℝ) (q : ℂ) (v : ZMod 3 → ℂ) (r : ZMod 3) : ℂ :=
  -(K : ℂ) * Complex.sin (phase3 r q + v r)
noncomputable def frozenStep (K : ℝ) (q : ℂ) (v : ZMod 3 → ℂ) : ZMod 3 → ℂ :=
  fun r => -projP (frozenForce K q v) r
lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

lemma norm_projP_le (u : ZMod 3 → ℂ) : ‖projP u‖ ≤ ‖u‖ := by
  have hu0 := norm_nonneg u
  rw [pi_norm_le_iff_of_nonneg hu0]; intro r
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have havg : ‖avg3 u‖ ≤ ‖u‖ := by
    dsimp [avg3]; rw [norm_div, h3]
    linarith [norm_le_pi_norm u 0, norm_le_pi_norm u 1, norm_le_pi_norm u 2, norm_add3_le (u 0) (u 1) (u 2)]
  dsimp [projP]; rw [norm_div, h3]
  linarith [norm_le_pi_norm u r, norm_sub_le (u r) (avg3 u)]

lemma frozenStep_maps_and_contracts {K : ℝ} {q : ℂ} (hK : |K| ≤ 1 / 64) (hq : |q.im| ≤ 1) :
    MapsTo (frozenStep K q) (closedBall 0 1) (closedBall 0 1) ∧
    ∀ u ∈ closedBall (0 : ZMod 3 → ℂ) 1, ∀ v ∈ closedBall (0 : ZMod 3 → ℂ) 1,
      ‖frozenStep K q u - frozenStep K q v‖ ≤ (16 * |K|) * ‖u - v‖ := by
  have hph_im : ∀ r : ZMod 3, |(phase3 r q).im| ≤ 1 := fun r => by simpa [phase3] using hq
  refine ⟨fun v hv => ?_, fun u hu v hv => ?_⟩
  · rw [mem_closedBall, dist_zero_right] at hv ⊢
    have hfv : ‖frozenForce K q v‖ ≤ 16 * |K| := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro r; unfold frozenForce; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hvr : |(v r).im| ≤ 1 := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm v r).trans hv)
      have him : |(phase3 r q + v r).im| ≤ 2 :=
        ((abs_add_le _ _).trans (add_le_add (hph_im r) hvr)).trans_eq (by norm_num)
      nlinarith [(norm_complex_sin_cos_le_16 him).1, abs_nonneg K]
    have hstep : ‖frozenStep K q v‖ ≤ 16 * |K| := by
      change ‖-projP (frozenForce K q v)‖ ≤ 16 * |K|; rw [norm_neg]; exact (norm_projP_le _).trans hfv
    linarith
  · rw [mem_closedBall, dist_zero_right] at hu hv
    have hlin : frozenStep K q u - frozenStep K q v =
        -projP (fun r => frozenForce K q u r - frozenForce K q v r) := by
      ext r; dsimp [frozenStep, projP, avg3]; ring
    rw [hlin, norm_neg]; refine (norm_projP_le _).trans ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro r; dsimp [frozenForce]
    rw [show -(K : ℂ) * Complex.sin (phase3 r q + u r) - -(K : ℂ) * Complex.sin (phase3 r q + v r) =
      -(K : ℂ) * (Complex.sin (phase3 r q + u r) - Complex.sin (phase3 r q + v r)) by ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlip := complex_sin_lipschitz_strip (hph_im r)
      ((norm_le_pi_norm u r).trans hu) ((norm_le_pi_norm v r).trans hv)
    have hdiff_r : ‖u r - v r‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) r
    nlinarith [abs_nonneg K, norm_nonneg (u r - v r)]

theorem exists_unique_vFrozen {K : ℝ} {q : ℂ} (hK : |K| ≤ 1 / 64) (hq : |q.im| ≤ 1) :
    ∃! v : ZMod 3 → ℂ, v ∈ closedBall 0 1 ∧ frozenStep K q v = v := by
  obtain ⟨hmaps, hlip⟩ := frozenStep_maps_and_contracts hK hq
  have hK_half : (16 * |K| : ℝ) ≤ 1 / 2 := by linarith
  have hcontr : ContractingWith ⟨1 / 2, by norm_num⟩ (hmaps.restrict (frozenStep K q) _ _) := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (frozenStep K q u.1) (frozenStep K q v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    exact (hlip u.1 u.2 v.1 v.2).trans (mul_le_mul_of_nonneg_right hK_half (norm_nonneg _))
  obtain ⟨y, hy_mem, hy_fix, -, -⟩ := hcontr.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  refine ⟨y, ⟨hy_mem, hy_fix⟩, fun w ⟨hw_mem, hw_fix⟩ => ?_⟩
  have hd : ‖w - y‖ ≤ (1 / 2 : ℝ) * ‖w - y‖ :=
    (by rw [hw_fix, hy_fix] : ‖w - y‖ = ‖frozenStep K q w - frozenStep K q y‖).trans_le
      ((hlip w hw_mem y hy_mem).trans (mul_le_mul_of_nonneg_right hK_half (norm_nonneg _)))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (w - y)]) (norm_nonneg _)))

noncomputable def vFrozen (K : ℝ) (q : ℂ) : ZMod 3 → ℂ :=
  if h : |K| ≤ 1 / 64 ∧ |q.im| ≤ 1 then (exists_unique_vFrozen h.1 h.2).choose else 0
lemma vFrozen_spec {K : ℝ} {q : ℂ} (hK : |K| ≤ 1 / 64) (hq : |q.im| ≤ 1) :
    vFrozen K q ∈ closedBall 0 1 ∧ frozenStep K q (vFrozen K q) = vFrozen K q := by
  have h : |K| ≤ 1 / 64 ∧ |q.im| ≤ 1 := ⟨hK, hq⟩
  simp only [vFrozen, h]; exact (exists_unique_vFrozen hK hq).choose_spec.1
lemma vFrozen_eq_of_fixed {K : ℝ} {q : ℂ} {w : ZMod 3 → ℂ} (hK : |K| ≤ 1 / 64) (hq : |q.im| ≤ 1)
    (hw_mem : w ∈ closedBall 0 1) (hw_fix : frozenStep K q w = w) : w = vFrozen K q := by
  have h : |K| ≤ 1 / 64 ∧ |q.im| ≤ 1 := ⟨hK, hq⟩
  have hu := (exists_unique_vFrozen hK hq).choose_spec.2 w ⟨hw_mem, hw_fix⟩
  simp only [vFrozen, h]; exact hu
lemma avg3_vFrozen {K : ℝ} {q : ℂ} (hK : |K| ≤ 1 / 64) (hq : |q.im| ≤ 1) :
    avg3 (vFrozen K q) = 0 := by
  rw [← (vFrozen_spec hK hq).2]; change avg3 (fun r => -projP (frozenForce K q (vFrozen K q)) r) = 0
  have hneg : avg3 (fun r => -projP (frozenForce K q (vFrozen K q)) r) =
      -avg3 (projP (frozenForce K q (vFrozen K q))) := by dsimp [avg3]; ring
  rw [hneg, avg3_projP, neg_zero]

lemma norm_vFrozen_le {K : ℝ} {q : ℂ} (hK : |K| ≤ 1 / 64) (hq : |q.im| ≤ 1) :
    ‖vFrozen K q‖ ≤ 16 * |K| := by
  obtain ⟨hv_mem, hv_fix⟩ := vFrozen_spec hK hq
  rw [mem_closedBall, dist_zero_right] at hv_mem
  rw [← hv_fix]; change ‖-projP (frozenForce K q (vFrozen K q))‖ ≤ 16 * |K|
  rw [norm_neg]; refine (norm_projP_le _).trans ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r; unfold frozenForce; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hph : |(phase3 r q).im| ≤ 1 := by simpa [phase3] using hq
  have hvr : |(vFrozen K q r).im| ≤ 1 := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ r).trans hv_mem)
  have him : |(phase3 r q + vFrozen K q r).im| ≤ 2 := ((abs_add_le _ _).trans (add_le_add hph hvr)).trans_eq (by norm_num)
  nlinarith [(norm_complex_sin_cos_le_16 him).1, abs_nonneg K]

/-! ## 2. Symmetries, odd/periodic mean force, and `O(|K|^5)` cubic mean expansion -/

private lemma vFrozen_core_symmetries {K : ℝ} (hK : |K| ≤ 1 / 64) :
    (∀ (x : ℝ) (r : ZMod 3), (vFrozen K (x : ℂ) r).im = 0) ∧
    (∀ {q : ℂ}, |q.im| ≤ 1 → ∀ r : ZMod 3, vFrozen K (-q) (-r) = -vFrozen K q r) ∧
    (∀ {q : ℂ}, |q.im| ≤ 1 → ∀ r : ZMod 3, vFrozen K (q + (omega3 : ℂ)) r = vFrozen K q (r + 1)) := by
  have hv0 : ((0 : ZMod 3).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 3).val = 0)
  have hv1 : ((1 : ZMod 3).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 3).val = 1)
  have hv2 : ((2 : ZMod 3).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 3).val = 2)
  refine ⟨fun x r => ?_, fun {q} hq r => ?_, fun {q} hq r => ?_⟩
  · have hx_im : |(x : ℂ).im| ≤ 1 := by simp
    obtain ⟨hmem, hfix⟩ := vFrozen_spec hK hx_im
    let vc : ZMod 3 → ℂ := fun s => starRingEnd ℂ (vFrozen K (x : ℂ) s)
    have hvc_mem : vc ∈ closedBall 0 1 := by
      rw [mem_closedBall, dist_zero_right] at hmem ⊢; rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro s; dsimp [vc]; rw [Complex.norm_conj]; exact (norm_le_pi_norm _ s).trans hmem
    have hvc_fix : frozenStep K (x : ℂ) vc = vc := by
      ext s
      have hcf : ∀ t, frozenForce K (x : ℂ) vc t = starRingEnd ℂ (frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) t) := by
        intro t; dsimp [frozenForce, vc, phase3]
        simp only [map_neg, map_mul, Complex.conj_ofReal, ← Complex.sin_conj, map_add]
      have hs := congrArg (starRingEnd ℂ) (congrFun hfix s)
      dsimp [frozenStep, projP, avg3] at hs ⊢; simp only [hcf]
      simpa only [map_neg, map_div₀, map_sub, map_add, map_ofNat] using hs
    exact Complex.conj_eq_iff_im.mp (congrFun (vFrozen_eq_of_fixed hK hx_im hvc_mem hvc_fix) r)
  · have hnq : |(-q).im| ≤ 1 := by simpa using hq
    obtain ⟨hmem, hfix⟩ := vFrozen_spec hK hnq
    let w : ZMod 3 → ℂ := fun s => -vFrozen K (-q) (-s)
    have hw_mem : w ∈ closedBall 0 1 := by
      rw [mem_closedBall, dist_zero_right] at hmem ⊢; rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro s; dsimp [w]; rw [norm_neg]; exact (norm_le_pi_norm _ (-s)).trans hmem
    have hsin_neg : ∀ s : ZMod 3,
        Complex.sin (phase3 s q + w s) = -Complex.sin (phase3 (-s) (-q) + vFrozen K (-q) (-s)) := by
      refine zmod3_cases _ ?_ ?_ ?_
      · dsimp [phase3, w]; rw [show (-0 : ZMod 3) = 0 by decide, hv0]; simp [← Complex.sin_neg]; ring_nf
      · dsimp [phase3, w, omega3]; rw [show (-1 : ZMod 3) = 2 by decide, hv1, hv2]
        rw [show (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + -q + vFrozen K (-q) 2) =
          -((((1 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + -vFrozen K (-q) 2)) + 2 * Real.pi by push_cast; ring,
          Complex.sin_add_two_pi, Complex.sin_neg, neg_neg]
      · dsimp [phase3, w, omega3]; rw [show (-2 : ZMod 3) = 1 by decide, hv1, hv2]
        rw [show (((1 * (2 * Real.pi / 3) : ℝ) : ℂ) + -q + vFrozen K (-q) 1) =
          -((((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + -vFrozen K (-q) 1)) + 2 * Real.pi by push_cast; ring,
          Complex.sin_add_two_pi, Complex.sin_neg, neg_neg]
    have hw_fix : frozenStep K q w = w := by
      ext s; dsimp [frozenStep, projP, avg3, frozenForce]
      simp only [hsin_neg, show (-0 : ZMod 3) = 0 by decide,
        show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide]
      have hs := congrFun hfix (-s); dsimp [frozenStep, projP, avg3, frozenForce] at hs; dsimp [w]
      linear_combination -hs
    have heq := congrFun (vFrozen_eq_of_fixed hK hq hw_mem hw_fix) r; dsimp [w] at heq; linear_combination -heq
  · have hsq : |(q + (omega3 : ℂ)).im| ≤ 1 := by simpa using hq
    obtain ⟨hmem, hfix⟩ := vFrozen_spec hK hq
    let w : ZMod 3 → ℂ := fun s => vFrozen K q (s + 1)
    have hw_mem : w ∈ closedBall 0 1 := by
      rw [mem_closedBall, dist_zero_right] at hmem ⊢; rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro s; exact (norm_le_pi_norm _ (s + 1)).trans hmem
    have hsin_sh : ∀ s : ZMod 3, Complex.sin (phase3 s (q + (omega3 : ℂ)) + w s) =
        Complex.sin (phase3 (s + 1) q + vFrozen K q (s + 1)) := by
      refine zmod3_cases _ ?_ ?_ ?_
      · dsimp [phase3, w]; rw [show (0 + 1 : ZMod 3) = 1 by decide, hv0, hv1]; congr 1; push_cast; ring
      · dsimp [phase3, w]; rw [show (1 + 1 : ZMod 3) = 2 by decide, hv1, hv2]; congr 1; push_cast; ring
      · dsimp [phase3, w, omega3]; rw [show (2 + 1 : ZMod 3) = 0 by decide, hv2, hv0]
        rw [show (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + (q + ((2 * Real.pi / 3 : ℝ) : ℂ)) + vFrozen K q 0) =
          (((0 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 0) + 2 * Real.pi by push_cast; ring]
        exact Complex.sin_add_two_pi _
    have hw_fix : frozenStep K (q + (omega3 : ℂ)) w = w := by
      ext s; dsimp [frozenStep, projP, avg3, frozenForce]
      simp only [hsin_sh, show (0 + 1 : ZMod 3) = 1 by decide,
        show (1 + 1 : ZMod 3) = 2 by decide, show (2 + 1 : ZMod 3) = 0 by decide]
      have hs := congrFun hfix (s + 1); dsimp [frozenStep, projP, avg3, frozenForce] at hs; dsimp [w]
      linear_combination hs
    exact (congrFun (vFrozen_eq_of_fixed hK hsq hw_mem hw_fix) r).symm

lemma avg3_frozenForce_symmetries {K : ℝ} (hK : |K| ≤ 1 / 64) :
    (∀ x : ℝ, (avg3 (frozenForce K (x : ℂ) (vFrozen K (x : ℂ)))).im = 0) ∧
    (∀ {q : ℂ}, |q.im| ≤ 1 →
      avg3 (frozenForce K (-q) (vFrozen K (-q))) = -avg3 (frozenForce K q (vFrozen K q))) ∧
    (∀ {q : ℂ}, |q.im| ≤ 1 →
      avg3 (frozenForce K (q + (omega3 : ℂ)) (vFrozen K (q + (omega3 : ℂ)))) =
      avg3 (frozenForce K q (vFrozen K q))) := by
  obtain ⟨hreal, hodd, hshift⟩ := vFrozen_core_symmetries hK
  have hv0 : ((0 : ZMod 3).val : ℝ) = 0 := by exact_mod_cast (by decide : (0 : ZMod 3).val = 0)
  have hv1 : ((1 : ZMod 3).val : ℝ) = 1 := by exact_mod_cast (by decide : (1 : ZMod 3).val = 1)
  have hv2 : ((2 : ZMod 3).val : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ZMod 3).val = 2)
  refine ⟨fun x => ?_, fun {q} hq => ?_, fun {q} hq => ?_⟩
  · have hfr : ∀ r : ZMod 3, (frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) r).im = 0 := fun r => by
      have harg : (phase3 r (x : ℂ) + vFrozen K (x : ℂ) r) =
          (((r.val : ℝ) * omega3 + x + (vFrozen K (x : ℂ) r).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [phase3, hreal x r]
      dsimp [frozenForce]; rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
      exact Complex.ofReal_im _
    dsimp [avg3]
    rw [show (frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) 0 + frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) 1 +
      frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) 2) / 3 = ((1 / 3 : ℝ) : ℂ) *
      (frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) 0 + frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) 1 +
        frozenForce K (x : ℂ) (vFrozen K (x : ℂ)) 2) by push_cast; ring]
    simp [Complex.mul_im, hfr 0, hfr 1, hfr 2]
  · have h0 := hodd hq 0; rw [show (-0 : ZMod 3) = 0 by decide] at h0
    have h1 := hodd hq 2; rw [show (-2 : ZMod 3) = 1 by decide] at h1
    have h2 := hodd hq 1; rw [show (-1 : ZMod 3) = 2 by decide] at h2
    dsimp [avg3, frozenForce, phase3]; rw [hv0, hv1, hv2, h0, h1, h2]; dsimp [omega3]
    rw [show (((0 * (2 * Real.pi / 3) : ℝ) : ℂ) + -q + -vFrozen K q 0) =
          -((((0 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 0)) by push_cast; ring,
      show (((1 * (2 * Real.pi / 3) : ℝ) : ℂ) + -q + -vFrozen K q 2) =
          -((((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 2)) + 2 * Real.pi by push_cast; ring,
      show (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + -q + -vFrozen K q 1) =
          -((((1 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 1)) + 2 * Real.pi by push_cast; ring]
    simp only [Complex.sin_add_two_pi, Complex.sin_neg]; ring
  · have h0 := hshift hq 0; rw [show (0 + 1 : ZMod 3) = 1 by decide] at h0
    have h1 := hshift hq 1; rw [show (1 + 1 : ZMod 3) = 2 by decide] at h1
    have h2 := hshift hq 2; rw [show (2 + 1 : ZMod 3) = 0 by decide] at h2
    dsimp [avg3, frozenForce, phase3]; rw [hv0, hv1, hv2, h0, h1, h2]; dsimp [omega3]
    rw [show (((0 * (2 * Real.pi / 3) : ℝ) : ℂ) + (q + ((2 * Real.pi / 3 : ℝ) : ℂ)) + vFrozen K q 1) =
          (((1 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 1) by push_cast; ring,
      show (((1 * (2 * Real.pi / 3) : ℝ) : ℂ) + (q + ((2 * Real.pi / 3 : ℝ) : ℂ)) + vFrozen K q 2) =
          (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 2) by push_cast; ring,
      show (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) + (q + ((2 * Real.pi / 3 : ℝ) : ℂ)) + vFrozen K q 0) =
          (((0 * (2 * Real.pi / 3) : ℝ) : ℂ) + q + vFrozen K q 0) + 2 * Real.pi by push_cast; ring]
    simp only [Complex.sin_add_two_pi]; ring

theorem vFrozen_symmetries {K : ℝ} (hK : |K| ≤ 1 / 64) :
    (∀ (x : ℝ) (r : ZMod 3), (vFrozen K (x : ℂ) r).im = 0) ∧
    (∀ {q : ℂ}, |q.im| ≤ 1 → ∀ r : ZMod 3, vFrozen K (-q) (-r) = -vFrozen K q r) ∧
    (∀ {q : ℂ}, |q.im| ≤ 1 → ∀ r : ZMod 3, vFrozen K (q + (omega3 : ℂ)) r = vFrozen K q (r + 1)) ∧
    avg3 (frozenForce K (Real.pi / 3 : ℂ) (vFrozen K (Real.pi / 3 : ℂ))) = 0 ∧
    avg3 (frozenForce K (-(Real.pi / 3 : ℂ)) (vFrozen K (-(Real.pi / 3 : ℂ)))) = 0 := by
  obtain ⟨hreal, hodd, hshift⟩ := vFrozen_core_symmetries hK
  obtain ⟨-, havg_odd, havg_per⟩ := avg3_frozenForce_symmetries hK
  have hqn : |(-(Real.pi / 3 : ℂ)).im| ≤ 1 := by rw [show (-(Real.pi / 3 : ℂ)).im = 0 by simp, abs_zero]; norm_num
  have hqp : |((Real.pi / 3 : ℂ)).im| ≤ 1 := by rw [show ((Real.pi / 3 : ℂ)).im = 0 by simp, abs_zero]; norm_num
  have hpi_eq : (Real.pi / 3 : ℂ) = -(Real.pi / 3 : ℂ) + (omega3 : ℂ) := by dsimp [omega3]; push_cast; ring
  have hend_pos : avg3 (frozenForce K (Real.pi / 3 : ℂ) (vFrozen K (Real.pi / 3 : ℂ))) = 0 := by
    have h1 : avg3 (frozenForce K (Real.pi / 3 : ℂ) (vFrozen K (Real.pi / 3 : ℂ))) =
        -avg3 (frozenForce K (Real.pi / 3 : ℂ) (vFrozen K (Real.pi / 3 : ℂ))) := by
      calc avg3 (frozenForce K (Real.pi / 3 : ℂ) (vFrozen K (Real.pi / 3 : ℂ)))
          = avg3 (frozenForce K (-(Real.pi / 3 : ℂ) + (omega3 : ℂ))
              (vFrozen K (-(Real.pi / 3 : ℂ) + (omega3 : ℂ)))) := by rw [← hpi_eq]
        _ = avg3 (frozenForce K (-(Real.pi / 3 : ℂ)) (vFrozen K (-(Real.pi / 3 : ℂ)))) := havg_per hqn
        _ = -avg3 (frozenForce K (Real.pi / 3 : ℂ) (vFrozen K (Real.pi / 3 : ℂ))) := havg_odd hqp
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
  refine ⟨hreal, hodd, hshift, hend_pos, ?_⟩
  rw [havg_odd hqp, hend_pos, neg_zero]

noncomputable def vApprox3 (K : ℝ) (q : ℂ) : ZMod 3 → ℂ :=
  fun r => (K : ℂ) * vCoeff1 q r + (K : ℂ) ^ 2 * vCoeff2 q r + (K : ℂ) ^ 3 * vCoeff3 q r

private lemma poly_tail_deg5_bound {g2r g3r v1 v2 v3 Kc : ℂ}
    (hg2 : ‖g2r‖ ≤ 16) (hg3 : ‖g3r‖ ≤ 16) (hv1 : ‖v1‖ ≤ 6) (hv2 : ‖v2‖ ≤ 30)
    (hv3 : ‖v3‖ ≤ 800) (hK : ‖Kc‖ ≤ 1) :
    ‖g2r * ((1 / 2 : ℂ) * v2 ^ 2 + v1 * v3 + Kc * v2 * v3 + (1 / 2 : ℂ) * Kc ^ 2 * v3 ^ 2) +
      (1 / 6 : ℂ) * g3r * (3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
        Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3) + Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) +
        Kc ^ 4 * (3 * v2 * v3 ^ 2) + Kc ^ 5 * v3 ^ 3)‖ ≤ 2 * 10 ^ 9 := by
  have nm : ∀ a b : ℂ, ‖a * b‖ = ‖a‖ * ‖b‖ := norm_mul
  have np : ∀ (a : ℂ) (n : ℕ), ‖a ^ n‖ = ‖a‖ ^ n := norm_pow
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  have hA : ‖(1 / 2 : ℂ) * v2 ^ 2 + v1 * v3 + Kc * v2 * v3 + (1 / 2 : ℂ) * Kc ^ 2 * v3 ^ 2‖ ≤ 400000 := by
    calc _ ≤ (‖(1 / 2 : ℂ) * v2 ^ 2‖ + ‖v1 * v3‖ + ‖Kc * v2 * v3‖) + ‖(1 / 2 : ℂ) * Kc ^ 2 * v3 ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add3_le _ _ _) le_rfl)
      _ = ((1 / 2) * ‖v2‖ ^ 2 + ‖v1‖ * ‖v3‖ + ‖Kc‖ * ‖v2‖ * ‖v3‖) + (1 / 2) * ‖Kc‖ ^ 2 * ‖v3‖ ^ 2 := by
          simp only [nm, np, h12]
      _ ≤ ((1 / 2) * 30 ^ 2 + 6 * 800 + 1 * 30 * 800) + (1 / 2) * 1 ^ 2 * 800 ^ 2 := by gcongr
      _ ≤ 400000 := by norm_num
  have hB : ‖3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
      Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3) + Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) +
      Kc ^ 4 * (3 * v2 * v3 ^ 2) + Kc ^ 5 * v3 ^ 3‖ ≤ 6 * 10 ^ 8 := by
    calc _ ≤ ‖3 * v1 ^ 2 * v2‖ + ‖Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3)‖ +
            ‖Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3)‖ + ‖Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2)‖ +
            ‖Kc ^ 4 * (3 * v2 * v3 ^ 2)‖ + ‖Kc ^ 5 * v3 ^ 3‖ := by
          have t0 := norm_add_le (3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
            Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3) + Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) +
            Kc ^ 4 * (3 * v2 * v3 ^ 2)) (Kc ^ 5 * v3 ^ 3)
          have t1 := norm_add_le (3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
            Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3) + Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2))
            (Kc ^ 4 * (3 * v2 * v3 ^ 2))
          have t2 := norm_add_le (3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
            Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3)) (Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2))
          have t3 := norm_add3_le (3 * v1 ^ 2 * v2) (Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3))
            (Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3))
          linarith
      _ ≤ 3 * ‖v1‖ ^ 2 * ‖v2‖ + ‖Kc‖ * (3 * ‖v1‖ * ‖v2‖ ^ 2 + 3 * ‖v1‖ ^ 2 * ‖v3‖) +
            ‖Kc‖ ^ 2 * (‖v2‖ ^ 3 + 6 * ‖v1‖ * ‖v2‖ * ‖v3‖) +
            ‖Kc‖ ^ 3 * (3 * ‖v2‖ ^ 2 * ‖v3‖ + 3 * ‖v1‖ * ‖v3‖ ^ 2) +
            ‖Kc‖ ^ 4 * (3 * ‖v2‖ * ‖v3‖ ^ 2) + ‖Kc‖ ^ 5 * ‖v3‖ ^ 3 := by
          simp only [nm, np, h3]
          have u1 := mul_le_mul_of_nonneg_left (norm_add_le (3 * v1 * v2 ^ 2) (3 * v1 ^ 2 * v3)) (norm_nonneg Kc)
          have u2 := mul_le_mul_of_nonneg_left (norm_add_le (v2 ^ 3) (6 * v1 * v2 * v3)) (pow_nonneg (norm_nonneg Kc) 2)
          have u3 := mul_le_mul_of_nonneg_left (norm_add_le (3 * v2 ^ 2 * v3) (3 * v1 * v3 ^ 2)) (pow_nonneg (norm_nonneg Kc) 3)
          simp only [nm, np, h3, h6] at u1 u2 u3; linarith
      _ ≤ 3 * 6 ^ 2 * 30 + 1 * (3 * 6 * 30 ^ 2 + 3 * 6 ^ 2 * 800) + 1 ^ 2 * (30 ^ 3 + 6 * 6 * 30 * 800) +
            1 ^ 3 * (3 * 30 ^ 2 * 800 + 3 * 6 * 800 ^ 2) + 1 ^ 4 * (3 * 30 * 800 ^ 2) + 1 ^ 5 * 800 ^ 3 := by gcongr
      _ ≤ 6 * 10 ^ 8 := by norm_num
  calc _ ≤ ‖g2r * ((1 / 2 : ℂ) * v2 ^ 2 + v1 * v3 + Kc * v2 * v3 + (1 / 2 : ℂ) * Kc ^ 2 * v3 ^ 2)‖ +
          ‖(1 / 6 : ℂ) * g3r * (3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
            Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3) + Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) +
            Kc ^ 4 * (3 * v2 * v3 ^ 2) + Kc ^ 5 * v3 ^ 3)‖ := norm_add_le _ _
    _ = ‖g2r‖ * ‖(1 / 2 : ℂ) * v2 ^ 2 + v1 * v3 + Kc * v2 * v3 + (1 / 2 : ℂ) * Kc ^ 2 * v3 ^ 2‖ +
          (1 / 6) * ‖g3r‖ * ‖3 * v1 ^ 2 * v2 + Kc * (3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) +
            Kc ^ 2 * (v2 ^ 3 + 6 * v1 * v2 * v3) + Kc ^ 3 * (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) +
            Kc ^ 4 * (3 * v2 * v3 ^ 2) + Kc ^ 5 * v3 ^ 3‖ := by simp only [nm, h16]
    _ ≤ 16 * 400000 + (1 / 6) * 16 * (6 * 10 ^ 8) := by gcongr
    _ ≤ 2 * 10 ^ 9 := by norm_num

/-- Quantitative `O(|K|^4)` approximation of `vFrozen K q` and `O(|K|^5)` cubic mean force on
`|q.im| ≤ 1` (`R01` eq. (6) & Part 5, `R02` Sec 2 L127–128). -/
theorem vFrozen_cubic_mean_bound :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ {K : ℝ} {q : ℂ}, |K| ≤ 1 / 64 → |q.im| ≤ 1 →
      ‖vFrozen K q - vApprox3 K q‖ ≤ C_f * |K| ^ 4 ∧
      (∀ r : ZMod 3, ‖vFrozen K q r - ((K : ℂ) / 3) * Complex.sin (phase3 r q)‖ ≤ C_f * K ^ 2) ∧
      ‖avg3 (frozenForce K q (vFrozen K q)) - (-(K : ℂ) ^ 3 / 24) * Complex.sin (3 * q)‖ ≤ C_f * |K| ^ 5 := by
  refine ⟨10 ^ 12, by positivity, ?_⟩
  intro K q hK hq
  obtain ⟨hdeg1, hv1_eq, hdeg2, hdeg3, hdeg4⟩ := frozen_mean_cancellations q
  have hph_im : ∀ r : ZMod 3, |(phase3 r q).im| ≤ 1 := fun r => by simpa [phase3] using hq
  have hsc16 : ∀ r : ZMod 3, ‖Complex.sin (phase3 r q)‖ ≤ 16 ∧ ‖Complex.cos (phase3 r q)‖ ≤ 16 :=
    fun r => norm_complex_sin_cos_le_16 ((hph_im r).trans (by norm_num))
  have hv1_ub : ∀ r, ‖vCoeff1 q r‖ ≤ 6 := fun r => by
    rw [hv1_eq r, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]; linarith [(hsc16 r).1]
  have hv2_ub : ∀ r, ‖vCoeff2 q r‖ ≤ 30 := fun r => by
    have h2 : vCoeff2 q r = Complex.cos (phase3 r q) * Complex.sin (phase3 r q) / 9 := by
      dsimp [vCoeff2, projP]; rw [hdeg2, hv1_eq r]; dsimp [g1]; ring
    rw [h2, norm_div, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num]
    calc ‖Complex.cos (phase3 r q)‖ * ‖Complex.sin (phase3 r q)‖ / 9
        ≤ 16 * 16 / 9 := by gcongr; exacts [(hsc16 r).2, (hsc16 r).1]
      _ ≤ 30 := by norm_num
  have hv3_ub : ∀ r, ‖vCoeff3 q r‖ ≤ 800 := by
    have hu_n : ‖fun s => g1 q s * vCoeff2 q s + (1 / 2 : ℂ) * g2 q s * (vCoeff1 q s) ^ 2‖ ≤ 800 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro s
      calc ‖g1 q s * vCoeff2 q s + (1 / 2 : ℂ) * g2 q s * (vCoeff1 q s) ^ 2‖
          ≤ ‖g1 q s * vCoeff2 q s‖ + ‖(1 / 2 : ℂ) * g2 q s * (vCoeff1 q s) ^ 2‖ := norm_add_le _ _
        _ = ‖Complex.cos (phase3 s q)‖ * ‖vCoeff2 q s‖ +
              (1 / 2) * ‖Complex.sin (phase3 s q)‖ * ‖vCoeff1 q s‖ ^ 2 := by
            dsimp [g1, g2]; simp only [norm_mul, norm_neg, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        _ ≤ 16 * 30 + (1 / 2) * 16 * 6 ^ 2 := by gcongr; exacts [(hsc16 s).2, hv2_ub s, (hsc16 s).1, hv1_ub s]
        _ ≤ 800 := by norm_num
    intro r; refine (norm_le_pi_norm _ r).trans ?_
    change ‖-projP _‖ ≤ 800; rw [norm_neg]; exact (norm_projP_le _).trans hu_n
  have hvA_ub : ‖vApprox3 K q‖ ≤ 8 * |K| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro r; dsimp [vApprox3]
    calc ‖(K : ℂ) * vCoeff1 q r + (K : ℂ) ^ 2 * vCoeff2 q r + (K : ℂ) ^ 3 * vCoeff3 q r‖
        ≤ ‖(K : ℂ) * vCoeff1 q r‖ + ‖(K : ℂ) ^ 2 * vCoeff2 q r‖ + ‖(K : ℂ) ^ 3 * vCoeff3 q r‖ := norm_add3_le _ _ _
      _ = |K| * ‖vCoeff1 q r‖ + |K| ^ 2 * ‖vCoeff2 q r‖ + |K| ^ 3 * ‖vCoeff3 q r‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |K| * 6 + |K| * ((1 / 64) * 30) + |K| * ((1 / 64) ^ 2 * 800) := by
          have h2 : |K| ^ 2 * ‖vCoeff2 q r‖ ≤ |K| * ((1 / 64) * 30) := by rw [sq, mul_assoc]; gcongr; exact hv2_ub r
          have h3 : |K| ^ 3 * ‖vCoeff3 q r‖ ≤ |K| * ((1 / 64) ^ 2 * 800) := by
            rw [show |K| ^ 3 = |K| * (|K| ^ 2) by ring, mul_assoc]; gcongr; exact hv3_ub r
          gcongr; exact hv1_ub r
      _ ≤ 8 * |K| := by linarith [abs_nonneg K]
  have hvA_mem : vApprox3 K q ∈ closedBall 0 1 := by rw [mem_closedBall, dist_zero_right]; linarith
  let polyForce : ZMod 3 → ℂ := fun r =>
    (K : ℂ) * g0 q r + (K : ℂ) ^ 2 * (g1 q r * vCoeff1 q r) +
    (K : ℂ) ^ 3 * (g1 q r * vCoeff2 q r + (1 / 2 : ℂ) * g2 q r * (vCoeff1 q r) ^ 2) +
    (K : ℂ) ^ 4 * (g1 q r * vCoeff3 q r + g2 q r * vCoeff1 q r * vCoeff2 q r + (1 / 6 : ℂ) * g3 q r * (vCoeff1 q r) ^ 3)
  have hforce_rem : ∀ r : ZMod 3, ‖frozenForce K q (vApprox3 K q) r - polyForce r‖ ≤ 3 * 10 ^ 9 * |K| ^ 5 := by
    intro r; set δ := vApprox3 K q r
    have hδ_ub : ‖δ‖ ≤ 8 * |K| := (norm_le_pi_norm _ r).trans hvA_ub
    have htay := complex_sin_taylor3_strip (hph_im r) (by linarith : ‖δ‖ ≤ 1)
    let taylor3 := -(K : ℂ) * (Complex.sin (phase3 r q) + Complex.cos (phase3 r q) * δ -
      (1 / 2 : ℂ) * Complex.sin (phase3 r q) * δ ^ 2 - (1 / 6 : ℂ) * Complex.cos (phase3 r q) * δ ^ 3)
    have h1 : ‖frozenForce K q (vApprox3 K q) r - taylor3‖ ≤ 16 * 8 ^ 4 * |K| ^ 5 := by
      have heq : frozenForce K q (vApprox3 K q) r - taylor3 = -(K : ℂ) * (Complex.sin (phase3 r q + δ) -
          (Complex.sin (phase3 r q) + Complex.cos (phase3 r q) * δ -
            (1 / 2 : ℂ) * Complex.sin (phase3 r q) * δ ^ 2 - (1 / 6 : ℂ) * Complex.cos (phase3 r q) * δ ^ 3)) := by
        dsimp [frozenForce, taylor3, δ]; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      calc |K| * ‖_‖ ≤ |K| * (16 * ‖δ‖ ^ 4) := mul_le_mul_of_nonneg_left htay (abs_nonneg K)
        _ ≤ |K| * (16 * (8 * |K|) ^ 4) := by gcongr
        _ = 16 * 8 ^ 4 * |K| ^ 5 := by ring
    have h2 : ‖taylor3 - polyForce r‖ ≤ 2 * 10 ^ 9 * |K| ^ 5 := by
      have hpoly_id : taylor3 - polyForce r = (K : ℂ) ^ 5 * (
          g2 q r * ((1 / 2 : ℂ) * (vCoeff2 q r) ^ 2 + vCoeff1 q r * vCoeff3 q r +
            (K : ℂ) * vCoeff2 q r * vCoeff3 q r + (1 / 2 : ℂ) * (K : ℂ) ^ 2 * (vCoeff3 q r) ^ 2) +
          (1 / 6 : ℂ) * g3 q r * (3 * (vCoeff1 q r) ^ 2 * vCoeff2 q r +
            (K : ℂ) * (3 * vCoeff1 q r * (vCoeff2 q r) ^ 2 + 3 * (vCoeff1 q r) ^ 2 * vCoeff3 q r) +
            (K : ℂ) ^ 2 * ((vCoeff2 q r) ^ 3 + 6 * vCoeff1 q r * vCoeff2 q r * vCoeff3 q r) +
            (K : ℂ) ^ 3 * (3 * (vCoeff2 q r) ^ 2 * vCoeff3 q r + 3 * vCoeff1 q r * (vCoeff3 q r) ^ 2) +
            (K : ℂ) ^ 4 * (3 * vCoeff2 q r * (vCoeff3 q r) ^ 2) + (K : ℂ) ^ 5 * (vCoeff3 q r) ^ 3)) := by
        dsimp [taylor3, polyForce, δ, vApprox3, g0, g1, g2, g3]; ring
      rw [hpoly_id, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg K) 5)
      exact poly_tail_deg5_bound (hsc16 r).1 (hsc16 r).2 (hv1_ub r) (hv2_ub r) (hv3_ub r)
        (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith [pow_nonneg (abs_nonneg K) 5])
  have hres_step : ‖vApprox3 K q - frozenStep K q (vApprox3 K q)‖ ≤ 4 * 10 ^ 9 * |K| ^ 4 := by
    let p4 : ZMod 3 → ℂ := fun r => (K : ℂ) ^ 4 * projP (fun s => g1 q s * vCoeff3 q s +
      g2 q s * vCoeff1 q s * vCoeff2 q s + (1 / 6 : ℂ) * g3 q s * (vCoeff1 q s) ^ 3) r
    have hpoly_P : ∀ r, -projP polyForce r = vApprox3 K q r - p4 r := by
      intro r; dsimp [polyForce, vApprox3, p4, vCoeff1, vCoeff2, vCoeff3, projP, avg3]; ring
    have h1 : ‖frozenStep K q (vApprox3 K q) - (-projP polyForce)‖ ≤ 3 * 10 ^ 9 * |K| ^ 5 := by
      have heq : frozenStep K q (vApprox3 K q) - (-projP polyForce) =
          -projP (fun r => frozenForce K q (vApprox3 K q) r - polyForce r) := by
        ext r; dsimp [frozenStep, projP, avg3]; ring
      rw [heq, norm_neg]; refine (norm_projP_le _).trans ?_
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; exact hforce_rem
    have h2 : ‖p4‖ ≤ 10 ^ 6 * |K| ^ 4 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro r; dsimp [p4]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ r).trans ((norm_projP_le _).trans ?_))
        (pow_nonneg (abs_nonneg K) 4)
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro s
      calc ‖g1 q s * vCoeff3 q s + g2 q s * vCoeff1 q s * vCoeff2 q s + (1 / 6 : ℂ) * g3 q s * (vCoeff1 q s) ^ 3‖
          ≤ ‖g1 q s * vCoeff3 q s‖ + ‖g2 q s * vCoeff1 q s * vCoeff2 q s‖ + ‖(1 / 6 : ℂ) * g3 q s * (vCoeff1 q s) ^ 3‖ :=
            norm_add3_le _ _ _
        _ = ‖Complex.cos (phase3 s q)‖ * ‖vCoeff3 q s‖ + ‖Complex.sin (phase3 s q)‖ * ‖vCoeff1 q s‖ * ‖vCoeff2 q s‖ +
              (1 / 6) * ‖Complex.cos (phase3 s q)‖ * ‖vCoeff1 q s‖ ^ 3 := by
            dsimp [g1, g2, g3]; simp only [norm_mul, norm_neg, norm_pow, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
        _ ≤ 16 * 800 + 16 * 6 * 30 + (1 / 6) * 16 * 6 ^ 3 := by
            gcongr; exacts [(hsc16 s).2, hv3_ub s, (hsc16 s).1, hv1_ub s, hv2_ub s, (hsc16 s).2, hv1_ub s]
        _ ≤ 10 ^ 6 := by norm_num
    have hsplit : vApprox3 K q - frozenStep K q (vApprox3 K q) =
        p4 - (frozenStep K q (vApprox3 K q) - (-projP polyForce)) := by
      ext r; have hp := hpoly_P r; dsimp at hp ⊢; linear_combination -hp
    have hk54 : |K| ^ 5 ≤ |K| ^ 4 := by
      calc |K| ^ 5 = |K| ^ 4 * |K| := by ring
        _ ≤ |K| ^ 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (abs_nonneg K) 4)
        _ = |K| ^ 4 := mul_one _
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (by linarith [pow_nonneg (abs_nonneg K) 4]))
  obtain ⟨hv_mem, hv_fix⟩ := vFrozen_spec hK hq
  obtain ⟨-, hlip⟩ := frozenStep_maps_and_contracts hK hq
  have hv_dist : ‖vFrozen K q - vApprox3 K q‖ ≤ 8 * 10 ^ 9 * |K| ^ 4 := by
    have h1 : ‖vFrozen K q - vApprox3 K q‖ ≤
        (1 / 2 : ℝ) * ‖vFrozen K q - vApprox3 K q‖ + ‖vApprox3 K q - frozenStep K q (vApprox3 K q)‖ := by
      calc ‖vFrozen K q - vApprox3 K q‖
          = ‖(frozenStep K q (vFrozen K q) - frozenStep K q (vApprox3 K q)) -
              (vApprox3 K q - frozenStep K q (vApprox3 K q))‖ := by rw [hv_fix]; congr 1; abel
        _ ≤ ‖frozenStep K q (vFrozen K q) - frozenStep K q (vApprox3 K q)‖ +
              ‖vApprox3 K q - frozenStep K q (vApprox3 K q)‖ := norm_sub_le _ _
        _ ≤ (16 * |K|) * ‖vFrozen K q - vApprox3 K q‖ + _ := add_le_add (hlip _ hv_mem _ hvA_mem) le_rfl
        _ ≤ (1 / 2 : ℝ) * ‖vFrozen K q - vApprox3 K q‖ + _ :=
              add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) le_rfl
    linarith
  refine ⟨hv_dist.trans (by linarith [pow_nonneg (abs_nonneg K) 4]), fun r => ?_, ?_⟩
  · have hsplit : vFrozen K q r - ((K : ℂ) / 3) * Complex.sin (phase3 r q) =
        (vFrozen K q r - vApprox3 K q r) + (K : ℂ) ^ 2 * vCoeff2 q r + (K : ℂ) ^ 3 * vCoeff3 q r := by
      dsimp [vApprox3]; rw [hv1_eq r]; ring
    rw [hsplit]
    have hk42 : |K| ^ 4 ≤ K ^ 2 := by
      rw [← sq_abs K]
      exact (show |K| ^ 4 = |K| ^ 2 * |K| ^ 2 by ring).trans_le
        ((mul_le_mul_of_nonneg_left (by nlinarith [hK, abs_nonneg K]) (sq_nonneg _)).trans_eq (mul_one _))
    have hk32 : |K| ^ 3 ≤ K ^ 2 := by
      rw [← sq_abs K]
      exact (show |K| ^ 3 = |K| ^ 2 * |K| by ring).trans_le
        ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans_eq (mul_one _))
    calc _ ≤ ‖vFrozen K q r - vApprox3 K q r‖ + ‖(K : ℂ) ^ 2 * vCoeff2 q r‖ + ‖(K : ℂ) ^ 3 * vCoeff3 q r‖ :=
          norm_add3_le _ _ _
      _ ≤ 8 * 10 ^ 9 * |K| ^ 4 + |K| ^ 2 * 30 + |K| ^ 3 * 800 := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          refine add_le_add (add_le_add ((norm_le_pi_norm _ r).trans hv_dist) ?_) ?_
          · gcongr; exact hv2_ub r
          · gcongr; exact hv3_ub r
      _ ≤ 10 ^ 12 * K ^ 2 := by rw [sq_abs]; linarith [sq_nonneg K]
  · have havg_poly : avg3 polyForce = (-(K : ℂ) ^ 3 / 24) * Complex.sin (3 * q) := by
      have hlin : avg3 polyForce = (K : ℂ) * avg3 (g0 q) + (K : ℂ) ^ 2 * avg3 (fun r => g1 q r * vCoeff1 q r) +
          (K : ℂ) ^ 3 * avg3 (fun r => g1 q r * vCoeff2 q r + (1 / 2 : ℂ) * g2 q r * (vCoeff1 q r) ^ 2) +
          (K : ℂ) ^ 4 * avg3 (fun r => g1 q r * vCoeff3 q r + g2 q r * vCoeff1 q r * vCoeff2 q r +
            (1 / 6 : ℂ) * g3 q r * (vCoeff1 q r) ^ 3) := by dsimp [avg3, polyForce]; ring
      rw [hlin, hdeg1, hdeg2, hdeg3, hdeg4]; ring
    rw [← havg_poly]
    have hdiff_force : ∀ r, ‖frozenForce K q (vFrozen K q) r - frozenForce K q (vApprox3 K q) r‖ ≤
        128 * 10 ^ 9 * |K| ^ 5 := by
      intro r; rw [mem_closedBall, dist_zero_right] at hv_mem hvA_mem; dsimp [frozenForce]
      rw [show -(K : ℂ) * Complex.sin (phase3 r q + vFrozen K q r) - -(K : ℂ) * Complex.sin (phase3 r q + vApprox3 K q r) =
        -(K : ℂ) * (Complex.sin (phase3 r q + vFrozen K q r) - Complex.sin (phase3 r q + vApprox3 K q r)) by ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hlip_s := complex_sin_lipschitz_strip (hph_im r)
        ((norm_le_pi_norm _ r).trans hv_mem) ((norm_le_pi_norm _ r).trans hvA_mem)
      have hvr_d : ‖vFrozen K q r - vApprox3 K q r‖ ≤ 8 * 10 ^ 9 * |K| ^ 4 := (norm_le_pi_norm _ r).trans hv_dist
      calc |K| * ‖_‖ ≤ |K| * (16 * ‖vFrozen K q r - vApprox3 K q r‖) := mul_le_mul_of_nonneg_left hlip_s (abs_nonneg K)
        _ ≤ |K| * (16 * (8 * 10 ^ 9 * |K| ^ 4)) := by gcongr
        _ = 128 * 10 ^ 9 * |K| ^ 5 := by ring
    have havg_bound : ∀ u v : ZMod 3 → ℂ, ∀ M : ℝ, (∀ r, ‖u r - v r‖ ≤ M) → ‖avg3 u - avg3 v‖ ≤ M := by
      intro u v M hM
      rw [show avg3 u - avg3 v = ((u 0 - v 0) + (u 1 - v 1) + (u 2 - v 2)) / 3 by dsimp [avg3]; ring,
        norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
      linarith [norm_add3_le (u 0 - v 0) (u 1 - v 1) (u 2 - v 2), hM 0, hM 1, hM 2]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (avg3 (frozenForce K q (vApprox3 K q))) _).trans
      ((add_le_add (havg_bound _ _ _ hdiff_force) (havg_bound _ _ _ hforce_rem)).trans
        (by linarith [pow_nonneg (abs_nonneg K) 5]))

/-! ## 3. Holomorphicity of `vFrozen K` on `{ |Im q| < 1 }` and Cauchy derivative bounds -/

theorem vFrozen_differentiableOn_and_deriv_bounds :
    ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ {K : ℝ}, |K| ≤ 1 / 64 →
      let U : Set ℂ := { q : ℂ | |q.im| < 1 }
      (∀ r : ZMod 3, DifferentiableOn ℂ (fun q => vFrozen K q r) U) ∧
      ∀ {q : ℂ}, |q.im| ≤ 1 / 2 →
        (∀ r : ZMod 3, ‖deriv (fun z => vFrozen K z r) q‖ ≤ 64 * |K|) ∧
        (∀ r : ZMod 3,
          ‖deriv (fun z => vFrozen K z r) q - ((K : ℂ) / 3) * Complex.cos (phase3 r q)‖ ≤ C_d * K ^ 2) ∧
        ‖deriv (fun z => avg3 (frozenForce K z (vFrozen K z))) q -
          (-(K : ℂ) ^ 3 / 8) * Complex.cos (3 * q)‖ ≤ C_d * |K| ^ 5 := by
  obtain ⟨C_f, hCf_nn, hcubic⟩ := vFrozen_cubic_mean_bound
  refine ⟨4 * C_f + 64, by positivity, ?_⟩
  intro K hK U
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  let F : ℕ → ℂ → ZMod 3 → ℂ := fun n q => (frozenStep K q)^[n] 0
  have hF_succ : ∀ (n : ℕ) (q : ℂ), F (n + 1) q = frozenStep K q (F n q) := fun n q => by
    dsimp only [F]; exact Function.iterate_succ_apply' _ _ _
  have hF_mem : ∀ n : ℕ, ∀ {q : ℂ}, |q.im| ≤ 1 → F n q ∈ closedBall 0 1 := by
    intro n; induction n with
    | zero => intro q _; exact mem_closedBall_self zero_le_one
    | succ n ih => intro q hq; rw [hF_succ]; exact (frozenStep_maps_and_contracts hK hq).1 (ih hq)
  have hF_diff : ∀ n : ℕ, ∀ r : ZMod 3, DifferentiableOn ℂ (fun q => F n q r) U := by
    intro n; induction n with
    | zero => intro r; exact differentiableOn_const 0
    | succ n ih =>
        intro r
        have hf_diff : ∀ s : ZMod 3, DifferentiableOn ℂ (fun q => frozenForce K q (F n q) s) U := by
          intro s; unfold frozenForce phase3
          exact ((((differentiableOn_const _).add differentiableOn_id).add (ih s)).csin).const_mul (-(K : ℂ))
        have havg_diff : DifferentiableOn ℂ (fun q => avg3 (frozenForce K q (F n q))) U := by
          unfold avg3; exact (((hf_diff 0).add (hf_diff 1)).add (hf_diff 2)).div_const (3 : ℂ)
        have hstep_eq : (fun q => F (n + 1) q r) = (fun q => -projP (frozenForce K q (F n q)) r) := by
          ext q; rw [hF_succ]; rfl
        rw [hstep_eq]; unfold projP; exact (((hf_diff r).sub havg_diff).div_const (3 : ℂ)).neg
  have hF_unif : ∀ r : ZMod 3, TendstoUniformlyOn (fun n q => F n q r) (fun q => vFrozen K q r) atTop U := by
    intro r; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hpow0.eventually (gt_mem_nhds hε)] with n hn q hqU
    have hq1 : |q.im| ≤ 1 := le_of_lt hqU
    have hdist : ∀ m : ℕ, ‖vFrozen K q - F m q‖ ≤ (1 / 2 : ℝ) ^ m := by
      intro m; induction m with
      | zero =>
          simp only [F, Function.iterate_zero_apply, sub_zero, pow_zero]
          have hm := (vFrozen_spec hK hq1).1; rwa [mem_closedBall, dist_zero_right] at hm
      | succ m ihm =>
          rw [pow_succ, mul_comm _ (1 / 2 : ℝ)]
          have heq_s : vFrozen K q - F (m + 1) q =
              frozenStep K q (vFrozen K q) - frozenStep K q (F m q) := by
            rw [hF_succ, (vFrozen_spec hK hq1).2]
          rw [heq_s]
          exact ((frozenStep_maps_and_contracts hK hq1).2 _ (vFrozen_spec hK hq1).1 _ (hF_mem m hq1)).trans
            (mul_le_mul (by linarith) ihm (norm_nonneg _) (by norm_num))
    rw [dist_eq_norm]; exact lt_of_le_of_lt ((norm_le_pi_norm _ r).trans (hdist n)) hn
  have hv_diff : ∀ r : ZMod 3, DifferentiableOn ℂ (fun q => vFrozen K q r) U := fun r =>
    (hF_unif r).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => hF_diff n r) hU_open
  have hcauchy : ∀ {g : ℂ → ℂ} {q : ℂ} {M : ℝ}, |q.im| ≤ 1 / 2 →
      DifferentiableOn ℂ g U → (∀ z : ℂ, |z.im| ≤ 1 → ‖g z‖ ≤ M) → ‖deriv g q‖ ≤ 4 * M := by
    intro g q M hq hg hM
    have hsub : closedBall q (1 / 4 : ℝ) ⊆ U := by
      intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
      have him : |(z - q).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hz
      have hzim : |z.im| ≤ 3 / 4 := by
        have := abs_add_le (z - q).im q.im; rw [show (z - q).im + q.im = z.im by simp] at this; linarith
      exact lt_of_le_of_lt hzim (by norm_num)
    rw [← Complex.cderiv_eq_deriv hU_open hg (by norm_num : (0 : ℝ) < 1 / 4) hsub]
    calc ‖Complex.cderiv (1 / 4 : ℝ) g q‖
        ≤ M / (1 / 4 : ℝ) := Complex.norm_cderiv_le (by norm_num) fun z hz =>
          hM z (le_of_lt (hsub (sphere_subset_closedBall hz)))
      _ = 4 * M := by ring
  refine ⟨hv_diff, fun {q} hq => ⟨fun r => ?_, fun r => ?_, ?_⟩⟩
  · have h := hcauchy hq (hv_diff r) fun z hz => (norm_le_pi_norm _ r).trans (norm_vFrozen_le hK hz)
    linarith
  · let g : ℂ → ℂ := fun z => vFrozen K z r - ((K : ℂ) / 3) * Complex.sin (phase3 r z)
    have hsin_d : ∀ z : ℂ, HasDerivAt (fun w => ((K : ℂ) / 3) * Complex.sin (phase3 r w))
        (((K : ℂ) / 3) * Complex.cos (phase3 r z)) z := fun z => by
      unfold phase3; simpa using (((hasDerivAt_id z).const_add _).csin).const_mul ((K : ℂ) / 3)
    have hg_diff : DifferentiableOn ℂ g U :=
      (hv_diff r).sub fun z _ => (hsin_d z).differentiableAt.differentiableWithinAt
    have hv_at : DifferentiableAt ℂ (fun z => vFrozen K z r) q :=
      (hv_diff r).differentiableAt (hU_open.mem_nhds (lt_of_le_of_lt hq (by norm_num)))
    rw [← (hv_at.hasDerivAt.sub (hsin_d q)).deriv]
    exact (hcauchy hq hg_diff fun z hz => (hcubic hK hz).2.1 r).trans (by nlinarith [sq_nonneg K])
  · let g : ℂ → ℂ := fun z => avg3 (frozenForce K z (vFrozen K z)) - (-(K : ℂ) ^ 3 / 24) * Complex.sin (3 * z)
    have hforce_diff : DifferentiableOn ℂ (fun z => avg3 (frozenForce K z (vFrozen K z))) U := by
      have hf : ∀ s : ZMod 3, DifferentiableOn ℂ (fun z => frozenForce K z (vFrozen K z) s) U := by
        intro s; unfold frozenForce phase3
        exact ((((differentiableOn_const _).add differentiableOn_id).add (hv_diff s)).csin).const_mul _
      unfold avg3; exact (((hf 0).add (hf 1)).add (hf 2)).div_const (3 : ℂ)
    have hsin3_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ => (-(K : ℂ) ^ 3 / 24) * Complex.sin (3 * w))
        ((-(K : ℂ) ^ 3 / 8) * Complex.cos (3 * z)) z := fun z => by
      have h1 : HasDerivAt (fun w : ℂ => (3 : ℂ) * w) (3 : ℂ) z := by simpa using (hasDerivAt_id z).const_mul (3 : ℂ)
      exact ((h1.csin).const_mul (-(K : ℂ) ^ 3 / 24)).congr_deriv (by ring)
    have hg_diff : DifferentiableOn ℂ g U :=
      hforce_diff.sub fun z _ => (hsin3_d z).differentiableAt.differentiableWithinAt
    have hf_at : DifferentiableAt ℂ (fun z => avg3 (frozenForce K z (vFrozen K z))) q :=
      hforce_diff.differentiableAt (hU_open.mem_nhds (lt_of_le_of_lt hq (by norm_num)))
    rw [← (hf_at.hasDerivAt.sub (hsin3_d q)).deriv]
    exact (hcauchy hq hg_diff fun z hz => (hcubic hK hz).2.2).trans (by nlinarith [pow_nonneg (abs_nonneg K) 5])

end R01
end Splitting
end SmallParameterStandardMap
