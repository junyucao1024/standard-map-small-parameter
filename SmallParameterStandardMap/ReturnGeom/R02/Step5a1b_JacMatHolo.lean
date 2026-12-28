module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5a1a_KAMFrameAndTaylor

@[expose] public section

/-!
# `R02` Stage 5a1b: Single Quadratic KAM Newton Step

Builds on `Step5a1a_KAMFrameAndTaylor` to prove `kam_newton_step` (`R02` Sec 6, L249–255):
one quadratic Newton step shrinking `strip r` to `strip (r - 4 δ)` with `O(e / δ⁴)` value correction,
`O(e / δ⁵)` derivative correction, and `O(e² / δ⁸)` new conjugacy error.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

lemma stripHolomorphic_const_val (c : ℂ) (r : ℝ) : StripHolomorphic (fun _ => c) r :=
  ⟨differentiableOn_const c, fun _ _ => rfl, ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl⟩⟩

lemma stripHolomorphic_shiftα {f : ℂ → ℂ} {s : ℝ} (hf : StripHolomorphic f s) :
    StripHolomorphic (fun t => f (t + (Real.sqrt 2 : ℂ))) s := by
  refine ⟨hf.differentiableOn.comp (differentiableOn_id.add (differentiableOn_const _))
    (fun t ht => add_ofReal_mem_strip ht (Real.sqrt 2)), fun t ht => ?_, ?_⟩
  · rw [show t + 1 + (Real.sqrt 2 : ℂ) = t + (Real.sqrt 2 : ℂ) + 1 by ring]
    exact hf.periodic (t + (Real.sqrt 2 : ℂ)) (add_ofReal_mem_strip ht (Real.sqrt 2))
  · obtain ⟨M, hM, hb⟩ := hf.bounded
    exact ⟨M, hM, fun t ht => hb (t + (Real.sqrt 2 : ℂ)) (add_ofReal_mem_strip ht (Real.sqrt 2))⟩

lemma isRealOnReals_shiftα {f : ℂ → ℂ} (hf : IsRealOnReals f) :
    IsRealOnReals (fun t => f (t + (Real.sqrt 2 : ℂ))) := fun x => by
  dsimp only; rw [← Complex.ofReal_add]; exact hf (x + Real.sqrt 2)

/-- Holomorphy, `1`-periodicity, and realness of `t ↦ jacMat G (K t) 0 1` on `strip r`, proved
directly via uniform difference quotients + `complex_taylor_quad_2d` + `differentiableOn_of_tendstoUniformlyOn_deriv`. -/
lemma jacMat_G01_stripHolomorphic {r₀ R_z M_1 r : ℝ} (hr₀ : 0 < r₀) (hRz : 0 < R_z)
    (hM1 : 0 < M_1) (hr : 0 < r)
    {G : ℂ × ℂ → ℂ × ℂ} {K : ℂ → ℂ × ℂ}
    (hG_diff : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 2 * r₀ ∧ ‖p.2‖ < R_z })
    (hG_per : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2))
    (hG_real : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → p.1.im = 0 → p.2.im = 0 →
      (G p).1.im = 0 ∧ (G p).2.im = 0)
    (hG_fd : ∀ p : ℂ × ℂ, |p.1.im| < 2 * r₀ → ‖p.2‖ < R_z → ‖fderiv ℂ G p‖ ≤ M_1)
    (hK_diff : DifferentiableOn ℂ K (strip r))
    (hK_per : ∀ t ∈ strip r, K (t + 1) = ((K t).1 + 1, (K t).2))
    (hK_real : IsRealOnReals (fun t => (K t).1) ∧ IsRealOnReals (fun t => (K t).2))
    (hK_in : ∀ t ∈ strip r, |(K t).1.im| ≤ (3 / 2 : ℝ) * r₀ ∧ ‖(K t).2‖ ≤ R_z / 2) :
    StripHolomorphic (fun t => jacMat G (K t) 0 1) r ∧
    IsRealOnReals (fun t => jacMat G (K t) 0 1) := by
  set ρ_G : ℝ := min (r₀ / 2) (R_z / 2)
  have hρG_pos : 0 < ρ_G := lt_min (by positivity) (by positivity)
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
  -- Uniform difference quotients `h_n(t) = ((G (K t + (0, ε_n))).1 - (G (K t)).1) / ε_n`
  let eps : ℕ → ℝ := fun n => ρ_G / (4 * ((n : ℝ) + 1))
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_le : ∀ n, eps n ≤ ρ_G / 4 := fun n => by
    dsimp [eps]; exact div_le_div_of_nonneg_left hρG_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let hq : ℕ → ℂ → ℂ := fun n t =>
    ((G ((K t).1, (K t).2 + (eps n : ℂ))).1 - (G (K t)).1) / (eps n : ℂ)
  have hq_diff : ∀ n, DifferentiableOn ℂ (hq n) (strip r) := fun n => by
    have hshift : DifferentiableOn ℂ (fun t => ((K t).1, (K t).2 + (eps n : ℂ))) (strip r) :=
      (differentiableOn_fst.comp hK_diff (mapsTo_univ _ _)).prodMk
        ((differentiableOn_snd.comp hK_diff (mapsTo_univ _ _)).add (differentiableOn_const _))
    have hmaps : MapsTo (fun t => ((K t).1, (K t).2 + (eps n : ℂ))) (strip r) Ω := fun t ht =>
      hK_ball t ht (by
        rw [mem_ball, dist_eq_norm]
        have hsub : ((K t).1, (K t).2 + (eps n : ℂ)) - K t = (0, (eps n : ℂ)) := by ext <;> simp
        rw [hsub, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heps_pos n),
          max_eq_right (heps_pos n).le]
        linarith [heps_le n])
    exact (((differentiableOn_fst.comp (hG_diff.comp hshift hmaps) (mapsTo_univ _ _)).sub
      (differentiableOn_fst.comp (hG_diff.comp hK_diff (fun t ht => hK_Ω t ht)) (mapsTo_univ _ _))).div_const _)
  have hq_err : ∀ n, ∀ t ∈ strip r, ‖hq n t - jacMat G (K t) 0 1‖ ≤ (8 * M_1 / ρ_G) * eps n := fun n t ht => by
    set v : ℂ × ℂ := (0, (eps n : ℂ))
    have hvn : ‖v‖ = eps n := by
      simp [v, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heps_pos n), (heps_pos n).le]
    have hT := complex_taylor_quad_2d (G := G) (p := K t) (v := v) (ρ := ρ_G) (M_1 := M_1)
      hρG_pos hM1.le (by rw [hvn]; exact heps_le n)
      (hG_diff.mono (hK_ball t ht)) (fun q hq => hG_fd q (hK_ball t ht hq).1 (hK_ball t ht hq).2)
    have hne : (eps n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heps_pos n).ne'
    have hrew : hq n t - jacMat G (K t) 0 1 =
        (G (K t + v) - G (K t) - fderiv ℂ G (K t) v).1 / (eps n : ℂ) := by
      have hv_sm : fderiv ℂ G (K t) v = (eps n : ℂ) • fderiv ℂ G (K t) (0, 1) := by
        have hv1 : v = (eps n : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp [v]
        rw [hv1, map_smul]
      have hKv : K t + v = ((K t).1, (K t).2 + (eps n : ℂ)) := by ext <;> simp [v]
      rw [hKv, hv_sm]
      dsimp [hq, jacMat]; field_simp [hne]
    rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heps_pos n)]
    have h1 := (le_max_left _ _).trans hT
    rw [hvn] at h1
    calc ‖(G (K t + v) - G (K t) - fderiv ℂ G (K t) v).1‖ / eps n
        ≤ ((8 * M_1 / ρ_G) * eps n ^ 2) / eps n := div_le_div_of_nonneg_right h1 (heps_pos n).le
      _ = (8 * M_1 / ρ_G) * eps n := by field_simp [(heps_pos n).ne']
  -- Differentiability on every `ball t₀ δ_t ⊆ strip r` via Cauchy completeness of `deriv (hq n)`
  have hdiff : DifferentiableOn ℂ (fun t => jacMat G (K t) 0 1) (strip r) := by
    intro t₀ ht₀
    set δ_t : ℝ := (r - |t₀.im|) / 3
    have hδt_pos : 0 < δ_t := by dsimp [δ_t]; linarith [mem_strip.mp ht₀]
    have hball_sub : ∀ z ∈ ball t₀ δ_t, closedBall z δ_t ⊆ strip r := fun z hz w hw => by
      rw [mem_ball, dist_eq_norm] at hz; rw [mem_closedBall, dist_eq_norm] at hw; rw [mem_strip]
      have h1 : |z.im - t₀.im| < δ_t := (Complex.abs_im_le_norm _).trans_lt hz
      have h2 : |w.im - z.im| ≤ δ_t := (Complex.abs_im_le_norm _).trans hw
      have ht1 := abs_add_le (w.im - z.im) (z.im - t₀.im)
      have ht2 := abs_add_le (w.im - t₀.im) t₀.im
      rw [sub_add_sub_cancel] at ht1; rw [sub_add_cancel] at ht2
      dsimp [δ_t] at h1 h2; linarith [mem_strip.mp ht₀]
    -- Telescoping subsequence `k ↦ hq (2 ^ k - 1)` has summable `C⁰` and `C¹` increments on `ball t₀ δ_t`
    let subseq : ℕ → ℂ → ℂ := fun k => hq (2 ^ k)
    have hinc : ∀ k, ∀ z ∈ strip r, ‖subseq (k + 1) z - subseq k z‖ ≤ (4 * M_1) * (2 : ℝ)⁻¹ ^ k := fun k z hz => by
      have h1 := hq_err (2 ^ (k + 1)) z hz
      have h2 := hq_err (2 ^ k) z hz
      have htri := norm_sub_le (subseq (k + 1) z - jacMat G (K z) 0 1) (subseq k z - jacMat G (K z) 0 1)
      rw [sub_sub_sub_cancel_right] at htri
      have he1 : eps (2 ^ (k + 1)) ≤ ρ_G / (4 * (2 : ℝ) ^ k) := by
        dsimp [eps]; refine div_le_div_of_nonneg_left hρG_pos.le (by positivity) ?_
        have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        push_cast; linarith
      have he2 : eps (2 ^ k) ≤ ρ_G / (4 * (2 : ℝ) ^ k) := by
        dsimp [eps]; refine div_le_div_of_nonneg_left hρG_pos.le (by positivity) ?_
        push_cast; linarith
      have hmul1 : (8 * M_1 / ρ_G) * (ρ_G / (4 * (2 : ℝ) ^ k)) = 2 * M_1 * (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow]; field_simp [hρG_pos.ne']; ring
      have ha1 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 8 * M_1 / ρ_G)
      have ha2 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 8 * M_1 / ρ_G)
      linarith
    have hder_inc : ∀ k, ∀ z ∈ ball t₀ δ_t,
        ‖deriv (subseq (k + 1)) z - deriv (subseq k) z‖ ≤ (4 * M_1 / δ_t) * (2 : ℝ)⁻¹ ^ k := fun k z hz => by
      have hsub := hball_sub z hz
      have hd_sub : DifferentiableOn ℂ (fun w => subseq (k + 1) w - subseq k w) (strip r) :=
        (hq_diff _).sub (hq_diff _)
      have hder_eq : deriv (fun w => subseq (k + 1) w - subseq k w) z =
          deriv (subseq (k + 1)) z - deriv (subseq k) z :=
        ((hq_diff _).differentiableAt ((isOpen_strip r).mem_nhds (hsub (mem_closedBall_self hδt_pos.le)))).hasDerivAt.sub
          ((hq_diff _).differentiableAt ((isOpen_strip r).mem_nhds (hsub (mem_closedBall_self hδt_pos.le)))).hasDerivAt |>.deriv
      rw [← hder_eq]
      have hc := norm_deriv_le_of_closedBall hd_sub hδt_pos hsub (fun w hw => hinc k w (hsub hw))
      exact hc.trans_eq (by ring)
    have hsum : Summable (fun k : ℕ => (4 * M_1 / δ_t) * (2 : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hder_unif := tendstoUniformlyOn_telescope (f := fun k => deriv (subseq k)) hsum hder_inc
    have hpt : ∀ z ∈ ball t₀ δ_t, Tendsto (fun k => subseq k z) atTop (𝓝 (jacMat G (K z) 0 1)) := fun z hz => by
      have hz_s : z ∈ strip r := hball_sub z hz (mem_closedBall_self hδt_pos.le)
      rw [Metric.tendsto_atTop]
      intro η hη
      have hgeo : Tendsto (fun k : ℕ => (2 * M_1) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (2 * M_1)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeo) η hη
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hek : eps (2 ^ k) ≤ ρ_G / (4 * (2 : ℝ) ^ k) := by
        dsimp [eps]; refine div_le_div_of_nonneg_left hρG_pos.le (by positivity) ?_; push_cast; linarith
      have h1 := (hq_err (2 ^ k) z hz_s).trans (mul_le_mul_of_nonneg_left hek (by positivity))
      have hmul : (8 * M_1 / ρ_G) * (ρ_G / (4 * (2 : ℝ) ^ k)) = 2 * M_1 * (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow]; field_simp [hρG_pos.ne']; ring
      have h2 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith
    have hlim := (differentiableOn_of_tendstoUniformlyOn_deriv isOpen_ball
      (fun k => (hq_diff (2 ^ k)).mono (fun z hz => hball_sub z hz (mem_closedBall_self hδt_pos.le)))
      hpt hder_unif).1
    exact (hlim.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδt_pos))).differentiableWithinAt
  -- 1-periodicity, boundedness, and realness
  have hper : StripPeriodic (fun t => jacMat G (K t) 0 1) r := fun t ht => by
    dsimp only; rw [hK_per t ht]
    have hev : (fun q : ℂ × ℂ => G (q + ((1 : ℂ), (0 : ℂ)))) =ᶠ[𝓝 (K t)] (fun q => G q + ((1 : ℂ), (0 : ℂ))) := by
      filter_upwards [hΩ_open.mem_nhds (hK_Ω t ht)] with q hq
      have h1 := hG_per q hq.1 hq.2
      rw [show q + ((1 : ℂ), (0 : ℂ)) = (q.1 + 1, q.2) by ext <;> simp, h1]; ext <;> simp
    have hKt1 : K t + ((1 : ℂ), (0 : ℂ)) ∈ Ω := ⟨by simpa using (hK_Ω t ht).1, by simpa using (hK_Ω t ht).2⟩
    have hG1 := (hG_diff.differentiableAt (hΩ_open.mem_nhds hKt1)).hasFDerivAt
    have hfd1 := hG1.comp (K t) ((hasFDerivAt_id (K t)).add_const ((1 : ℂ), (0 : ℂ)))
    have hG0 := (hG_diff.differentiableAt (hΩ_open.mem_nhds (hK_Ω t ht))).hasFDerivAt
    have hfd2 := hG0.add_const ((1 : ℂ), (0 : ℂ))
    have hfeq : fderiv ℂ G ((K t).1 + 1, (K t).2) = fderiv ℂ G (K t) := by
      have hkt_eq : ((K t).1 + 1, (K t).2) = K t + ((1 : ℂ), (0 : ℂ)) := by ext <;> simp
      have h1 : fderiv ℂ (fun q : ℂ × ℂ => G (q + ((1 : ℂ), (0 : ℂ)))) (K t) =
          fderiv ℂ G (K t + ((1 : ℂ), (0 : ℂ))) := by simpa [Function.comp_def] using hfd1.fderiv
      have h2 : fderiv ℂ (fun q : ℂ × ℂ => G q + ((1 : ℂ), (0 : ℂ))) (K t) = fderiv ℂ G (K t) := hfd2.fderiv
      rw [hkt_eq, ← h1, hev.fderiv_eq, h2]
    unfold jacMat; rw [hfeq]
  have hbd : StripBounded (fun t => jacMat G (K t) 0 1) r :=
    ⟨M_1, hM1.le, fun t ht => by
      have h1 := (le_max_left _ _).trans ((fderiv ℂ G (K t)).le_opNorm ((0 : ℂ), (1 : ℂ)))
      have h2 := hG_fd (K t) (hK_Ω t ht).1 (hK_Ω t ht).2
      simpa [jacMat] using h1.trans (by simpa using h2)⟩
  have hreal : IsRealOnReals (fun t => jacMat G (K t) 0 1) := by
    refine IsRealOnReals.of_tendsto (f := fun n t => hq n t) (fun n x => ?_) (fun x => ?_)
    · have hΩ := hK_Ω (x : ℂ) (ofReal_mem_strip hr x)
      have hΩ2 : ((K (x : ℂ)).1, (K (x : ℂ)).2 + (eps n : ℂ)) ∈ Ω :=
        hK_ball (x : ℂ) (ofReal_mem_strip hr x) (by
          rw [mem_ball, dist_eq_norm]
          have hsub : ((K (x : ℂ)).1, (K (x : ℂ)).2 + (eps n : ℂ)) - K (x : ℂ) = (0, (eps n : ℂ)) := by ext <;> simp
          rw [hsub, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heps_pos n),
            max_eq_right (heps_pos n).le]
          linarith [heps_le n])
      have h1 := (hG_real _ hΩ2.1 hΩ2.2 (hK_real.1 x) (by simp [hK_real.2 x])).1
      have h2 := (hG_real _ hΩ.1 hΩ.2 (hK_real.1 x) (hK_real.2 x)).1
      dsimp [hq]; rw [Complex.div_ofReal_im, Complex.sub_im, h1, h2, sub_self, zero_div]
    · rw [Metric.tendsto_atTop]
      intro η hη
      have h0 : Tendsto (fun n : ℕ => (8 * M_1 / ρ_G) * eps n) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := hinv.const_mul (2 * M_1)
        rw [mul_zero] at h1
        refine h1.congr fun n => ?_
        dsimp [eps]; field_simp [hρG_pos.ne']; ring
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) η hη
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hq_err n (x : ℂ) (ofReal_mem_strip hr x)
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      linarith
  exact ⟨⟨hdiff, hper, hbd⟩, hreal⟩

end SmallParameterStandardMap.ReturnGeom.R02
