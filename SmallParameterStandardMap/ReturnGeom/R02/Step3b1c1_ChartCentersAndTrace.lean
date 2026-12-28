module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b1b_HalfFlightSpeed

@[expose] public section

/-!
# `R02` Stage 3b1c1: Slow-Chart Proximity, Chart Centers, and Saddle 3-Cycle Trace

Provides the clean geometric building blocks bridging `Step3b1b_HalfFlightSpeed` to
`IsSymmetricConnectionData`:
1. `P_K_add_two_pi_int` and `radToSlow_close_of_PK`: uniform proximity of `radToSlow (K k) (X, p)`
   to `(Q, Y)` from `R02` (1) bounds `|X - Q| ≤ δ` and `|(p - P_K k X) / aScale k - Y| ≤ δ`.
2. `sigmaCan_fixed_eq_zero`, `sigmaCan_ball64_to_ball32`, and `psiChart12_zero_eq`:
   `Ψ 1 (0, 0) = (ω, 0)` and `Ψ 2 (0, 0) = (2ω, 0)` for small `K`.
3. `cocycleProd3_trace_shift` and `trace_saddle_slowToRad_z2`: exact trace
   `exp (hSaddle (K k)) + exp (-hSaddle (K k))` at `radianToTorus (slowToRad (K k) (2ω, 0))`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. `radToSlow` proximity helper and `sigmaCan` fixed-point uniqueness -/

lemma P_K_add_two_pi_int (k X : ℝ) (n : ℤ) :
    P_K k (X + (n : ℝ) * (2 * Real.pi)) = P_K k X := by
  unfold P_K
  have h1 : X + (n : ℝ) * (2 * Real.pi) + ω = (X + ω) + (n : ℝ) * (2 * Real.pi) := by ring
  have h2 : X + (n : ℝ) * (2 * Real.pi) - ω = (X - ω) + (n : ℝ) * (2 * Real.pi) := by ring
  rw [h1, h2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma radToSlow_close_of_PK {k X p Q Y δ : ℝ}
    (hk0 : 0 < k) (hK_inv : K k ≤ kMaxInv 5)
    (hX : |X - Q| ≤ δ) (hp : |(p - P_K k X) / aScale k - Y| ≤ δ) (hY : |Y| ≤ 2) :
    ‖radToSlow (K k) ((X : ℂ), (p : ℂ)) - ((Q : ℂ), (Y : ℂ))‖ ≤
      4 * δ + 400 * Real.sqrt (K k) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have ha0 : 0 < aScale k := by rw [← aOfK_K_eq_aScale]; exact aOfK_pos hK0
  have hKa_inv5 : |K| ≤ kMaxInv 5 := by rwa [abs_of_pos hK0]
  have hKa_inv0 : |K| ≤ kMaxInv 0 := hKa_inv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs2 : |K| ≤ kMaxSlow 2 :=
    (hKa_inv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hK_e1 : |K| ≤ (1 / 4 : ℝ) * Real.exp (-1) := by
    have h1 : |K| ≤ kMaxInv 0 := hKa_inv0
    unfold kMaxInv at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
  have hK_le1 : K ≤ 1 := by
    have : K ≤ (1 / 4 : ℝ) * Real.exp (-1) := by rwa [abs_of_pos hK0] at hK_e1
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hK_le_sq : K ≤ Real.sqrt K := by
    have h1 : K ^ 2 ≤ K := by nlinarith
    calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK0.le).symm
      _ ≤ Real.sqrt K := Real.sqrt_le_sqrt h1
  set q := φSlowInv K (X : ℂ)
  have hq_im : q.im = 0 := φSlowInv_real_im hKa_inv0
  have hq_eq_re : q = (q.re : ℂ) := Complex.ext rfl (by simpa using hq_im)
  have hq_spec := φSlowInv_spec (ρ := 0) le_rfl (by simp : |(X : ℂ).im| ≤ 0) hKa_inv0
  have hq_im0 : |q.im| ≤ 0 := by rw [hq_im, abs_zero]
  have hξ_bd : ‖ξSlow K q‖ ≤ (8 / 9 : ℝ) * K := by
    have h1 := norm_ξSlow_le (ρ := 0) (q := q) hq_im0 (hKs2.trans (by unfold kMaxSlow; gcongr; norm_num))
    simpa [abs_of_pos hK0, Real.exp_zero] using h1
  have hq_sub_X : ‖q - (X : ℂ)‖ ≤ K := by
    have heq : q - (X : ℂ) = -ξSlow K q := by
      have hφ : q + ξSlow K q = (X : ℂ) := hq_spec.2
      linear_combination hφ
    rw [heq, norm_neg]; linarith
  have hq_sub_Q : ‖q - (Q : ℂ)‖ ≤ δ + K := by
    have ht := norm_add_le (q - (X : ℂ)) ((X : ℂ) - (Q : ℂ))
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    linarith
  have hφ'_sub : ‖deriv (φSlow K) q - 1‖ ≤ 8 * K := by
    have hq_in : q ∈ strip (2 - 1) := by rw [mem_strip, hq_im]; norm_num
    have hd := norm_deriv_ξSlow_le (ρ := 2) (δ := 1) (by norm_num) hq_in hKs2
    rw [deriv_φSlow_eq (by rw [mem_strip, hq_im]; norm_num) hKs2, add_sub_cancel_left]
    rw [abs_of_pos hK0] at hd
    have he2 : Real.exp 2 < 9 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]; nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos 2]
  have hL_real : (LSlow K q).im = 0 := by
    rw [hq_eq_re]; exact LSlow_real_im (hKs2.trans (by unfold kMaxSlow; gcongr; norm_num))
  have hL_PK : |(LSlow K q).re - P_K k X| ≤ 100 * K ^ 2 := by
    have h1 := abs_LSlow_re_sub_PK_le (k := k) (q := q.re) hK_e1
    rw [← hq_eq_re, hq_spec.2, Complex.ofReal_re, abs_of_pos hK0] at h1
    exact h1
  have hK2_div_a : K ^ 2 / aScale k ≤ 3 * Real.sqrt K := by
    have ha_sq : aScale k ^ 2 = K ^ 3 / 8 := by rw [← aOfK_K_eq_aScale]; exact aOfK_sq hK0.le
    have hsq : (K ^ 2 / aScale k) ^ 2 = 8 * K := by
      rw [div_pow, ha_sq]; field_simp [hK0.ne']
    have hle : (K ^ 2 / aScale k) ^ 2 ≤ (3 * Real.sqrt K) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt hK0.le]; nlinarith
    nlinarith [div_nonneg (sq_nonneg K) ha0.le, Real.sqrt_nonneg K]
  have hp_L_norm : ‖((p : ℂ) - LSlow K q) / (aOfK K : ℂ) - (Y : ℂ)‖ ≤ δ + 300 * Real.sqrt K := by
    have hL_eq : LSlow K q = ((LSlow K q).re : ℂ) := Complex.ext rfl (by simpa using hL_real)
    rw [hL_eq, aOfK_K_eq_aScale, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hsp : (p - (LSlow K q).re) / aScale k - Y =
        ((p - P_K k X) / aScale k - Y) + (P_K k X - (LSlow K q).re) / aScale k := by
      field_simp [ha0.ne']; ring
    rw [hsp]
    have h2 : |(P_K k X - (LSlow K q).re) / aScale k| ≤ 300 * Real.sqrt K := by
      rw [abs_div, abs_of_pos ha0, abs_sub_comm]
      calc |(LSlow K q).re - P_K k X| / aScale k ≤ (100 * K ^ 2) / aScale k :=
            div_le_div_of_nonneg_right hL_PK ha0.le
        _ = 100 * (K ^ 2 / aScale k) := by ring
        _ ≤ 100 * (3 * Real.sqrt K) := mul_le_mul_of_nonneg_left hK2_div_a (by norm_num)
        _ = 300 * Real.sqrt K := by ring
    exact (abs_add_le _ _).trans (add_le_add hp h2)
  have hY_diff : ‖deriv (φSlow K) q * ((p : ℂ) - LSlow K q) / (aOfK K : ℂ) - (Y : ℂ)‖ ≤
      4 * δ + 400 * Real.sqrt K := by
    set w : ℂ := ((p : ℂ) - LSlow K q) / (aOfK K : ℂ)
    have hrew : deriv (φSlow K) q * ((p : ℂ) - LSlow K q) / (aOfK K : ℂ) - (Y : ℂ) =
        deriv (φSlow K) q * (w - (Y : ℂ)) + (deriv (φSlow K) q - 1) * (Y : ℂ) := by
      dsimp only [w]; ring
    rw [hrew]
    have ht := norm_add_le (deriv (φSlow K) q * (w - (Y : ℂ))) ((deriv (φSlow K) q - 1) * (Y : ℂ))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
    have hK_132 : K ≤ 1 / 32 := by
      have h1 : K ≤ kMaxInv 5 := hK_inv
      unfold kMaxInv at h1
      have he : Real.exp (-(2 * ((5 : ℝ) + 2) + 1)) ≤ 1 / 8 := by
        have hp : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
        rw [← Real.exp_natCast_mul] at hp; norm_num at hp
        have h15 : Real.exp 3 ≤ Real.exp 15 := Real.exp_le_exp.mpr (by norm_num)
        have hm : Real.exp (-15) * Real.exp 15 = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-15)]
      linarith
    have hφ'_tight : ‖deriv (φSlow K) q‖ ≤ 5 / 4 := by
      have ht' := norm_add_le (deriv (φSlow K) q - 1) 1; rw [sub_add_cancel, norm_one] at ht'; linarith
    have h1' : ‖deriv (φSlow K) q‖ * ‖w - (Y : ℂ)‖ ≤ (5 / 4) * (δ + 300 * Real.sqrt K) :=
      mul_le_mul hφ'_tight hp_L_norm (norm_nonneg _) (by norm_num)
    have h2 : ‖deriv (φSlow K) q - 1‖ * |Y| ≤ 8 * K * 2 :=
      mul_le_mul hφ'_sub hY (abs_nonneg Y) (by positivity)
    linarith [Real.sqrt_nonneg K, hK_le_sq, abs_nonneg (X - Q)]
  rw [Prod.norm_def]
  exact max_le (by change ‖q - (Q : ℂ)‖ ≤ _; linarith [hK_le_sq, Real.sqrt_nonneg K, abs_nonneg (X - Q)])
    (by simpa [radToSlow] using hY_diff)

lemma sigmaCan_fixed_eq_zero {h RA : ℝ} {A : ℂ → ℂ} {w : ℂ × ℂ}
    (hh0 : 0 < h) (hRA : w.1 * w.2 ∈ ball (0 : ℂ) RA)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A I - 1‖ ≤ 1 / 8)
    (hfix : sigmaCan h A w = w) : w = (0, 0) := by
  have hAb := hA_bd (w.1 * w.2) hRA
  have hre_ge : 7 / 8 ≤ (A (w.1 * w.2)).re := by
    have h1 : |(A (w.1 * w.2) - 1).re| ≤ 1 / 8 := (Complex.abs_re_le_norm _).trans hAb
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have h1 := congrArg Prod.fst hfix
  have h2 := congrArg Prod.snd hfix
  dsimp only [sigmaCan] at h1 h2
  have hexp1_ne : Complex.exp ((h : ℂ) * A (w.1 * w.2)) ≠ 1 := by
    intro heq
    have hn := congrArg norm heq
    rw [Complex.norm_exp, norm_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
    have hgt : 1 < Real.exp (h * (A (w.1 * w.2)).re) := Real.one_lt_exp_iff.mpr (by nlinarith)
    linarith
  have hexp2_ne : Complex.exp (-((h : ℂ) * A (w.1 * w.2))) ≠ 1 := by
    intro heq
    have hn := congrArg norm heq
    rw [Complex.norm_exp, norm_one, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hn
    have hlt : Real.exp (-(h * (A (w.1 * w.2)).re)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hw1 : w.1 = 0 := by
    have : (Complex.exp ((h : ℂ) * A (w.1 * w.2)) - 1) * w.1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hexp1_ne)
  have hw2 : w.2 = 0 := by
    have : (Complex.exp (-((h : ℂ) * A (w.1 * w.2))) - 1) * w.2 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hexp2_ne)
  exact Prod.ext hw1 hw2

lemma sigmaCan_ball64_to_ball32 {pack : SaddleChartsPack} {K : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    {u : ℂ × ℂ} (hu : u ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64))) :
    u.1 * u.2 ∈ ball (0 : ℂ) pack.RA ∧
    sigmaCan (Splitting.R01.hSaddle K) (pack.A_can K) u ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hprod_RA : u.1 * u.2 ∈ ball (0 : ℂ) pack.RA := by
    rw [mem_ball_zero_iff, norm_mul]
    have h1 : ‖u‖ < pack.ρ₂ / 4 := (mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _)
    rw [Prod.norm_def] at h1
    have hu1 : ‖u.1‖ < pack.ρ₂ := (le_max_left _ _).trans_lt (h1.trans (by linarith [pack.hρ₂]))
    have hu2 : ‖u.2‖ < pack.ρ₂ := (le_max_right _ _).trans_lt (h1.trans (by linarith [pack.hρ₂]))
    have hlt : ‖u.1‖ * ‖u.2‖ < pack.ρ₂ ^ 2 := by nlinarith [norm_nonneg u.1, norm_nonneg u.2, pack.hρ₂]
    exact hlt.trans_le pack.hρ₂_sq
  have hA_bd := pack.A_bd hK0 hKK₀ _ hprod_RA
  have hA_n : ‖pack.A_can K (u.1 * u.2)‖ ≤ 9 / 8 := by
    have ht := norm_add_le (pack.A_can K (u.1 * u.2) - 1) 1; rw [sub_add_cancel, norm_one] at ht; linarith
  have hexp2 : Real.exp (9 / 32 : ℝ) < 2 := by
    have h1 : 1 - (9 / 32 : ℝ) ≤ Real.exp (-(9 / 32 : ℝ)) := by linarith [Real.add_one_le_exp (-(9 / 32 : ℝ))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (9 / 32 : ℝ)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2; linarith [Real.exp_pos (9 / 32 : ℝ)]
  have hhA : ‖((Splitting.R01.hSaddle K : ℝ) : ℂ) * pack.A_can K (u.1 * u.2)‖ ≤ 9 / 32 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    nlinarith [norm_nonneg (pack.A_can K (u.1 * u.2))]
  have he1 : ‖Complex.exp (((Splitting.R01.hSaddle K : ℝ) : ℂ) * pack.A_can K (u.1 * u.2))‖ < 2 := by
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hhA)).trans_lt hexp2
  have he2 : ‖Complex.exp (-(((Splitting.R01.hSaddle K : ℝ) : ℂ) * pack.A_can K (u.1 * u.2)))‖ < 2 := by
    rw [Complex.norm_exp]
    have hre : (-(((Splitting.R01.hSaddle K : ℝ) : ℂ) * pack.A_can K (u.1 * u.2))).re ≤ 9 / 32 := by
      rw [Complex.neg_re]; exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hhA)
    exact (Real.exp_le_exp.mpr hre).trans_lt hexp2
  refine ⟨hprod_RA, ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def]
  have hu64 : ‖u‖ < pack.r_inv / 64 := (mem_ball_zero_iff.mp hu).trans_le (min_le_right _ _)
  rw [Prod.norm_def] at hu64
  dsimp only [sigmaCan]; rw [norm_mul, norm_mul]
  exact max_lt
    (by nlinarith [le_max_left ‖u.1‖ ‖u.2‖, norm_nonneg u.1,
      norm_nonneg (Complex.exp (((Splitting.R01.hSaddle K : ℝ) : ℂ) * pack.A_can K (u.1 * u.2)))])
    (by nlinarith [le_max_right ‖u.1‖ ‖u.2‖, norm_nonneg u.2,
      norm_nonneg (Complex.exp (-(((Splitting.R01.hSaddle K : ℝ) : ℂ) * pack.A_can K (u.1 * u.2))))])

lemma psiChart12_zero_eq (pack : SaddleChartsPack) :
    ∃ K_z > 0, ∀ {K : ℝ}, 0 < K → K ≤ min pack.K₀ K_z →
      psiChart K (pack.Φ_sym K) (pack.A_can K) 1 (0, 0) = ((ω : ℂ), 0) ∧
      psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (0, 0) = (2 * (ω : ℂ), 0) := by
  set ε : ℝ := min (pack.r_inv / 4) (min (pack.ρ₂ / 8) (pack.r_inv / 128) / (pack.L_inv + 1))
  have hε_pos : 0 < ε := by
    dsimp [ε]; have := pack.hr_inv; have := pack.hρ₂; have := pack.hLinv_pos; positivity
  obtain ⟨K_ax, hKax, hax⟩ := pack.axis_limit ε hε_pos
  obtain ⟨K_h, hKh, hh_sm⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨min (min K_ax (K_h / 2)) (kMaxInv 5), by have := kMaxInv_pos 5; positivity, fun {K} hK0 hKK => ?_⟩
  have hKK₀ : K ≤ pack.K₀ := hKK.trans (min_le_left _ _)
  have hKKz : K ≤ min (min K_ax (K_h / 2)) (kMaxInv 5) := hKK.trans (min_le_right _ _)
  have hKKax : K ≤ K_ax := hKKz.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKKh : K < K_h := by have := hKKz.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hKinv5 : K ≤ kMaxInv 5 := hKKz.trans (min_le_right _ _)
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hh14 : Splitting.R01.hSaddle K ≤ 1 / 4 :=
    (hh_sm ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hKKh, hK0⟩).le
  have hsep0 : sepLim (0 : ℂ) = (0, 0) := by unfold sepLim; simp [atanC_zero]
  have hcl := (hax hK0 (le_min hKK₀ hKKax) 1 (Or.inl rfl) 0 (mem_ball_self (by have := pack.hρ₂; positivity))).2
  simp only [arrIdx, ite_true, hsep0, sub_zero] at hcl
  set z₂ : ℂ × ℂ := (2 * (ω : ℂ), 0)
  have hΨ2_in : psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (0, 0) ∈ ball z₂ (pack.r_inv / 2) := by
    rw [mem_ball, dist_eq_norm]
    exact hcl.trans_lt ((min_le_left _ _).trans_lt (by linarith [pack.hr_inv]))
  have hz₂_in : z₂ ∈ ball z₂ (pack.r_inv / 2) := mem_ball_self (by have := pack.hr_inv; positivity)
  set u := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) 2 z₂
  have hΨinv_0 : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) 2
      (psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (0, 0)) = (0, 0) :=
    (pack.Ψinv_left hK0 hKK₀ (0, 0) (mem_ball_self (by have := pack.hr_inv; positivity))).2
  have hu_in : u ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := by
    rw [mem_ball_zero_iff]
    have hlip := (pack.Ψinv_lip hK0 hKK₀).2 z₂ hz₂_in _ hΨ2_in
    rw [hΨinv_0] at hlip
    change ‖u - 0‖ ≤ pack.L_inv * ‖z₂ - psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (0, 0)‖ at hlip
    rw [sub_zero, norm_sub_rev] at hlip
    have hε_le : ε ≤ min (pack.ρ₂ / 8) (pack.r_inv / 128) / (pack.L_inv + 1) := min_le_right _ _
    have h1 : pack.L_inv * ‖psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (0, 0) - z₂‖ ≤
        pack.L_inv * ε := mul_le_mul_of_nonneg_left hcl pack.hLinv_pos.le
    have h2 : pack.L_inv * ε < min (pack.ρ₂ / 8) (pack.r_inv / 128) := by
      have h3 : (pack.L_inv + 1) * ε ≤ min (pack.ρ₂ / 8) (pack.r_inv / 128) := by
        rwa [le_div_iff₀ (by linarith [pack.hLinv_pos]), mul_comm] at hε_le
      nlinarith [hε_pos]
    exact lt_min ((hlip.trans_lt (h1.trans_lt h2)).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
      ((hlip.trans_lt (h1.trans_lt h2)).trans_le ((min_le_right _ _).trans (by linarith [pack.hr_inv])))
  have hstep3_z2 : slowStep3 K z₂ = z₂ := by
    have hKinv1 : K ≤ kMaxInv 1 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
    obtain ⟨hs0, hs1, hs2, _⟩ := slowStep_zero_cycle hK0 hKinv1
    have hKinv5' : |K| ≤ kMaxInv 5 := by rwa [abs_of_pos hK0]
    have hKs0 : |K| ≤ kMaxSlow 0 :=
      (hKinv5'.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
    have hadd0 : slowStep K (2 * (Real.pi : ℂ), 0) = ((ω : ℂ) + 2 * (Real.pi : ℂ), 0) := by
      have hrad0 : |(radianStepC K (slowToRad K (0, 0))).1.im| ≤ 4 := by
        have hfst := radianStepC_slowToRad_fst (ρ := 0) (K := K) (q := 0) (Y := 0) (by simp) hKs0
        rw [NSlow_zero hKs0, zero_div, add_zero, mul_zero, zero_div, add_zero, zero_add] at hfst
        rw [hfst, φSlow_real_im hKs0]; norm_num
      simpa [hs0, add_comm] using slowStep_add_two_pi hKinv5' (z := (0, 0)) (by simp) hrad0
    have hadd1 : slowStep K ((ω : ℂ) + 2 * (Real.pi : ℂ), 0) = (2 * (ω : ℂ) + 2 * (Real.pi : ℂ), 0) := by
      have hrad1 : |(radianStepC K (slowToRad K ((ω : ℂ), 0))).1.im| ≤ 4 := by
        have hN1 : NSlow K (ω : ℂ) = 0 := by
          have := NSlow_add_omega (ρ := 0) (q := 0) (by simp) hKs0; simpa [NSlow_zero hKs0] using this
        have hfst := radianStepC_slowToRad_fst (ρ := 0) (K := K) (q := (ω : ℂ)) (Y := 0) (by simp) hKs0
        rw [hN1, zero_div, add_zero, mul_zero, zero_div, add_zero] at hfst
        have heq : (ω : ℂ) + (ω : ℂ) = ((2 * ω : ℝ) : ℂ) := by push_cast; ring
        rw [hfst, heq, φSlow_real_im hKs0]; norm_num
      simpa [hs1] using slowStep_add_two_pi hKinv5' (z := ((ω : ℂ), 0)) (by simp) hrad1
    unfold slowStep3
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    change ((slowStep K (slowStep K (slowStep K (2 * (ω : ℂ), 0)))).1 - 2 * (Real.pi : ℂ),
      (slowStep K (slowStep K (slowStep K (2 * (ω : ℂ), 0)))).2) = (2 * (ω : ℂ), 0)
    rw [hs2, hadd0, hadd1]; simp
  have hΨu : psiChart K (pack.Φ_sym K) (pack.A_can K) 2 u = z₂ :=
    (pack.Ψinv2_props hK0 hKK₀ z₂ (mem_ball_self pack.hr_inv)).2.2.2
  have hΨsig : psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (sigmaCan (Splitting.R01.hSaddle K) (pack.A_can K) u) = z₂ := by
    rw [← pack.Ψ_step3 hK0 hKK₀ 2 u (ball_subset_ball (min_le_left _ _) hu_in), hΨu, hstep3_z2]
  obtain ⟨hprod_RA, hsig_in⟩ := sigmaCan_ball64_to_ball32 hK0 hKK₀ hh14 hu_in
  have hfix : sigmaCan (Splitting.R01.hSaddle K) (pack.A_can K) u = u := by
    have h1 := congrArg (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) 2) hΨsig
    rwa [(pack.Ψinv_left hK0 hKK₀ _ hsig_in).2] at h1
  have hu0 : u = (0, 0) := sigmaCan_fixed_eq_zero hh0 hprod_RA (pack.A_bd hK0 hKK₀) hfix
  have hΨ2_0 : psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (0, 0) = z₂ := by rw [← hu0]; exact hΨu
  have hΨ1_0 : psiChart K (pack.Φ_sym K) (pack.A_can K) 1 (0, 0) = ((ω : ℂ), 0) := by
    have hrev := (pack.Ψ_rev hK0 hKK₀ (0, 0) (mem_ball_self pack.hρ₂)).2.2
    rw [hΨ2_0] at hrev
    have hrev2 : slowRevPi z₂ = ((ω : ℂ), 0) :=
      Prod.ext (by unfold slowRevPi; dsimp only [z₂]; unfold SmallParameterStandardMap.ω; push_cast; ring) rfl
    exact hrev.symm.trans hrev2
  exact ⟨hΨ1_0, hΨ2_0⟩

/-! ## 2. Exact 3-cycle trace at `radianToTorus (slowToRad (K k) (2ω, 0))` -/

lemma cocycleProd3_trace_shift (f : Torus → Torus) (D : Torus → Matrix (Fin 2) (Fin 2) ℝ)
    {p0 : Torus} (hp3 : f^[3] p0 = p0) (r : Fin 3) :
    (cocycleProd f D (f^[r.val] p0) 3).trace = (cocycleProd f D p0 3).trace := by
  have hf3 : f (f (f p0)) = p0 := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hp3
  fin_cases r
  · rfl
  · change (D (f (f (f p0))) * (D (f (f p0)) * (D (f p0) * 1))).trace =
      (D (f (f p0)) * (D (f p0) * (D p0 * 1))).trace
    rw [mul_one, mul_one, hf3, Matrix.trace_mul_comm, Matrix.mul_assoc]
  · change (D (f (f (f (f p0)))) * (D (f (f (f p0))) * (D (f (f p0)) * 1))).trace =
      (D (f (f p0)) * (D (f p0) * (D p0 * 1))).trace
    rw [mul_one, mul_one, hf3, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

private lemma jacMat_sigmaCan_zero {h RA : ℝ} {A : ℂ → ℂ} (hRA : 0 < RA)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) RA)) (hA0 : A 0 = 1) :
    DifferentiableAt ℂ (sigmaCan h A) ((0 : ℂ), (0 : ℂ)) ∧
    jacMat (sigmaCan h A) ((0 : ℂ), (0 : ℂ)) = !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))] := by
  have hfst0 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) :=
    hasFDerivAt_fst
  have hsnd0 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) :=
    hasFDerivAt_snd
  have hprod_d : HasFDerivAt (fun z : ℂ × ℂ => z.1 * z.2) (0 : ℂ × ℂ →L[ℂ] ℂ) ((0 : ℂ), (0 : ℂ)) := by
    have h := hfst0.mul hsnd0
    have heq : (0 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ + (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ = 0 := by
      ext <;> simp
    dsimp only at h; rw [heq] at h; exact h
  have hA_at : DifferentiableAt ℂ A (0 : ℂ) := hA_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hRA))
  have hA_comp : HasFDerivAt (fun z : ℂ × ℂ => A (z.1 * z.2)) (0 : ℂ × ℂ →L[ℂ] ℂ) ((0 : ℂ), (0 : ℂ)) := by
    have h0 : HasFDerivAt A (ContinuousLinearMap.toSpanSingleton ℂ (deriv A 0)) (((0 : ℂ), (0 : ℂ)).1 * ((0 : ℂ), (0 : ℂ)).2) := by
      simpa using hA_at.hasDerivAt.hasFDerivAt
    have h := h0.comp ((0 : ℂ), (0 : ℂ)) hprod_d
    rw [ContinuousLinearMap.comp_zero] at h; exact h
  have he1 : HasFDerivAt (fun z : ℂ × ℂ => Complex.exp ((h : ℂ) * A (z.1 * z.2))) (0 : ℂ × ℂ →L[ℂ] ℂ) ((0 : ℂ), (0 : ℂ)) := by
    have h0 : HasFDerivAt Complex.exp (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((h : ℂ) * A 0)))
        ((h : ℂ) * A (((0 : ℂ), (0 : ℂ)).1 * ((0 : ℂ), (0 : ℂ)).2)) := by
      simpa using (Complex.hasDerivAt_exp ((h : ℂ) * A 0)).hasFDerivAt
    have h1 := h0.comp ((0 : ℂ), (0 : ℂ)) (hA_comp.const_mul (h : ℂ))
    have heq : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((h : ℂ) * A 0))).comp
        ((h : ℂ) • (0 : ℂ × ℂ →L[ℂ] ℂ)) = 0 := by ext <;> simp
    rw [heq] at h1; exact h1
  have he2 : HasFDerivAt (fun z : ℂ × ℂ => Complex.exp (-((h : ℂ) * A (z.1 * z.2)))) (0 : ℂ × ℂ →L[ℂ] ℂ) ((0 : ℂ), (0 : ℂ)) := by
    have h0 : HasFDerivAt Complex.exp (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-((h : ℂ) * A 0))))
        (-((h : ℂ) * A (((0 : ℂ), (0 : ℂ)).1 * ((0 : ℂ), (0 : ℂ)).2))) := by
      simpa using (Complex.hasDerivAt_exp (-((h : ℂ) * A 0))).hasFDerivAt
    have h1 := h0.comp ((0 : ℂ), (0 : ℂ)) (hA_comp.const_mul (h : ℂ)).neg
    have heq : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-((h : ℂ) * A 0)))).comp
        (-((h : ℂ) • (0 : ℂ × ℂ →L[ℂ] ℂ))) = 0 := by ext <;> simp
    rw [heq] at h1; exact h1
  have hf1 : HasFDerivAt (fun z : ℂ × ℂ => Complex.exp ((h : ℂ) * A (z.1 * z.2)) * z.1)
      (Complex.exp (h : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) := by
    have h1 := he1.mul hfst0
    dsimp only at h1; rw [mul_zero, hA0, mul_one] at h1
    have heq : Complex.exp (h : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (0 : ℂ) • (0 : ℂ × ℂ →L[ℂ] ℂ) =
        Complex.exp (h : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ := by ext <;> simp
    rw [heq] at h1; exact h1
  have hf2 : HasFDerivAt (fun z : ℂ × ℂ => Complex.exp (-((h : ℂ) * A (z.1 * z.2))) * z.2)
      (Complex.exp (-(h : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) ((0 : ℂ), (0 : ℂ)) := by
    have h1 := he2.mul hsnd0
    dsimp only at h1; rw [mul_zero, hA0, mul_one] at h1
    have heq : Complex.exp (-(h : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ + (0 : ℂ) • (0 : ℂ × ℂ →L[ℂ] ℂ) =
        Complex.exp (-(h : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ := by ext <;> simp
    rw [heq] at h1; exact h1
  have hf : HasFDerivAt (sigmaCan h A)
      ((Complex.exp (h : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (Complex.exp (-(h : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)) ((0 : ℂ), (0 : ℂ)) :=
    (hf1.prodMk hf2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact ⟨hf.differentiableAt,
    jacMat_eq_of_hasFDerivAt (M := !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))]) hf (by simp) (by simp)⟩

lemma trace_saddle_slowToRad_z2 (pack : SaddleChartsPack) {k : ℝ}
    (hk0 : 0 < k) (hKK₀ : K k ≤ pack.K₀) (hKinv5 : K k ≤ kMaxInv 5)
    (hΨ2_0 : psiChart (K k) (pack.Φ_sym (K k)) (pack.A_can (K k)) 2 (0, 0) = (2 * (ω : ℂ), 0)) :
    let z₂ : ℂ × ℂ := (2 * (ω : ℂ), 0)
    let w₂ := slowToRad (K k) z₂
    let p₂ := radianToTorus (w₂.1.re, w₂.2.re)
    (cocycleProd (standardMap k) (standardDerivMat k) p₂ 3).trace =
      Real.exp (Splitting.R01.hSaddle (K k)) + Real.exp (-Splitting.R01.hSaddle (K k)) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKinv5' : |K| ≤ kMaxInv 5 := by rwa [abs_of_pos hK0]
  have hKinv2 : |K| ≤ kMaxInv (1 + 1) := by
    norm_num; exact hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKinv1 : K ≤ kMaxInv 1 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv5'.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  set h := Splitting.R01.hSaddle K
  set z₂ : ℂ × ℂ := (2 * (ω : ℂ), 0)
  set w₂ := slowToRad K z₂
  have hw₂_im : w₂.1.im = 0 ∧ w₂.2.im = 0 := by
    have hz2_r : z₂ = (((2 * ω : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by simp [z₂]
    rw [show w₂ = slowToRad K z₂ from rfl, hz2_r]; exact slowToRad_real_im hKs1
  have hw₂_eq : ((w₂.1.re : ℂ), (w₂.2.re : ℂ)) = w₂ :=
    Prod.ext (Complex.ext rfl hw₂_im.1.symm) (Complex.ext rfl hw₂_im.2.symm)
  have hrad_real : ∀ z : ℝ × ℝ,
      radianStepC K ((z.1 : ℂ), (z.2 : ℂ)) =
        (((Splitting.R01.radianStep K z).1 : ℂ), ((Splitting.R01.radianStep K z).2 : ℂ)) := fun z => by
    unfold radianStepC Splitting.R01.radianStep; dsimp only
    refine Prod.ext ?_ ?_ <;> (push_cast; rfl)
  have hrad_jac : ∀ z : ℝ × ℝ,
      jacMat (radianStepC K) ((z.1 : ℂ), (z.2 : ℂ)) =
        (standardDerivMat k (radianToTorus z)).map Complex.ofReal := fun z => by
    rw [(radianStepC_hasFDerivAt K ((z.1 : ℂ), (z.2 : ℂ))).2, standardDerivMat_radianToTorus]
    unfold Splitting.R01.stepMat
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Complex.ofReal_cos]
  set r₀ : ℝ × ℝ := (w₂.1.re, w₂.2.re)
  set r₁ := Splitting.R01.radianStep K r₀
  set r₂ := Splitting.R01.radianStep K r₁
  have hcoc_eq : jacMat ((radianStepC K)^[3]) w₂ =
      (cocycleProd (standardMap k) (standardDerivMat k) (radianToTorus r₀) 3).map Complex.ofReal := by
    have hdiff : ∀ z : ℂ × ℂ, DifferentiableAt ℂ (radianStepC K) z := fun z => (radianStepC_hasFDerivAt K z).1
    have h3 : (radianStepC K)^[3] = radianStepC K ∘ (radianStepC K ∘ radianStepC K) := rfl
    have hdiff2 : DifferentiableAt ℂ (radianStepC K ∘ radianStepC K) w₂ := (hdiff _).comp w₂ (hdiff w₂)
    rw [h3, jacMat_comp (g := radianStepC K) (f := radianStepC K ∘ radianStepC K) (hdiff _) hdiff2,
      jacMat_comp (g := radianStepC K) (f := radianStepC K) (hdiff _) (hdiff _)]
    dsimp only [Function.comp_apply]
    rw [← hw₂_eq, hrad_real r₀, hrad_real r₁, hrad_jac r₂, hrad_jac r₁, hrad_jac r₀]
    change (standardDerivMat k (radianToTorus r₂)).map Complex.ofReal *
        ((standardDerivMat k (radianToTorus r₁)).map Complex.ofReal *
          (standardDerivMat k (radianToTorus r₀)).map Complex.ofReal) =
      (standardDerivMat k (standardMap k (standardMap k (radianToTorus r₀))) *
        (standardDerivMat k (standardMap k (radianToTorus r₀)) *
          (standardDerivMat k (radianToTorus r₀) * 1))).map Complex.ofReal
    rw [mul_one, standardMap_radianToTorus, standardMap_radianToTorus]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, r₁, r₂, K]
  obtain ⟨hs0, hs1, hs2, _⟩ := slowStep_zero_cycle hK0 hKinv1
  have hrad_im0 : ∀ x : ℝ, |(radianStepC K (slowToRad K ((x : ℂ), 0))).1.im| = 0 := fun x => by
    have hsr := slowToRad_real_im (q := x) (Y := 0) hKs1
    set v := slowToRad K ((x : ℂ), 0)
    have hv : v = ((v.1.re : ℂ), (v.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl (by simpa using hsr.1)) (Complex.ext rfl (by simpa using hsr.2))
    rw [hv, hrad_real (v.1.re, v.2.re)]; simp
  have hstep_d_real : ∀ x : ℝ, DifferentiableAt ℂ (slowStep K) ((x : ℂ), 0) := fun x => by
    have h1 := (slowToRad_differentiableAt_and_det (ρ := 1) (z := ((x : ℂ), 0)) (by norm_num)
      (by rw [mem_strip]; simp) hKinv2).1
    have h2 := (radianStepC_hasFDerivAt K (slowToRad K ((x : ℂ), 0))).1
    have h3 := radToSlow_differentiableAt (ρ := 1) (z := radianStepC K (slowToRad K ((x : ℂ), 0))) (by norm_num)
      (by rw [mem_strip, hrad_im0 x]; norm_num) (hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num))
    exact h3.comp ((x : ℂ), 0) (h2.comp ((x : ℂ), 0) h1)
  have hs_1 : slowStep K z₂ = (2 * (Real.pi : ℂ), 0) := hs2
  have hs_2 : slowStep K (2 * (Real.pi : ℂ), 0) = ((ω : ℂ) + 2 * (Real.pi : ℂ), 0) := by
    have h := slowStep_add_two_pi hKinv5' (z := (0, 0)) (by simp) (by simpa using (hrad_im0 0).le.trans (by norm_num))
    simpa [hs0, add_comm] using h
  have hs_3 : slowStep K ((ω : ℂ) + 2 * (Real.pi : ℂ), 0) = (2 * (ω : ℂ) + 2 * (Real.pi : ℂ), 0) := by
    have h := slowStep_add_two_pi hKinv5' (z := ((ω : ℂ), 0)) (by simp) (by simpa using (hrad_im0 ω).le.trans (by norm_num))
    simpa [hs1] using h
  have hstep3_z2 : slowStep3 K z₂ = z₂ := by
    unfold slowStep3; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    change ((slowStep K (slowStep K (slowStep K z₂))).1 - 2 * (Real.pi : ℂ),
      (slowStep K (slowStep K (slowStep K z₂))).2) = z₂
    rw [hs_1, hs_2, hs_3]; simp [z₂]
  have hd_s0 : DifferentiableAt ℂ (slowStep K) z₂ := by simpa [z₂] using hstep_d_real (2 * ω)
  have hd_s1 : DifferentiableAt ℂ (slowStep K) (slowStep K z₂) := by rw [hs_1]; simpa using hstep_d_real (2 * Real.pi)
  have hd_s2 : DifferentiableAt ℂ (slowStep K) (slowStep K (slowStep K z₂)) := by
    rw [hs_1, hs_2]; simpa using hstep_d_real (ω + 2 * Real.pi)
  have hd_step3 : DifferentiableAt ℂ (slowStep3 K) z₂ := by
    have h3 : DifferentiableAt ℂ ((slowStep K)^[3]) z₂ := by
      have heq : (slowStep K)^[3] = slowStep K ∘ (slowStep K ∘ slowStep K) := rfl
      rw [heq]; exact hd_s2.comp (g := slowStep K) z₂ (hd_s1.comp (g := slowStep K) z₂ hd_s0)
    exact (h3.fst.sub (differentiableAt_const _)).prodMk h3.snd
  have him_cont : ∀ (f : ℂ × ℂ → ℂ × ℂ), ContinuousAt f z₂ → |(f z₂).1.im| = 0 →
      ∀ᶠ z in 𝓝 z₂, |(f z).1.im| < 1 := fun f hf h0 =>
    (continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
      (continuous_fst.continuousAt.comp hf))).preimage_mem_nhds
      (Iio_mem_nhds (by change |(f z₂).1.im| < 1; rw [h0]; norm_num))
  have hto_cont_at : ∀ x : ℝ, ContinuousAt (slowToRad K) ((x : ℂ), 0) := fun x =>
    (slowToRad_differentiableAt_and_det (ρ := 1) (z := ((x : ℂ), 0)) (by norm_num)
      (by rw [mem_strip]; simp) hKinv2).1.continuousAt
  have hrad_c : ∀ z : ℂ × ℂ, ContinuousAt (radianStepC K) z := fun z => (radianStepC_hasFDerivAt K z).1.continuousAt
  have hto_s1 : ContinuousAt (slowToRad K) (slowStep K z₂) := by rw [hs_1]; simpa using hto_cont_at (2 * Real.pi)
  have hto_s2 : ContinuousAt (slowToRad K) (slowStep K (slowStep K z₂)) := by
    rw [hs_1, hs_2]; simpa using hto_cont_at (ω + 2 * Real.pi)
  have hev_conj : (radianStepC K)^[3] ∘ slowToRad K =ᶠ[𝓝 z₂]
      (fun u : ℂ × ℂ => (u.1 + 2 * (Real.pi : ℂ), u.2)) ∘ (slowToRad K ∘ slowStep3 K) := by
    have h0 : ∀ᶠ z in 𝓝 z₂, |(radianStepC K (slowToRad K z)).1.im| < 1 :=
      him_cont (radianStepC K ∘ slowToRad K) ((hrad_c _).comp (by simpa [z₂] using hto_cont_at (2 * ω)))
        (by simpa [z₂] using hrad_im0 (2 * ω))
    have h1 : ∀ᶠ z in 𝓝 z₂, |(radianStepC K (slowToRad K (slowStep K z))).1.im| < 1 :=
      him_cont (radianStepC K ∘ slowToRad K ∘ slowStep K)
        ((hrad_c _).comp (hto_s1.comp hd_s0.continuousAt))
        (by dsimp only [Function.comp_apply]; rw [hs_1]; simpa using hrad_im0 (2 * Real.pi))
    have h2 : ∀ᶠ z in 𝓝 z₂, |(radianStepC K (slowToRad K (slowStep K (slowStep K z)))).1.im| < 1 :=
      him_cont (radianStepC K ∘ slowToRad K ∘ slowStep K ∘ slowStep K)
        ((hrad_c _).comp ((hto_s2.comp hd_s1.continuousAt).comp hd_s0.continuousAt))
        (by dsimp only [Function.comp_apply]; rw [hs_1, hs_2]; simpa using hrad_im0 (ω + 2 * Real.pi))
    have h3 : ∀ᶠ z in 𝓝 z₂, |(slowStep3 K z).1.im| < 1 :=
      him_cont (slowStep3 K) hd_step3.continuousAt (by rw [hstep3_z2]; simp [z₂])
    filter_upwards [h0, h1, h2, h3] with z hz0 hz1 hz2 hz3
    have hKinv1' : |K| ≤ kMaxInv 1 := hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num)
    have s0 : slowToRad K (slowStep K z) = radianStepC K (slowToRad K z) :=
      slowToRad_radToSlow (ρ := 1) (by norm_num) hK0 hz0.le hKinv1'
    have s1 : slowToRad K (slowStep K (slowStep K z)) = radianStepC K (slowToRad K (slowStep K z)) :=
      slowToRad_radToSlow (ρ := 1) (by norm_num) hK0 hz1.le hKinv1'
    have s2 : slowToRad K (slowStep K (slowStep K (slowStep K z))) =
        radianStepC K (slowToRad K (slowStep K (slowStep K z))) :=
      slowToRad_radToSlow (ρ := 1) (by norm_num) hK0 hz2.le hKinv1'
    have sadd := slowToRad_add_two_pi (ρ := 1) (z := slowStep3 K z) (by rw [mem_strip]; exact hz3) hKs1
    dsimp only [Function.comp_apply]
    change radianStepC K (radianStepC K (radianStepC K (slowToRad K z))) = _
    rw [← s0, ← s1, ← s2, ← sadd]
    congr 1; unfold slowStep3; ext <;> simp [Function.iterate_succ_apply']
  have hto_d := slowToRad_differentiableAt_and_det (ρ := 1) (z := z₂) (by norm_num)
    (by rw [mem_strip]; simp [z₂]) hKinv2
  have hrad3_d : DifferentiableAt ℂ ((radianStepC K)^[3]) w₂ := by
    have heq : (radianStepC K)^[3] = radianStepC K ∘ (radianStepC K ∘ radianStepC K) := rfl
    rw [heq]; exact (radianStepC_hasFDerivAt K _).1.comp w₂ ((radianStepC_hasFDerivAt K _).1.comp w₂ (radianStepC_hasFDerivAt K w₂).1)
  have hshift_d : DifferentiableAt ℂ (fun u : ℂ × ℂ => (u.1 + 2 * (Real.pi : ℂ), u.2)) w₂ ∧
      jacMat (fun u : ℂ × ℂ => (u.1 + 2 * (Real.pi : ℂ), u.2)) w₂ = 1 := by
    have hf : HasFDerivAt (fun u : ℂ × ℂ => (u.1 + 2 * (Real.pi : ℂ), u.2))
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) w₂ :=
      (((hasFDerivAt_fst (𝕜 := ℂ) (p := w₂)).add_const (2 * (Real.pi : ℂ))).prodMk
        (hasFDerivAt_snd (𝕜 := ℂ) (p := w₂))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine ⟨hf.differentiableAt, ?_⟩
    rw [jacMat_eq_of_hasFDerivAt (M := !![(1 : ℂ), 0; 0, 1]) hf (by simp) (by simp)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hjac1 : jacMat ((radianStepC K)^[3]) w₂ * jacMat (slowToRad K) z₂ =
      jacMat (slowToRad K) z₂ * jacMat (slowStep3 K) z₂ := by
    have hL := jacMat_comp (g := (radianStepC K)^[3]) (f := slowToRad K) hrad3_d hto_d.1
    have hto_s3 : DifferentiableAt ℂ (slowToRad K) (slowStep3 K z₂) := by rw [hstep3_z2]; exact hto_d.1
    have hR := jacMat_comp (g := fun u : ℂ × ℂ => (u.1 + 2 * (Real.pi : ℂ), u.2))
      (f := slowToRad K ∘ slowStep3 K) (by rw [Function.comp_apply, hstep3_z2]; exact hshift_d.1) (hto_s3.comp z₂ hd_step3)
    have hR2 := jacMat_comp (g := slowToRad K) (f := slowStep3 K) hto_s3 hd_step3
    have heq := jacMat_congr_nhds hev_conj
    rw [hL, hR, hR2] at heq
    dsimp only [Function.comp_apply] at heq
    rw [hstep3_z2] at heq
    change jacMat ((radianStepC K)^[3]) w₂ * jacMat (slowToRad K) z₂ =
      jacMat (fun u : ℂ × ℂ => (u.1 + 2 * (Real.pi : ℂ), u.2)) w₂ *
        (jacMat (slowToRad K) z₂ * jacMat (slowStep3 K) z₂) at heq
    rwa [hshift_d.2, one_mul] at heq
  have hΨ_d := pack.Ψ_diff_det hK0 hKK₀ 2 (0, 0) (mem_ball_self pack.hρ₂)
  have hsig_d := jacMat_sigmaCan_zero (h := h) pack.hRA (pack.A_diff hK0 hKK₀) (pack.A_zero hK0 hKK₀)
  have hev_Ψ : slowStep3 K ∘ psiChart K (pack.Φ_sym K) (pack.A_can K) 2 =ᶠ[𝓝 (0, 0)]
      psiChart K (pack.Φ_sym K) (pack.A_can K) 2 ∘ sigmaCan h (pack.A_can K) := by
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (by have := pack.hρ₂; positivity : 0 < pack.ρ₂ / 4)] with z hz
    exact pack.Ψ_step3 hK0 hKK₀ 2 z hz
  have hjac2 : jacMat (slowStep3 K) z₂ * jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0) =
      jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0) * !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))] := by
    have hL := jacMat_comp (g := slowStep3 K) (f := psiChart K (pack.Φ_sym K) (pack.A_can K) 2)
      (by rwa [hΨ2_0]) hΨ_d.1
    have hR := jacMat_comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (f := sigmaCan h (pack.A_can K))
      (by simpa [sigmaCan] using hΨ_d.1) hsig_d.1
    have heq := jacMat_congr_nhds hev_Ψ
    rw [hL, hR, hΨ2_0, hsig_d.2] at heq
    simpa [sigmaCan] using heq
  set P := jacMat (slowToRad K) z₂ * jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0)
  have hP_det : P.det ≠ 0 := by
    dsimp only [P]; rw [Matrix.det_mul, hto_d.2, hΨ_d.2, mul_one]
    exact Complex.ofReal_ne_zero.mpr (aOfK_pos hK0).ne'
  have hP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
  have hP_inv' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
  have hsim : jacMat ((radianStepC K)^[3]) w₂ * P =
      P * !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))] := by
    dsimp only [P]
    calc jacMat ((radianStepC K)^[3]) w₂ * (jacMat (slowToRad K) z₂ * jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0))
        = (jacMat ((radianStepC K)^[3]) w₂ * jacMat (slowToRad K) z₂) * jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = jacMat (slowToRad K) z₂ * (jacMat (slowStep3 K) z₂ * jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0)) := by
            rw [hjac1, Matrix.mul_assoc]
      _ = (jacMat (slowToRad K) z₂ * jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) 2) (0, 0)) *
            !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))] := by rw [hjac2, Matrix.mul_assoc]
  have htr_C : (jacMat ((radianStepC K)^[3]) w₂).trace = Complex.exp (h : ℂ) + Complex.exp (-(h : ℂ)) := by
    have h1 : jacMat ((radianStepC K)^[3]) w₂ =
        (P * !![Complex.exp (h : ℂ), 0; 0, Complex.exp (-(h : ℂ))]) * P⁻¹ := by
      rw [← hsim, Matrix.mul_assoc, hP_inv, Matrix.mul_one]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP_inv', Matrix.one_mul]
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [hcoc_eq] at htr_C
  have htr_re := congrArg Complex.re htr_C
  have hmap_tr : ((cocycleProd (standardMap k) (standardDerivMat k) (radianToTorus r₀) 3).map Complex.ofReal).trace =
      ((cocycleProd (standardMap k) (standardDerivMat k) (radianToTorus r₀) 3).trace : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [hmap_tr, Complex.ofReal_re] at htr_re
  dsimp only
  rw [htr_re, Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.ofReal_re, Complex.ofReal_re]

end SmallParameterStandardMap.ReturnGeom.R02
