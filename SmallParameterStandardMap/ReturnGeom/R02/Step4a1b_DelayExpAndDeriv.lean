module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a1a_DelayDefAndSector

@[expose] public section

/-!
# `R02` Stage 4a1b: Exponential Delay Asymptotics and Cauchy Derivative Bound

Builds on `Step4a1a_DelayDefAndSector` to prove `delayHolo_exp_asymp_and_deriv`: under
`SplittingHypothesis`, uniform `O(e^{-c_exp / h})` error (`c_exp = π ρ₂_s / 2`) across all
nonzero `w` with `‖h w‖ ≤ B_s` (real and complex sectors), plus Cauchy derivative estimate
`‖deriv P(w) - (h w)⁻¹‖ ≤ (4 M_del / |w₀|) e^{-c_exp / h}` on relative disks `ball w₀ (|w₀| / 4)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 4. Uniform exponential error bound `O(e^{-c_exp / h})` and Cauchy derivative bound -/

private lemma mul_abs_log_div_le_sqrt {d t : ℝ} (hd : 0 < d) (ht0 : 0 < t) (ht1 : t ≤ d ^ 2) :
    t * |Real.log (d ^ 2 / t)| ≤ 2 * d * Real.sqrt t := by
  have h1 : 1 ≤ d ^ 2 / t := (one_le_div ht0).mpr ht1
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  have hsqrt_pos : 0 < Real.sqrt (d ^ 2 / t) := Real.sqrt_pos.mpr (by positivity)
  have hlog_le : Real.log (d ^ 2 / t) ≤ 2 * Real.sqrt (d ^ 2 / t) := by
    have h2 : Real.log (Real.sqrt (d ^ 2 / t)) ≤ Real.sqrt (d ^ 2 / t) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    rw [Real.log_sqrt (by positivity)] at h2; linarith
  have hsqrt_eq : t * (2 * Real.sqrt (d ^ 2 / t)) = 2 * d * Real.sqrt t := by
    rw [Real.sqrt_div (sq_nonneg d), Real.sqrt_sq hd.le]
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    calc t * (2 * (d / Real.sqrt t))
        = (Real.sqrt t * Real.sqrt t) * (2 * (d / Real.sqrt t)) := by rw [hsq]
      _ = 2 * d * Real.sqrt t := by field_simp [hst]
  calc t * Real.log (d ^ 2 / t) ≤ t * (2 * Real.sqrt (d ^ 2 / t)) := mul_le_mul_of_nonneg_left hlog_le ht0.le
    _ = 2 * d * Real.sqrt t := hsqrt_eq

private lemma delayHolo_exp_point {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {K bk C_b B_s : ℝ} (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hb0 : 0 < bk) (hCb : 0 < C_b) (hBs0 : 0 < B_s)
    (hh1 : Splitting.R01.hSaddle K ≤ 1)
    (hb_hi : bk ≤ C_b * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K))
    (hbw_lt : C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ^ 2) <
      min (pack.RA / 32) (loc.d ^ 2))
    (hfac1 : Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ^ 2 ≤ 1) :
    let h := Splitting.R01.hSaddle K
    let c_exp := Real.pi * ρ₂_s / 2
    let M_del := (4 / pack.RA) * (4 * C_b * B_s + 2 * loc.d * Real.sqrt (C_b * B_s))
    (∀ i : Bool, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ w : ℂ, 0 < σ * w.re → |w.im| < σ * w.re → ‖(h : ℂ) * w‖ ≤ B_s →
        let j : Bool := if 0 < σ then i else !i
        ‖(bk : ℂ) * w‖ < pack.RA / 32 ∧
        DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K bk i) w ∧
        ‖delayHolo pack ρ₂_s loc K bk i w -
          ((delayConst pack ρ₂_s loc K bk i j : ℂ) + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * w))‖ ≤
          M_del * Real.exp (-c_exp / h)) ∧
    (∀ i : Bool, ∀ w : ℝ, w ≠ 0 → |h * w| ≤ B_s →
      let j : Bool := if 0 < w then i else !i
      |delayReal pack ρ₂_s loc K bk i w - (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w|)| ≤
        M_del * Real.exp (-c_exp / h)) ∧
    (∀ i : Bool, ∀ w₀ : ℝ, w₀ ≠ 0 → |h * w₀| ≤ B_s / 2 →
      ∀ w ∈ ball (w₀ : ℂ) (|w₀| / 4),
        ‖deriv (delayHolo pack ρ₂_s loc K bk i) w - ((h : ℂ) * w)⁻¹‖ ≤
          (4 * M_del / |w₀|) * Real.exp (-c_exp / h)) := by
  set h := Splitting.R01.hSaddle K
  set c_exp : ℝ := Real.pi * ρ₂_s / 2
  set M_del : ℝ := (4 / pack.RA) * (4 * C_b * B_s + 2 * loc.d * Real.sqrt (C_b * B_s))
  have hc_pos : 0 < c_exp := by dsimp [c_exp]; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  have hsector : ∀ i : Bool, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ w : ℂ, 0 < σ * w.re → |w.im| < σ * w.re → ‖(h : ℂ) * w‖ ≤ B_s →
        let j : Bool := if 0 < σ then i else !i
        ‖(bk : ℂ) * w‖ < pack.RA / 32 ∧
        DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K bk i) w ∧
        ‖delayHolo pack ρ₂_s loc K bk i w -
          ((delayConst pack ρ₂_s loc K bk i j : ℂ) + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * w))‖ ≤
          M_del * Real.exp (-c_exp / h) := by
    intro i σ hσ w hw_re hw_im hhw
    have hbw_le : ‖(bk : ℂ) * w‖ ≤ C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0] at hhw
      have h1 : ‖w‖ ≤ B_s / h := (le_div_iff₀' hh0).mpr hhw
      calc bk * ‖w‖ ≤ (C_b * Real.exp (-2 * Real.pi * ρ₂_s / h)) * (B_s / h) :=
            mul_le_mul hb_hi h1 (norm_nonneg _) (by positivity)
        _ = C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by ring
    have hdiv_le : Real.exp (-2 * Real.pi * ρ₂_s / h) / h ≤ Real.exp (-2 * Real.pi * ρ₂_s / h) / h ^ 2 := by
      rw [div_le_div_iff₀ hh0 (sq_pos_of_pos hh0)]
      calc Real.exp (-2 * Real.pi * ρ₂_s / h) * h ^ 2
          = (Real.exp (-2 * Real.pi * ρ₂_s / h) * h) * h := by ring
        _ ≤ (Real.exp (-2 * Real.pi * ρ₂_s / h) * h) * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
        _ = Real.exp (-2 * Real.pi * ρ₂_s / h) * h := mul_one _
    have hbw_lt_min : ‖(bk : ℂ) * w‖ < min (pack.RA / 32) (loc.d ^ 2) :=
      (hbw_le.trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity))).trans_lt hbw_lt
    have hbw_RA : ‖(bk : ℂ) * w‖ < pack.RA / 32 := hbw_lt_min.trans_le (min_le_left _ _)
    have hbw_d2 : ‖(bk : ℂ) * w‖ ≤ loc.d ^ 2 := (hbw_lt_min.trans_le (min_le_right _ _)).le
    have hda := delayHolo_diff_and_asymp loc hK0 hKK₀ hb0 hσ i hw_re hw_im hbw_RA
    refine ⟨hbw_RA, hda.1, hda.2.2.trans ?_⟩
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re, mul_zero] at hw_re; linarith
    have hbw_pos : 0 < ‖(bk : ℂ) * w‖ := norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne') hw_ne)
    have hmlog := mul_abs_log_div_le_sqrt loc.hd_pos hbw_pos hbw_d2
    have hsqrt_bd : Real.sqrt ‖(bk : ℂ) * w‖ ≤ Real.sqrt (C_b * B_s) * (Real.exp (-2 * c_exp / h) / Real.sqrt h) := by
      have h1 : Real.sqrt (C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h)) =
          Real.sqrt (C_b * B_s) * (Real.exp (-2 * c_exp / h) / Real.sqrt h) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (Real.exp_nonneg _), ← Real.exp_half]
        congr 3; dsimp [c_exp]; ring
      exact (Real.sqrt_le_sqrt hbw_le).trans_eq h1
    have h1 : 4 * (‖(bk : ℂ) * w‖ / h) ≤ 4 * C_b * B_s * Real.exp (-c_exp / h) := by
      have hsplit_e : Real.exp (-2 * Real.pi * ρ₂_s / h) / h ^ 2 ≤ Real.exp (-c_exp / h) := by
        have hdecomp : Real.exp (-2 * Real.pi * ρ₂_s / h) =
            Real.exp (-c_exp / h) * Real.exp (-c_exp / h) * Real.exp (-2 * c_exp / h) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c_exp]; ring
        rw [hdecomp]
        have he2 : Real.exp (-2 * c_exp / h) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [div_nonpos_iff]; right; exact ⟨by linarith, hh0.le⟩)
        calc Real.exp (-c_exp / h) * Real.exp (-c_exp / h) * Real.exp (-2 * c_exp / h) / h ^ 2
            = (Real.exp (-c_exp / h) / h ^ 2) * Real.exp (-c_exp / h) * Real.exp (-2 * c_exp / h) := by ring
          _ ≤ 1 * Real.exp (-c_exp / h) * 1 := by
              have ha := mul_le_mul_of_nonneg_right hfac1 (Real.exp_nonneg (-c_exp / h))
              have hb := mul_le_mul ha he2 (Real.exp_nonneg _) (by positivity)
              linarith
          _ = Real.exp (-c_exp / h) := by ring
      calc 4 * (‖(bk : ℂ) * w‖ / h)
          ≤ 4 * (C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) / h) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbw_le hh0.le) (by norm_num)
        _ = 4 * C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h ^ 2) := by ring
        _ ≤ 4 * C_b * B_s * Real.exp (-c_exp / h) := mul_le_mul_of_nonneg_left hsplit_e (by positivity)
    have h2 : ‖(bk : ℂ) * w‖ * |Real.log (loc.d ^ 2 / ‖(bk : ℂ) * w‖)| / h ≤
        2 * loc.d * Real.sqrt (C_b * B_s) * Real.exp (-c_exp / h) := by
      have hsh_le : Real.exp (-2 * c_exp / h) / (Real.sqrt h * h) ≤ Real.exp (-c_exp / h) := by
        have hdecomp : Real.exp (-2 * c_exp / h) = Real.exp (-c_exp / h) * Real.exp (-c_exp / h) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsh_ge : h ^ 2 ≤ Real.sqrt h * h := by
          have hle_s : h ≤ Real.sqrt h := calc
            h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh0.le).symm
            _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by nlinarith)
          nlinarith
        rw [hdecomp]
        calc Real.exp (-c_exp / h) * Real.exp (-c_exp / h) / (Real.sqrt h * h)
            ≤ Real.exp (-c_exp / h) * Real.exp (-c_exp / h) / h ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh0) hsh_ge
          _ = (Real.exp (-c_exp / h) / h ^ 2) * Real.exp (-c_exp / h) := by ring
          _ ≤ 1 * Real.exp (-c_exp / h) := mul_le_mul_of_nonneg_right hfac1 (Real.exp_nonneg _)
          _ = Real.exp (-c_exp / h) := one_mul _
      calc ‖(bk : ℂ) * w‖ * |Real.log (loc.d ^ 2 / ‖(bk : ℂ) * w‖)| / h
          ≤ (2 * loc.d * Real.sqrt ‖(bk : ℂ) * w‖) / h := div_le_div_of_nonneg_right hmlog hh0.le
        _ ≤ (2 * loc.d * (Real.sqrt (C_b * B_s) * (Real.exp (-2 * c_exp / h) / Real.sqrt h))) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_bd (by have := loc.hd_pos; positivity)) hh0.le
        _ = 2 * loc.d * Real.sqrt (C_b * B_s) * (Real.exp (-2 * c_exp / h) / (Real.sqrt h * h)) := by ring
        _ ≤ 2 * loc.d * Real.sqrt (C_b * B_s) * Real.exp (-c_exp / h) :=
            mul_le_mul_of_nonneg_left hsh_le (by have := loc.hd_pos; positivity)
    have hcomb : (4 / pack.RA) * (‖(bk : ℂ) * w‖ / h) * (4 + |Real.log (loc.d ^ 2 / ‖(bk : ℂ) * w‖)|) =
        (4 / pack.RA) * (4 * (‖(bk : ℂ) * w‖ / h) + ‖(bk : ℂ) * w‖ * |Real.log (loc.d ^ 2 / ‖(bk : ℂ) * w‖)| / h) := by
      ring
    rw [hcomb]; dsimp only [M_del]
    have h4ra : 0 ≤ 4 / pack.RA := by have := pack.hRA; positivity
    nlinarith
  refine ⟨hsector, ?_, ?_⟩
  · intro i w hw_ne hhw
    set σ : ℝ := if 0 < w then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
    have hσw : 0 < σ * w := by
      dsimp [σ]; split_ifs with hw
      · linarith
      · have : w < 0 := lt_of_le_of_ne (not_lt.mp hw) hw_ne; linarith
    have hsec := (hsector i σ hσ (w : ℂ) (by simpa using hσw) (by simpa using hσw)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw)).2.2
    have hj_eq : (if 0 < σ then i else !i) = (if 0 < w then i else !i) := by
      dsimp [σ]; split_ifs <;> first | rfl | norm_num at *
    have hσw_abs : σ * w = |w| := by
      dsimp [σ]; split_ifs with hw
      · rw [abs_of_pos hw, one_mul]
      · have : w < 0 := lt_of_le_of_ne (not_lt.mp hw) hw_ne; rw [abs_of_neg this]; ring
    have hre_eq : (delayHolo pack ρ₂_s loc K bk i (w : ℂ) -
        ((delayConst pack ρ₂_s loc K bk i (if 0 < σ then i else !i) : ℂ) +
          (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * (w : ℂ)))).re =
        delayReal pack ρ₂_s loc K bk i w -
          (delayConst pack ρ₂_s loc K bk i (if 0 < w then i else !i) + h⁻¹ * Real.log |w|) := by
      rw [hj_eq, ← Complex.ofReal_mul, hσw_abs, ← Complex.ofReal_log (abs_nonneg w), ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      simp [delayReal]
    dsimp only; rw [← hre_eq]
    exact (Complex.abs_re_le_norm _).trans hsec
  · intro i w₀ hw0 hhw0 w hw_ball
    set σ : ℝ := if 0 < w₀ then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
    have hσ_abs : |σ| = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
    have hσw0 : σ * w₀ = |w₀| := by
      dsimp [σ]; split_ifs with hw
      · rw [abs_of_pos hw, one_mul]
      · have : w₀ < 0 := lt_of_le_of_ne (not_lt.mp hw) hw0; rw [abs_of_neg this]; ring
    have hw0_pos : 0 < |w₀| := abs_pos.mpr hw0
    set j : Bool := if 0 < σ then i else !i
    let errF : ℂ → ℂ := fun z =>
      delayHolo pack ρ₂_s loc K bk i z -
        ((delayConst pack ρ₂_s loc K bk i j : ℂ) + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * z))
    have hcb_sec : ∀ z ∈ closedBall w (|w₀| / 4),
        0 < σ * z.re ∧ |z.im| < σ * z.re ∧ ‖(h : ℂ) * z‖ ≤ B_s := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hw_ball
      rw [mem_closedBall, dist_eq_norm] at hz
      have hdist : ‖z - (w₀ : ℂ)‖ < |w₀| / 2 := by
        have ht := norm_add_le (z - w) (w - (w₀ : ℂ)); rw [sub_add_sub_cancel] at ht; linarith
      have hre_d : abs (σ * z.re - |w₀|) < |w₀| / 2 := by
        have h1 : σ * z.re - |w₀| = σ * (z - (w₀ : ℂ)).re := by rw [← hσw0]; simp; ring
        rw [h1, abs_mul, hσ_abs, one_mul]; exact (Complex.abs_re_le_norm _).trans_lt hdist
      have him_d : |z.im| < |w₀| / 2 := by
        have := (Complex.abs_im_le_norm (z - (w₀ : ℂ))).trans_lt hdist; simpa using this
      have hre_gt : |w₀| / 2 < σ * z.re := by linarith [(abs_lt.mp hre_d).1]
      have hz_n : ‖z‖ ≤ (3 / 2) * |w₀| := by
        have ht := norm_add_le (z - (w₀ : ℂ)) (w₀ : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at ht; linarith
      refine ⟨by linarith, by linarith, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      rw [abs_mul, abs_of_pos hh0] at hhw0
      nlinarith
    have herr_diff : DifferentiableOn ℂ errF (closedBall w (|w₀| / 4)) := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hcb_sec z hz
      have hP_d := (hsector i σ hσ z h1 h2 h3).2.1
      have hlog_d : DifferentiableAt ℂ (fun u => Complex.log ((σ : ℂ) * u)) z :=
        (Complex.differentiableAt_log (Or.inl (by simp [Complex.mul_re]; exact h1))).comp z
          (differentiableAt_id.const_mul (σ : ℂ))
      exact (hP_d.sub ((differentiableAt_const _).add (hlog_d.const_mul _))).differentiableWithinAt
    have herr_bd : ∀ z ∈ closedBall w (|w₀| / 4), ‖errF z‖ ≤ M_del * Real.exp (-c_exp / h) := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hcb_sec z hz
      exact (hsector i σ hσ z h1 h2 h3).2.2
    have hc := norm_deriv_le_of_closedBall herr_diff (by positivity : 0 < |w₀| / 4) Subset.rfl herr_bd
    have hw_sec := hcb_sec w (mem_closedBall_self (by positivity))
    have hP_dw := (hsector i σ hσ w hw_sec.1 hw_sec.2.1 hw_sec.2.2).2.1
    have hσ_ne : (σ : ℂ) ≠ 0 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re, mul_zero] at hw_sec; linarith [hw_sec.1]
    have hlog_dw : HasDerivAt (fun u => Complex.log ((σ : ℂ) * u)) w⁻¹ w := by
      have h1 := (Complex.hasDerivAt_log (Or.inl (by simp [Complex.mul_re]; exact hw_sec.1))).comp w
        ((hasDerivAt_id' w).const_mul (σ : ℂ))
      exact h1.congr_deriv (by field_simp [hσ_ne, hw_ne])
    have herr_dw : deriv errF w = deriv (delayHolo pack ρ₂_s loc K bk i) w - ((h : ℂ) * w)⁻¹ := by
      have h1 : HasDerivAt errF (deriv (delayHolo pack ρ₂_s loc K bk i) w - (0 + (h : ℂ)⁻¹ * w⁻¹)) w :=
        hP_dw.hasDerivAt.sub ((hasDerivAt_const w (delayConst pack ρ₂_s loc K bk i j : ℂ)).add (hlog_dw.const_mul (h : ℂ)⁻¹))
      rw [h1.deriv, zero_add, mul_inv_rev, mul_comm]
    rw [herr_dw] at hc
    calc ‖deriv (delayHolo pack ρ₂_s loc K bk i) w - ((h : ℂ) * w)⁻¹‖
        ≤ M_del * Real.exp (-c_exp / h) / (|w₀| / 4) := hc
      _ = (4 * M_del / |w₀|) * Real.exp (-c_exp / h) := by ring

/-- Under `SplittingHypothesis`, the logarithmic delay approximation holds with uniform exponential
error `M_del * exp(-c_exp / h)` (`c_exp = π ρ₂_s / 2`) across all nonzero `w` with `‖h w‖ ≤ B_s`
(both on real `ℝ \ {0}` and on the complex sectors), and its derivative satisfies
`‖deriv P(w) - (h w)⁻¹‖ ≤ (4 M_del / |w₀|) * exp(-c_exp / h)` on relative disks `ball w₀ (|w₀| / 4)`. -/
theorem delayHolo_exp_asymp_and_deriv {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {B_s : ℝ} (hBs0 : 0 < B_s) :
    ∃ M_del ≥ 0, ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := Splitting.R01.hSaddle K
      let c_exp := Real.pi * ρ₂_s / 2
      0 < K ∧ K ≤ loc.K₀' ∧ h_mult k = h ∧ 0 < b k ∧
      (∀ i : Bool, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        ∀ w : ℂ, 0 < σ * w.re → |w.im| < σ * w.re → ‖(h : ℂ) * w‖ ≤ B_s →
          let j : Bool := if 0 < σ then i else !i
          ‖(b k : ℂ) * w‖ < pack.RA / 32 ∧
          DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K (b k) i) w ∧
          ‖delayHolo pack ρ₂_s loc K (b k) i w -
            ((delayConst pack ρ₂_s loc K (b k) i j : ℂ) + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * w))‖ ≤
            M_del * Real.exp (-c_exp / h)) ∧
      (∀ i : Bool, ∀ w : ℝ, w ≠ 0 → |h * w| ≤ B_s →
        let j : Bool := if 0 < w then i else !i
        |delayReal pack ρ₂_s loc K (b k) i w - (delayConst pack ρ₂_s loc K (b k) i j + h⁻¹ * Real.log |w|)| ≤
          M_del * Real.exp (-c_exp / h)) ∧
      (∀ i : Bool, ∀ w₀ : ℝ, w₀ ≠ 0 → |h * w₀| ≤ B_s / 2 →
        ∀ w ∈ ball (w₀ : ℂ) (|w₀| / 4),
          ‖deriv (delayHolo pack ρ₂_s loc K (b k) i) w - ((h : ℂ) * w)⁻¹‖ ≤
            (4 * M_del / |w₀|) * Real.exp (-c_exp / h)) := by
  obtain ⟨_, C_b, hCb, hb_upper⟩ := splitting_slope_asymp_and_b_bound hρ_pos hρ_lt loc hsplit
  set c_exp : ℝ := Real.pi * ρ₂_s / 2
  have hc_pos : 0 < c_exp := by dsimp [c_exp]; positivity
  set M_del : ℝ := (4 / pack.RA) * (4 * C_b * B_s + 2 * loc.d * Real.sqrt (C_b * B_s))
  have hMdel0 : 0 ≤ M_del := by dsimp [M_del]; have := pack.hRA; have := loc.hd_pos; positivity
  refine ⟨M_del, hMdel0, ?_⟩
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  have hh_lim : Tendsto (fun k => Splitting.R01.hSaddle (K k)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Splitting.R01.tendsto_hSaddle_zero.comp hKt) ?_
    filter_upwards [self_mem_nhdsWithin,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds pack.hK₀))] with k (hk0 : 0 < k) hK_le
    exact (pack.hSaddle_bds (by unfold K; positivity) hK_le).1
  have hexp_sm : ∀ c > 0, Tendsto (fun k => Real.exp (-c / Splitting.R01.hSaddle (K k)) /
      Splitting.R01.hSaddle (K k) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun c hc => by
    have hinv : Tendsto (fun h : ℝ => c / h) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
    have h1 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hinv).const_mul (c⁻¹ ^ 2)).comp hh_lim
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hh_lim.eventually self_mem_nhdsWithin] with k (hh0 : 0 < Splitting.R01.hSaddle (K k))
    simp only [Function.comp_apply]
    rw [show -(c / Splitting.R01.hSaddle (K k)) = -c / Splitting.R01.hSaddle (K k) by ring]
    field_simp [hc.ne', hh0.ne']
  have hbw_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k) ^ 2) <
        min (pack.RA / 32) (loc.d ^ 2) :=
    (by simpa using (hexp_sm (2 * Real.pi * ρ₂_s) (by positivity)).const_mul (C_b * B_s) :
      Tendsto (fun k => C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) /
        Splitting.R01.hSaddle (K k) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0)).eventually
      (Iio_mem_nhds (lt_min (by have := pack.hRA; positivity) (by have := loc.hd_pos; positivity)))
  have hfac_le1 : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      Real.exp (-c_exp / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k) ^ 2 ≤ 1 :=
    (hexp_sm c_exp hc_pos).eventually (Iic_mem_nhds (by norm_num))
  have hh_le1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), Splitting.R01.hSaddle (K k) ≤ 1 :=
    hh_lim.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num)))
  filter_upwards [self_mem_nhdsWithin, hsplit.pos_b, hb_upper,
    splitting_identity_eventually hρ_pos hρ_lt loc hsplit.conn_data, hbw_sm, hfac_le1, hh_le1] with
      k (_hk0 : 0 < k) hb0 hb_hi hid hbw_lt hfac1 hh1
  have hK0 : 0 < SmallParameterStandardMap.K k := hid.1
  have hKK' : SmallParameterStandardMap.K k ≤ loc.K₀' := hid.2.1
  have hhm : h_mult k = Splitting.R01.hSaddle (SmallParameterStandardMap.K k) := hid.2.2.1
  rw [hhm] at hb_hi
  obtain ⟨h1, h2, h3⟩ := delayHolo_exp_point hρ_pos loc hK0 hKK' hb0 hCb hBs0 hh1 hb_hi hbw_lt hfac1
  exact ⟨hK0, hKK', hhm, hb0, h1, h2, h3⟩

end SmallParameterStandardMap.ReturnGeom.R02
