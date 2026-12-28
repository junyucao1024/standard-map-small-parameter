module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b1_PhysicalOrbitEq

@[expose] public section

/-!
# `R02` Stage 4a2b2: Return-Time Asymptotics and Chart-Frame Intertwining

Builds on `Step4a2b1_PhysicalOrbitEq` to prove:
1. `physReturnTime_pos_and_asymp`: under `SplittingHypothesis`, positivity `0 < physWaitSteps`
   and sharp logarithmic return-time law `|τ - (3 / h) * (log(h / b) - log |h * w'|)| ≤ M / h`.
2. `physOrbit_chartFrame_intertwines`: off seams (`x ∈ (0, 1)`, `X_out - ⌊X_out⌋ ∈ (0, 1)`, `w' ≠ 0`),
   the real Jacobian `D_step` of `sectionLiftStep` intertwines `cocycleProd (standardMap k) (standardDerivMat k)`
   via `chartFrame := (sectionEmbJacMat)⁻¹`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Return-time positivity and sharp logarithmic asymptotics -/

private lemma physReturnTime_point {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s)
    {K bk C_b B_s M_del : ℝ} (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hb0 : 0 < bk)
    (hCb : 0 < C_b) (hBs0 : 0 < B_s) (hMdel0 : 0 ≤ M_del)
    (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hb_hi : bk ≤ C_b * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K))
    (heh_le : Real.exp (-Real.pi * ρ₂_s / Splitting.R01.hSaddle K) ≤ Splitting.R01.hSaddle K)
    (hbig : Real.pi * ρ₂_s / Splitting.R01.hSaddle K - Real.log (C_b * B_s / loc.d ^ 2) > 10 + M_del)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc K (sheetSign s)| < 1 / 4)
    (hρ_pos : 0 < ρ₂_s)
    {i : Bool} {x w : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hx'_dist : |((kickMap pack ρ₂_s loc K (sheetSign i) bk ((x : ℂ), (w : ℂ))).1.re) - x| < 1)
    (hw'_ne : (kickMap pack ρ₂_s loc K (sheetSign i) bk ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hhw' : |Splitting.R01.hSaddle K * (kickMap pack ρ₂_s loc K (sheetSign i) bk ((x : ℂ), (w : ℂ))).2.re| ≤ B_s)
    (hdel_err :
      let w' := (kickMap pack ρ₂_s loc K (sheetSign i) bk ((x : ℂ), (w : ℂ))).2.re
      let j : Bool := if 0 < w' then i else !i
      |delayReal pack ρ₂_s loc K bk i w' -
        (delayConst pack ρ₂_s loc K bk i j + (Splitting.R01.hSaddle K)⁻¹ * Real.log |w'|)| ≤
        M_del * Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle K)) :
    let h := Splitting.R01.hSaddle K
    let w' := (kickMap pack ρ₂_s loc K (sheetSign i) bk ((x : ℂ), (w : ℂ))).2.re
    let M : ℝ := 6 * loc.H + 3 * |Real.log (loc.d ^ 2)| + 3 * M_del + 30
    0 < physWaitSteps pack ρ₂_s loc K bk i (x, w) ∧
    |(physReturnTime pack ρ₂_s loc K bk i (x, w) : ℝ) -
      (3 / h) * (Real.log (h / bk) - Real.log |h * w'|)| ≤ M / h := by
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  set w_out := kickMap pack ρ₂_s loc K (sheetSign i) bk ((x : ℂ), (w : ℂ))
  set x' : ℝ := w_out.1.re
  set w' : ℝ := w_out.2.re
  set j : Bool := if 0 < w' then i else !i
  set X_out : ℝ := x' + delayReal pack ρ₂_s loc K bk i w'
  have hx'_bd : |x'| ≤ 2 := by
    have h1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h2 := abs_add_le (x' - x) x; rw [sub_add_cancel] at h2; linarith
  have hexp_le1 : Real.exp (-(Real.pi * ρ₂_s / 2) / h) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos Real.pi_pos hρ_pos]) hh0.le)
  have hdel_M : |delayReal pack ρ₂_s loc K bk i w' -
      (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|)| ≤ M_del :=
    hdel_err.trans (mul_le_of_le_one_right hMdel0 hexp_le1)
  have hlog_eq : Real.log (loc.d ^ 2 / bk) - Real.log |w'| =
      Real.log (loc.d ^ 2) + (Real.log (h / bk) - Real.log |h * w'|) := by
    have hw'_pos : 0 < |w'| := abs_pos.mpr hw'_ne
    rw [Real.log_div (sq_pos_of_pos loc.hd_pos).ne' hb0.ne',
      Real.log_div hh0.ne' hb0.ne', abs_mul, abs_of_pos hh0,
      Real.log_mul hh0.ne' hw'_pos.ne']
    ring
  have hlog_lb : Real.pi * ρ₂_s / h - Real.log (C_b * B_s / loc.d ^ 2) ≤
      Real.log (loc.d ^ 2 / bk) - Real.log |w'| := by
    have hw'_pos : 0 < |w'| := abs_pos.mpr hw'_ne
    have hw'_le : |w'| ≤ B_s / h := by rw [abs_mul, abs_of_pos hh0] at hhw'; exact (le_div_iff₀' hh0).mpr hhw'
    have hbw'_le : bk * |w'| ≤ (C_b * B_s) * Real.exp (-Real.pi * ρ₂_s / h) := by
      have hsplit_e : Real.exp (-2 * Real.pi * ρ₂_s / h) / h ≤ Real.exp (-Real.pi * ρ₂_s / h) := by
        rw [div_le_iff₀ hh0]
        calc Real.exp (-2 * Real.pi * ρ₂_s / h)
            = Real.exp (-Real.pi * ρ₂_s / h) * Real.exp (-Real.pi * ρ₂_s / h) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.pi * ρ₂_s / h) * h := mul_le_mul_of_nonneg_left heh_le (Real.exp_nonneg _)
      calc bk * |w'| ≤ (C_b * Real.exp (-2 * Real.pi * ρ₂_s / h)) * (B_s / h) :=
            mul_le_mul hb_hi hw'_le (abs_nonneg _) (by positivity)
        _ = (C_b * B_s) * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by ring
        _ ≤ (C_b * B_s) * Real.exp (-Real.pi * ρ₂_s / h) := mul_le_mul_of_nonneg_left hsplit_e (by positivity)
    have hquot : (loc.d ^ 2 / (C_b * B_s)) * Real.exp (Real.pi * ρ₂_s / h) ≤ loc.d ^ 2 / (bk * |w'|) := by
      have hpos1 : 0 < C_b * B_s := mul_pos hCb hBs0
      have hpos2 : 0 < bk * |w'| := mul_pos hb0 hw'_pos
      rw [le_div_iff₀ hpos2]
      calc (loc.d ^ 2 / (C_b * B_s)) * Real.exp (Real.pi * ρ₂_s / h) * (bk * |w'|)
          ≤ (loc.d ^ 2 / (C_b * B_s)) * Real.exp (Real.pi * ρ₂_s / h) * ((C_b * B_s) * Real.exp (-Real.pi * ρ₂_s / h)) :=
            mul_le_mul_of_nonneg_left hbw'_le (by have := loc.hd_pos; positivity)
        _ = loc.d ^ 2 * (Real.exp (Real.pi * ρ₂_s / h) * Real.exp (-Real.pi * ρ₂_s / h)) := by field_simp [hpos1.ne']
        _ = loc.d ^ 2 := by rw [← Real.exp_add, show Real.pi * ρ₂_s / h + -Real.pi * ρ₂_s / h = 0 by ring, Real.exp_zero, mul_one]
    have hlog_mono := Real.log_le_log (by have := loc.hd_pos; positivity) hquot
    rw [Real.log_mul (by have := loc.hd_pos; positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div (sq_pos_of_pos loc.hd_pos).ne' (mul_pos hCb hBs0).ne',
      Real.log_div (sq_pos_of_pos loc.hd_pos).ne' (mul_pos hb0 hw'_pos).ne',
      Real.log_mul hb0.ne' hw'_pos.ne'] at hlog_mono
    rw [Real.log_div (sq_pos_of_pos loc.hd_pos).ne' hb0.ne',
      Real.log_div (mul_pos hCb hBs0).ne' (sq_pos_of_pos loc.hd_pos).ne']
    linarith
  have hconst_eq : delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'| =
      ((-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)) -
        (Real.log (loc.d ^ 2 / bk) - Real.log |w'|)) / h + (sheetSign i + sheetSign j) / 3 := by
    unfold delayConst; dsimp only; rw [show Splitting.R01.hSaddle K = h from rfl]
    field_simp [hh0.ne']; ring
  have hsgn_bd : |sheetSign i + sheetSign j| ≤ 2 := by
    cases i <;> by_cases hw : 0 < w' <;> simp [j, sheetSign, hw] <;> norm_num
  have hX_out_lt : X_out < -2 := by
    have h1 : delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'| ≤
        -(10 + M_del) / h + 1 / (2 * h) + 2 / 3 := by
      rw [hconst_eq]
      have hg : -symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j) ≤ 1 / 2 := by
        linarith [(abs_lt.mp (ht₀ i)).1, (abs_lt.mp (ht₀ j)).1]
      have hnum : (-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)) -
          (Real.log (loc.d ^ 2 / bk) - Real.log |w'|) ≤ 1 / 2 - (10 + M_del) := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum hh0.le
      have hs : (sheetSign i + sheetSign j) / 3 ≤ 2 / 3 := by linarith [(abs_le.mp hsgn_bd).2]
      linarith [show (1 / 2 - (10 + M_del)) / h = -(10 + M_del) / h + 1 / (2 * h) by ring]
    have h2 : delayReal pack ρ₂_s loc K bk i w' ≤ (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|) + M_del := by
      linarith [(abs_le.mp hdel_M).2]
    have hinv_ge : 4 ≤ 1 / h := by rw [le_div_iff₀ hh0]; linarith
    have h9 : -(10 + M_del) / h + 1 / (2 * h) + M_del = -(19 / 2) * (1 / h) - M_del * (1 / h - 1) := by ring
    have h10 : 0 ≤ M_del * (1 / h - 1) := mul_nonneg hMdel0 (by linarith)
    have hx'2 : x' ≤ 2 := (abs_le.mp hx'_bd).2
    dsimp only [X_out]
    linarith only [h1, h2, hinv_ge, h9, h10, hx'2]
  have hr_pos : 0 < physWaitSteps pack ρ₂_s loc K bk i (x, w) := by
    have hfl_lt : (⌊X_out⌋ : ℝ) < -2 := (Int.floor_le X_out).trans_lt hX_out_lt
    have hfl_le : ⌊X_out⌋ ≤ -3 := by
      have : (⌊X_out⌋ : ℝ) < ((-2 : ℤ) : ℝ) := by exact_mod_cast hfl_lt
      have : ⌊X_out⌋ < -2 := by exact_mod_cast this
      omega
    unfold physWaitSteps; dsimp only
    change 0 < (if i then (1 : ℤ) else -1) + (if j then (1 : ℤ) else -1) - 3 * ⌊X_out⌋
    cases i <;> by_cases hw : 0 < w' <;> simp only [j, hw, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] <;> omega
  refine ⟨hr_pos, ?_⟩
  have hr_cast : ((physWaitSteps pack ρ₂_s loc K bk i (x, w)).toNat : ℝ) =
      (sheetSign i + sheetSign j) - 3 * (⌊X_out⌋ : ℝ) := by
    have h1 : (((physWaitSteps pack ρ₂_s loc K bk i (x, w)).toNat : ℕ) : ℝ) =
        (physWaitSteps pack ρ₂_s loc K bk i (x, w) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_pos.le
    rw [h1]; unfold physWaitSteps; dsimp only
    change (((if i then (1 : ℤ) else -1) + (if j then (1 : ℤ) else -1) - 3 * ⌊X_out⌋ : ℤ) : ℝ) = _
    cases i <;> by_cases hw : 0 < w' <;> simp [j, hw, sheetSign] <;> ring
  have hN_bd := flightSteps_dist (H := loc.H) (K := K) (by linarith [loc.hH_ge]) hh0
  have h3N_le : |(3 * (flightSteps loc.H K : ℝ)) - 6 * loc.H / h| ≤ 3 := by
    have h1 : (3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) =
        3 * ((flightSteps loc.H K : ℝ) * h - 2 * loc.H) / h := by field_simp [hh0.ne']; ring
    rw [h1, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hh0, div_le_iff₀ hh0]
    linarith
  have hfl_err : |X_out - (⌊X_out⌋ : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le X_out, Int.lt_floor_add_one X_out]
  have htau_eq : (physReturnTime pack ρ₂_s loc K bk i (x, w) : ℝ) -
      (3 / h) * (Real.log (h / bk) - Real.log |h * w'|) =
      (3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) + 6 * loc.H / h +
      3 * (X_out - (⌊X_out⌋ : ℝ)) - 3 * x' -
      3 * (delayReal pack ρ₂_s loc K bk i w' - (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|)) -
      3 * (-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)) / h +
      3 * Real.log (loc.d ^ 2) / h := by
    unfold physReturnTime; push_cast; rw [hr_cast, hconst_eq, hlog_eq]
    dsimp only [X_out]; field_simp [hh0.ne']; ring
  rw [htau_eq]
  have h1 : |3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h| ≤ 3 / h :=
    h3N_le.trans (by rw [le_div_iff₀ hh0]; linarith)
  have h2 : |6 * loc.H / h| = 6 * loc.H / h := abs_of_pos (by have := loc.hH_ge; positivity)
  have h3 : |3 * (X_out - (⌊X_out⌋ : ℝ))| ≤ 3 / h := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |X_out - (⌊X_out⌋ : ℝ)| ≤ 3 * 1 := by linarith
      _ ≤ 3 / h := by rw [le_div_iff₀ hh0]; linarith
  have h4 : |3 * x'| ≤ 6 / h := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |x'| ≤ 6 := by linarith
      _ ≤ 6 / h := by rw [le_div_iff₀ hh0]; linarith
  have h5 : |3 * (delayReal pack ρ₂_s loc K bk i w' - (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|))| ≤
      3 * M_del / h := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |_| ≤ 3 * M_del := by linarith
      _ ≤ 3 * M_del / h := by rw [le_div_iff₀ hh0]; nlinarith [hMdel0]
  have h6 : |3 * (-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)) / h| ≤
      3 / h := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hh0]
    have hg : |-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)| ≤ 1 / 2 := by
      have := abs_add_le (-symCrossingTime pack ρ₂_s loc K (sheetSign i)) (-symCrossingTime pack ρ₂_s loc K (sheetSign j))
      rw [abs_neg, abs_neg] at this; linarith [ht₀ i, ht₀ j]
    exact div_le_div_of_nonneg_right (by linarith) hh0.le
  have h7 : |3 * Real.log (loc.d ^ 2) / h| = 3 * |Real.log (loc.d ^ 2)| / h := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hh0]
  have t1 := abs_add_le
    ((3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) + 6 * loc.H / h + 3 * (X_out - (⌊X_out⌋ : ℝ)) - 3 * x' -
      3 * (delayReal pack ρ₂_s loc K bk i w' - (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|)) -
      3 * (-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)) / h)
    (3 * Real.log (loc.d ^ 2) / h)
  have t2 := abs_sub
    ((3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) + 6 * loc.H / h + 3 * (X_out - (⌊X_out⌋ : ℝ)) - 3 * x' -
      3 * (delayReal pack ρ₂_s loc K bk i w' - (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|)))
    (3 * (-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j)) / h)
  have t3 := abs_sub
    ((3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) + 6 * loc.H / h + 3 * (X_out - (⌊X_out⌋ : ℝ)) - 3 * x')
    (3 * (delayReal pack ρ₂_s loc K bk i w' - (delayConst pack ρ₂_s loc K bk i j + h⁻¹ * Real.log |w'|)))
  have t4 := abs_sub ((3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) + 6 * loc.H / h + 3 * (X_out - (⌊X_out⌋ : ℝ))) (3 * x')
  have t5 := abs_add_le ((3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) + 6 * loc.H / h) (3 * (X_out - (⌊X_out⌋ : ℝ)))
  have t6 := abs_add_le (3 * (flightSteps loc.H K : ℝ) - 6 * loc.H / h) (6 * loc.H / h)
  have hsum : 3 / h + 6 * loc.H / h + 3 / h + 6 / h + 3 * M_del / h + 3 / h + 3 * |Real.log (loc.d ^ 2)| / h ≤
      (6 * loc.H + 3 * |Real.log (loc.d ^ 2)| + 3 * M_del + 30) / h := by
    have : 0 < 15 / h := by positivity
    linarith [show (6 * loc.H + 3 * |Real.log (loc.d ^ 2)| + 3 * M_del + 30) / h -
        (3 / h + 6 * loc.H / h + 3 / h + 6 / h + 3 * M_del / h + 3 / h + 3 * |Real.log (loc.d ^ 2)| / h) = 15 / h by ring]
  linarith only [t1, t2, t3, t4, t5, t6, h1, h2, h3, h4, h5, h6, h7, hsum]

/-- Under `SplittingHypothesis`, `physWaitSteps > 0` and `physReturnTime` satisfies
`|τ - (3 / h) * (log(h / b) - log |h * w'|)| ≤ M / h` uniformly for `x ∈ [0, 1)`, `|h w| ≤ B_s`,
`w' ≠ 0`, `|h w'| ≤ B_s`. -/
theorem physReturnTime_pos_and_asymp {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {B_s : ℝ} (hBs0 : 0 < B_s) :
    ∃ M ≥ 0, ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := Splitting.R01.hSaddle K
      0 < K ∧ K ≤ loc.K₀' ∧ h_mult k = h ∧ 0 < b k ∧
      ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 → |h * w| ≤ B_s →
        let w_out := kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))
        let w' := w_out.2.re
        w' ≠ 0 → |h * w'| ≤ B_s →
        0 < physWaitSteps pack ρ₂_s loc K (b k) i (x, w) ∧
        |(physReturnTime pack ρ₂_s loc K (b k) i (x, w) : ℝ) -
          (3 / h) * (Real.log (h / b k) - Real.log |h * w'|)| ≤ M / h := by
  obtain ⟨M_del, hMdel0, hdel⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit hBs0
  have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower (L := 0) le_rfl hBs0 1 (by norm_num)
  obtain ⟨_, C_b, hCb, hb_upper⟩ := splitting_slope_asymp_and_b_bound hρ_pos hρ_lt loc hsplit
  set M : ℝ := 6 * loc.H + 3 * |Real.log (loc.d ^ 2)| + 3 * M_del + 30
  refine ⟨M, by dsimp [M]; have := loc.hH_ge; positivity, ?_⟩
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  have hh_lim : Tendsto (fun k => Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Splitting.R01.tendsto_hSaddle_zero.comp hKt) ?_
    filter_upwards [self_mem_nhdsWithin,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds pack.hK₀))] with k (hk0 : 0 < k) hK_le
    exact (pack.hSaddle_bds (by unfold SmallParameterStandardMap.K; positivity) hK_le).1
  have hlog_big : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      Real.exp (-Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) ≤ Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ∧
      Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) - Real.log (C_b * B_s / loc.d ^ 2) >
        10 + M_del := by
    have hinv : Tendsto (fun h : ℝ => (Real.pi * ρ₂_s) / h) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    have heh : Tendsto (fun k => Real.exp (-Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) /
        Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hinv).const_mul (Real.pi * ρ₂_s)⁻¹).comp hh_lim
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hh_lim.eventually self_mem_nhdsWithin] with k (hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K k))
      simp only [Function.comp_apply, pow_one]
      rw [show -(Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) = -Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) by ring]
      field_simp [Real.pi_pos.ne', hρ_pos.ne', hh0.ne']
    filter_upwards [hh_lim.eventually self_mem_nhdsWithin,
      heh.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      ((hinv.comp hh_lim).atTop_add tendsto_const_nhds).eventually
        (eventually_gt_atTop (10 + M_del))] with k (hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) h1 h2
    exact ⟨(div_le_one hh0).mp h1, h2⟩
  filter_upwards [hkick, hdel, hb_upper, hlog_big] with k hk_ev hd_ev hb_hi ⟨heh_le, hbig⟩
  obtain ⟨hK0, hKK', hhm, hh14, hb0, _, hkick_i⟩ := hk_ev
  obtain ⟨_, _, _, _, _, hdel_real, _⟩ := hd_ev
  rw [hhm] at hb_hi
  refine ⟨hK0, hKK', hhm, hb0, fun i x w hx hhw hw'_ne hhw' => ?_⟩
  have hki := (hkick_i i).2 ((x : ℂ), (w : ℂ)) (by simp)
    (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw)
  have hx'_dist : |((kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).1.re) - x| < 1 := by
    have h1 := (Complex.abs_re_le_norm ((kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).1 - (x : ℂ))).trans_lt hki.2.2.2.1
    simpa [Complex.sub_re] using h1
  exact physReturnTime_point loc hK0 hKK' hb0 hCb hBs0 hMdel0 hh14 hb_hi heh_le hbig
    (fun s => (hkick_i s).1) hρ_pos hx hx'_dist hw'_ne hhw' (hdel_real i _ hw'_ne hhw')

/-! ## 2. Chart-frame intertwining and uniform frame bounds -/

private lemma hasFDerivAt_standardRadianLift (k : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (SmallParameterStandardMap.standardRadianLift k) (realProdMatCLM (SmallParameterStandardMap.standardRadianDeriv k z)) z := by
  have hsin : HasFDerivAt (fun q : ℝ × ℝ => SmallParameterStandardMap.K k * Real.sin q.1)
      ((SmallParameterStandardMap.K k * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have h1 := ((Real.hasDerivAt_sin z.1).const_mul (SmallParameterStandardMap.K k)).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))
    refine h1.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [mul_comm]
  have hp' : HasFDerivAt (fun q : ℝ × ℝ => q.2 + SmallParameterStandardMap.K k * Real.sin q.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (SmallParameterStandardMap.K k * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_snd (𝕜 := ℝ)).add hsin
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ)).add hp').prodMk hp'
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  ext <;> simp [SmallParameterStandardMap.standardRadianDeriv, realProdMatCLM] <;> ring

private lemma realProdMatCLM_comp (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (realProdMatCLM A).comp (realProdMatCLM B) = realProdMatCLM (A * B) := by
  apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma standardMap_iter_radianToTorus (k : ℝ) (z : ℝ × ℝ) (m : ℕ) :
    (SmallParameterStandardMap.standardMap k)^[m] (SmallParameterStandardMap.radianToTorus z) =
      SmallParameterStandardMap.radianToTorus ((SmallParameterStandardMap.standardRadianLift k)^[m] z) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, standardMap_radianToTorus]
    exact congrArg SmallParameterStandardMap.radianToTorus (Prod.ext (by unfold SmallParameterStandardMap.standardRadianLift Splitting.R01.radianStep; ring) rfl)

private lemma hasFDerivAt_standardRadianLift_iter (k : ℝ) (z : ℝ × ℝ) (n : ℕ) :
    HasFDerivAt ((SmallParameterStandardMap.standardRadianLift k)^[n])
      (realProdMatCLM (SmallParameterStandardMap.cocycleProd (SmallParameterStandardMap.standardMap k) (SmallParameterStandardMap.standardDerivMat k)
        (SmallParameterStandardMap.radianToTorus z) n)) z := by
  induction n with
  | zero =>
    have h1 : realProdMatCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; ext <;> simp
    simpa [SmallParameterStandardMap.cocycleProd, SmallParameterStandardMap.cocycleProdGen, h1] using hasFDerivAt_id z
  | succ n ih =>
    have hmat_eq : SmallParameterStandardMap.standardDerivMat k ((SmallParameterStandardMap.standardMap k)^[n] (SmallParameterStandardMap.radianToTorus z)) =
        SmallParameterStandardMap.standardRadianDeriv k ((SmallParameterStandardMap.standardRadianLift k)^[n] z) := by
      rw [standardMap_iter_radianToTorus, standardDerivMat_radianToTorus]
      unfold Splitting.R01.stepMat SmallParameterStandardMap.standardRadianDeriv; rfl
    have hcomp := (hasFDerivAt_standardRadianLift k ((SmallParameterStandardMap.standardRadianLift k)^[n] z)).comp z ih
    rw [realProdMatCLM_comp, ← hmat_eq] at hcomp
    simpa only [Function.iterate_succ', SmallParameterStandardMap.cocycleProd, SmallParameterStandardMap.cocycleProdGen] using hcomp

private lemma continuous_realToComplexPair :
    Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) :=
  (Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)

private lemma hasFDerivAt_sectionEmbRaw {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K b_k : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (s : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign s)| < 1 / 4)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : |b_k * v| < loc.r_E) :
    HasFDerivAt (sectionEmbRaw pack ρ₂_s loc K b_k s)
      (realProdMatCLM (sectionEmbJacMat pack ρ₂_s loc K b_k s (u, v))) (u, v) := by
  have h1 := (sectionEmbTurn_hasFDerivAt_det hρ_pos loc hK0 hKK' hh14 s ht₀ hu hv).1.const_smul (2 * Real.pi)
  have hclm : (2 * Real.pi) • realProdMatCLM ((2 * Real.pi)⁻¹ • sectionEmbJacMat pack ρ₂_s loc K b_k s (u, v)) =
      realProdMatCLM (sectionEmbJacMat pack ρ₂_s loc K b_k s (u, v)) := by
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [mul_add, ← mul_assoc]
  rw [hclm] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  ext <;> simp [sectionEmbTurn, mul_div_cancel₀ _ Real.two_pi_pos.ne']

private lemma continuousOn_ball_int_mul_two_pi_const {p₀ : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hcont : ContinuousOn f (ball p₀ δ))
    (hint : ∀ p ∈ ball p₀ δ, ∃ n : ℤ, f p = (n : ℝ) * (2 * Real.pi)) :
    ∀ p ∈ ball p₀ δ, f p = f p₀ := by
  obtain ⟨n₀, hn0⟩ := hint p₀ (mem_ball_self hδ)
  have hconn := (convex_ball p₀ δ).isPreconnected.image f hcont
  have hmem0 : (n₀ : ℝ) * (2 * Real.pi) ∈ f '' ball p₀ δ := ⟨p₀, mem_ball_self hδ, hn0⟩
  have hsep : ∀ z ∈ f '' ball p₀ δ,
      z = (n₀ : ℝ) * (2 * Real.pi) ∨ 2 * Real.pi ≤ |z - (n₀ : ℝ) * (2 * Real.pi)| := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨m, hm⟩ := hint q hq
    by_cases hmn : m = n₀
    · left; rw [hm, hmn]
    · right; rw [hm, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (n₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |m - n₀| := Int.one_le_abs (sub_ne_zero.mpr hmn)
        exact_mod_cast this
      nlinarith [Real.two_pi_pos]
  intro p hp
  rw [hn0]
  by_contra hne
  have hopen1 : IsOpen {z : ℝ | |z - (n₀ : ℝ) * (2 * Real.pi)| < Real.pi} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hopen2 : IsOpen {z : ℝ | Real.pi < |z - (n₀ : ℝ) * (2 * Real.pi)|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have hcov : f '' ball p₀ δ ⊆
      {z : ℝ | |z - (n₀ : ℝ) * (2 * Real.pi)| < Real.pi} ∪ {z : ℝ | Real.pi < |z - (n₀ : ℝ) * (2 * Real.pi)|} :=
    fun z hz => by
      rcases hsep z hz with rfl | hge
      · left; simpa using Real.pi_pos
      · right; change Real.pi < |z - (n₀ : ℝ) * (2 * Real.pi)|; linarith [Real.pi_pos]
  have hne1 : (f '' ball p₀ δ ∩ {z | |z - (n₀ : ℝ) * (2 * Real.pi)| < Real.pi}).Nonempty :=
    ⟨(n₀ : ℝ) * (2 * Real.pi), hmem0, by simpa using Real.pi_pos⟩
  have hne2 : (f '' ball p₀ δ ∩ {z | Real.pi < |z - (n₀ : ℝ) * (2 * Real.pi)|}).Nonempty := by
    refine ⟨f p, ⟨p, hp, rfl⟩, ?_⟩
    rcases hsep (f p) ⟨p, hp, rfl⟩ with h | h
    · exact absurd h hne
    · change Real.pi < |f p - (n₀ : ℝ) * (2 * Real.pi)|; linarith [Real.pi_pos]
  obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ hopen1 hopen2 hcov hne1 hne2
  change |z - (n₀ : ℝ) * (2 * Real.pi)| < Real.pi at hz1
  change Real.pi < |z - (n₀ : ℝ) * (2 * Real.pi)| at hz2
  linarith

/-- Off seams (`x ∈ (0, 1)`, `X_out - ⌊X_out⌋ ∈ (0, 1)`, `w' ≠ 0`), the real Jacobian `D_lift` of
`sectionLiftStep i` intertwines `cocycleProd (standardMap k) (standardDerivMat k)` via `(sectionEmbJacMat)⁻¹`. -/
theorem physOrbit_chartFrame_intertwines {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {k b_k : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4)
    (hb0 : 0 < b_k) (hKinv : |SmallParameterStandardMap.K k| ≤ kMaxInv 1)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    (i : Bool) {x w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hbw : |b_k * w| < loc.r_E)
    (hw'_ne : (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hbw' : |b_k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re| < loc.r_E)
    (hbw'_32 : |b_k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re| < pack.RA / 32)
    (hr_pos : 0 < physWaitSteps pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w))
    (hx_next_pos : 0 < ((kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re +
      delayReal pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i
        (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re) -
      (⌊(kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re +
        delayReal pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i
          (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re⌋ : ℝ)) :
    let K := SmallParameterStandardMap.K k
    let J_step := jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ))
    let D_step : Matrix (Fin 2) (Fin 2) ℝ := !![(J_step 0 0).re, (J_step 0 1).re; (J_step 1 0).re, (J_step 1 1).re]
    let w_out := kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))
    let w' := w_out.2.re
    let j : Bool := if 0 < w' then i else !i
    let X_out := w_out.1.re + delayReal pack ρ₂_s loc K b_k i w'
    let x_next := X_out - (⌊X_out⌋ : ℝ)
    let τ := physReturnTime pack ρ₂_s loc K b_k i (x, w)
    let z := sectionEmb pack ρ₂_s loc K b_k i (x, w)
    D_step.det = 1 ∧
    (sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w)).det ≠ 0 ∧
    (sectionEmbJacMat pack ρ₂_s loc K b_k j (x_next, w')).det ≠ 0 ∧
    D_step * (sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w))⁻¹ =
      (sectionEmbJacMat pack ρ₂_s loc K b_k j (x_next, w'))⁻¹ *
        SmallParameterStandardMap.cocycleProd (SmallParameterStandardMap.standardMap k) (SmallParameterStandardMap.standardDerivMat k) z τ := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set sgn_i := sheetSign i
  have hsgn_i : sgn_i = 1 ∨ sgn_i = -1 := by cases i <;> simp [sgn_i, sheetSign]
  set w_out := kickMap pack ρ₂_s loc K sgn_i b_k ((x : ℂ), (w : ℂ))
  set w' : ℝ := w_out.2.re
  set j : Bool := if 0 < w' then i else !i
  set X_out : ℝ := w_out.1.re + delayReal pack ρ₂_s loc K b_k i w'
  set x_next : ℝ := X_out - (⌊X_out⌋ : ℝ)
  set τ : ℕ := physReturnTime pack ρ₂_s loc K b_k i (x, w)
  have hW_ddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn_i (by linarith [ht₀ i]) hb0.ne'
    (p := ((x : ℂ), (w : ℂ))) (by simp; positivity) (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbw)
  set σ : ℝ := if 0 < w' then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσw' : 0 < σ * w' := by
    dsimp [σ]; split_ifs with hw
    · linarith
    · have : w' < 0 := lt_of_le_of_ne (not_lt.mp hw) hw'_ne; linarith
  have hw_out_im := hW_ddr.2.2 rfl rfl
  have hT_dd := delayHolo_diff_and_asymp loc hK0 hKK₀ hb0 hσ i (w := w_out.2)
    (by simpa [w'] using hσw') (by rw [hw_out_im.2, abs_zero]; simpa [w'] using hσw')
    (by rw [show w_out.2 = (w' : ℂ) from Complex.ext rfl hw_out_im.2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbw'_32)
  have hlift_diff : DifferentiableAt ℂ (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ)) :=
    (hT_dd.2.1 w_out.1).1.comp ((x : ℂ), (w : ℂ)) hW_ddr.1
  have hlift_det : (jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ))).det = 1 := by
    change (jacMat (delayMap pack ρ₂_s loc K b_k i ∘ kickMap pack ρ₂_s loc K sgn_i b_k) ((x : ℂ), (w : ℂ))).det = 1
    rw [jacMat_comp (hT_dd.2.1 w_out.1).1 hW_ddr.1, Matrix.det_mul, (hT_dd.2.1 w_out.1).2, hW_ddr.2.1, mul_one]
  have hW_contR : ContinuousAt (fun p : ℝ × ℝ => kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))) (x, w) :=
    ContinuousAt.comp (g := kickMap pack ρ₂_s loc K sgn_i b_k) hW_ddr.1.continuousAt continuous_realToComplexPair.continuousAt
  have hL_contR : ContinuousAt (fun p : ℝ × ℝ => sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))) (x, w) :=
    ContinuousAt.comp (g := sectionLiftStep pack ρ₂_s loc K b_k i) hlift_diff.continuousAt continuous_realToComplexPair.continuousAt
  have hL_val_re : ∀ p : ℝ × ℝ, |b_k * p.2| < loc.r_E →
      let wp := kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))
      wp.2.re ≠ 0 → |b_k * wp.2.re| ≤ pack.RA / 32 →
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.im = 0 ∧
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).2.im = 0 ∧
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.re =
        wp.1.re + delayReal pack ρ₂_s loc K b_k i wp.2.re ∧
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).2.re = wp.2.re := by
    intro p hbp wp hwp_ne hwp32
    have hWp := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn_i (by linarith [ht₀ i]) hb0.ne'
      (p := ((p.1 : ℂ), (p.2 : ℂ))) (by simp; positivity) (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbp)
    have himW := hWp.2.2 rfl rfl
    have hwp2_eq : wp.2 = (wp.2.re : ℂ) := Complex.ext rfl himW.2
    have hdel_im := delayHolo_real loc hK0 hKK₀ hb0 hwp_ne hwp32 i
    refine ⟨?_, himW.2, ?_, rfl⟩
    · unfold sectionLiftStep delayMap; dsimp only; rw [Complex.add_im, himW.1, hwp2_eq, hdel_im, add_zero]
    · unfold sectionLiftStep delayMap delayReal; dsimp only; rw [Complex.add_re]
      exact congrArg (_ + ·) (congrArg Complex.re (congrArg (delayHolo pack ρ₂_s loc K b_k i) hwp2_eq))
  have hX_out_eq : (sectionLiftStep pack ρ₂_s loc K b_k i ((x : ℂ), (w : ℂ))).1.re = X_out :=
    (hL_val_re (x, w) hbw hw'_ne hbw'_32.le).2.2.1
  have hcond_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, w),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ |b_k * p.2| < loc.r_E ∧
      let wp := kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))
      0 < σ * wp.2.re ∧ |b_k * wp.2.re| < loc.r_E ∧ |b_k * wp.2.re| < pack.RA / 32 ∧
      (⌊X_out⌋ : ℝ) < (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.re ∧
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.re < (⌊X_out⌋ : ℝ) + 1 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, w), p.1 ∈ Ioo (0 : ℝ) 1 :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds (show (x, w) ∈ Prod.fst ⁻¹' Ioo (0 : ℝ) 1 from hx)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, w), |b_k * p.2| < loc.r_E :=
      (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const).mem_nhds hbw
    have hw2_c : ContinuousAt (fun p : ℝ × ℝ => (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re) (x, w) :=
      (Complex.continuous_re.comp continuous_snd).continuousAt.comp hW_contR
    have hL1_c : ContinuousAt (fun p : ℝ × ℝ => (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.re) (x, w) :=
      (Complex.continuous_re.comp continuous_fst).continuousAt.comp hL_contR
    have h3 := (continuous_const.continuousAt.mul hw2_c).eventually (Ioi_mem_nhds hσw')
    have h4 := (continuous_abs.continuousAt.comp (continuous_const.continuousAt.mul hw2_c)).eventually (Iio_mem_nhds hbw')
    have h5 := (continuous_abs.continuousAt.comp (continuous_const.continuousAt.mul hw2_c)).eventually (Iio_mem_nhds hbw'_32)
    have h6 := hL1_c.eventually (Ioi_mem_nhds (a := (⌊X_out⌋ : ℝ)) (by
      dsimp only; rw [hX_out_eq]; change (⌊X_out⌋ : ℝ) < X_out; linarith [hx_next_pos]))
    have h7 := hL1_c.eventually (Iio_mem_nhds (a := (⌊X_out⌋ : ℝ) + 1) (by
      dsimp only; rw [hX_out_eq]; exact Int.lt_floor_add_one X_out))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with p p1 p2 p3 p4 p5 p6 p7
    exact ⟨p1, p2, p3, p4, p5, p6, p7⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcond_ev
  have hreal_lift : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, w),
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.im = 0 ∧
      (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).2.im = 0 := by
    filter_upwards [hcond_ev] with p hp
    have hne : (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re ≠ 0 := by
      intro h0; have := hp.2.2.1; rw [h0, mul_zero] at this; linarith
    have hv := hL_val_re p hp.2.1 hne hp.2.2.2.2.1.le
    exact ⟨hv.1, hv.2.1⟩
  obtain ⟨hfd_lift, _, hdet_lift⟩ := hasFDerivAt_realPart_of_holo hlift_diff hreal_lift
  rw [hlift_det, Complex.one_re] at hdet_lift
  have hfd_emb_x := sectionEmbTurn_hasFDerivAt_det hρ_pos loc hK0 hKK' hh14 i (ht₀ i) hx hbw
  have hx_next_Ioo : x_next ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx_next_pos, show X_out - (⌊X_out⌋ : ℝ) < 1 by linarith [Int.lt_floor_add_one X_out]⟩
  have hfd_emb_next := sectionEmbTurn_hasFDerivAt_det hρ_pos loc hK0 hKK' hh14 j (ht₀ j) hx_next_Ioo hbw'
  have hdet_emb_x : (sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w)).det ≠ 0 := by
    have h1 := hfd_emb_x.2
    rw [realProdMatCLM_det, Matrix.det_smul, Fintype.card_fin] at h1
    intro h0; rw [h0, mul_zero] at h1
    have hpos : 0 < aOfK K * Splitting.R01.hSaddle K * b_k / (4 * Real.pi ^ 2) := by
      have := aOfK_pos hK0; positivity
    linarith
  have hdet_emb_next : (sectionEmbJacMat pack ρ₂_s loc K b_k j (x_next, w')).det ≠ 0 := by
    have h1 := hfd_emb_next.2
    rw [realProdMatCLM_det, Matrix.det_smul, Fintype.card_fin] at h1
    intro h0; rw [h0, mul_zero] at h1
    have hpos : 0 < aOfK K * Splitting.R01.hSaddle K * b_k / (4 * Real.pi ^ 2) := by
      have := aOfK_pos hK0; positivity
    linarith
  refine ⟨hdet_lift, hdet_emb_x, hdet_emb_next, ?_⟩
  let L_shift : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).1.re - (⌊X_out⌋ : ℝ),
     (sectionLiftStep pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))).2.re)
  let F_lhs : ℝ × ℝ → ℝ × ℝ := fun p => (SmallParameterStandardMap.standardRadianLift k)^[τ] (sectionEmbRaw pack ρ₂_s loc K b_k i p)
  let F_rhs : ℝ × ℝ → ℝ × ℝ := fun p => sectionEmbRaw pack ρ₂_s loc K b_k j (L_shift p)
  have hball_eq_mod : ∀ p ∈ ball (x, w) δ,
      SmallParameterStandardMap.radianToTorus (F_lhs p) = SmallParameterStandardMap.radianToTorus (F_rhs p) := fun p hp => by
    have hcp := hball (by simpa [mem_ball] using hp)
    have hwp_ne : (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re ≠ 0 := by
      intro h0; have := hcp.2.2.1; rw [h0, mul_zero] at this; linarith
    have hv := hL_val_re p hcp.2.1 hwp_ne hcp.2.2.2.2.1.le
    have hfl_p : ⌊(kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).1.re +
        delayReal pack ρ₂_s loc K b_k i (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re⌋ = ⌊X_out⌋ :=
      Int.floor_eq_iff.mpr ⟨by linarith [hv.2.2.1, hcp.2.2.2.2.2.1], by linarith [hv.2.2.1, hcp.2.2.2.2.2.2]⟩
    have hj_p : (if 0 < (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re then i else !i) = j := by
      have hpos_iff : 0 < (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re ↔ 0 < w' := by
        dsimp [σ] at hcp; split_ifs at hcp with hw
        · exact ⟨fun _ => hw, fun _ => by linarith [hcp.2.2.1]⟩
        · have hneg : (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re < 0 := by linarith [hcp.2.2.1]
          exact ⟨fun h => absurd h (not_lt.mpr hneg.le), fun h => absurd h hw⟩
      dsimp [j]; by_cases hw : 0 < w' <;> simp [hw, hpos_iff]
    have hwait_p : physWaitSteps pack ρ₂_s loc K b_k i p = physWaitSteps pack ρ₂_s loc K b_k i (x, w) := by
      unfold physWaitSteps; dsimp only; rw [hj_p, hfl_p]
    have htau_p : physReturnTime pack ρ₂_s loc K b_k i p = τ := by
      change 3 * flightSteps loc.H K + (physWaitSteps pack ρ₂_s loc K b_k i p).toNat =
        3 * flightSteps loc.H K + (physWaitSteps pack ρ₂_s loc K b_k i (x, w)).toNat
      rw [hwait_p]
    have horb := physOrbit_return_eq hρ_pos loc hk0 hKK' hh14 hb0 hKinv ht₀ i
      ⟨hcp.1.1.le, hcp.1.2⟩ hcp.2.1 hwp_ne hcp.2.2.2.1 (by rwa [hwait_p])
    dsimp only at horb; rw [htau_p, hj_p, hfl_p] at horb
    have hLp : L_shift p = ((kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).1.re +
        delayReal pack ρ₂_s loc K b_k i (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re - (⌊X_out⌋ : ℝ),
        (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re) :=
      Prod.ext (by dsimp [L_shift]; rw [hv.2.2.1]) hv.2.2.2
    have hlhs : sectionEmb pack ρ₂_s loc K b_k i p = SmallParameterStandardMap.radianToTorus (sectionEmbRaw pack ρ₂_s loc K b_k i p) := by
      unfold sectionEmb; simp only [hcp.2.1, ↓reduceIte]
    have hrhs : sectionEmb pack ρ₂_s loc K b_k j (L_shift p) = SmallParameterStandardMap.radianToTorus (F_rhs p) := by
      unfold sectionEmb; simp only [show |b_k * (L_shift p).2| < loc.r_E by rw [hLp]; exact hcp.2.2.2.1, ↓reduceIte]; rfl
    rw [hlhs, standardMap_iter_radianToTorus, ← hLp, hrhs] at horb
    exact horb
  have hcont_diff : ContinuousOn (fun p => F_lhs p - F_rhs p) (ball (x, w) δ) := by
    have hcont_lhs : ContinuousOn F_lhs (ball (x, w) δ) := fun p hp => by
      have hcp := hball (by simpa [mem_ball] using hp)
      exact ((hasFDerivAt_standardRadianLift_iter k _ τ).comp p
        (hasFDerivAt_sectionEmbRaw hρ_pos loc hK0 hKK' hh14 i (ht₀ i) hcp.1 hcp.2.1)).continuousAt.continuousWithinAt
    have hcont_rhs : ContinuousOn F_rhs (ball (x, w) δ) := fun p hp => by
      have hcp := hball (by simpa [mem_ball] using hp)
      have hwp_ne : (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re ≠ 0 := by
        intro h0; have := hcp.2.2.1; rw [h0, mul_zero] at this; linarith
      have hv := hL_val_re p hcp.2.1 hwp_ne hcp.2.2.2.2.1.le
      have hWp := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn_i (by linarith [ht₀ i]) hb0.ne'
        (p := ((p.1 : ℂ), (p.2 : ℂ))) (by simp; positivity) (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hcp.2.1)
      have hTp := delayHolo_diff_and_asymp loc hK0 hKK₀ hb0 hσ i (w := (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2)
        hcp.2.2.1 (by rw [(hWp.2.2 rfl rfl).2, abs_zero]; exact hcp.2.2.1)
        (by rw [show (kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2 =
              ((kickMap pack ρ₂_s loc K sgn_i b_k ((p.1 : ℂ), (p.2 : ℂ))).2.re : ℂ) from Complex.ext rfl (hWp.2.2 rfl rfl).2,
              ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hcp.2.2.2.2.1)
      have hLp_cont : ContinuousAt L_shift p := by
        have h1 : ContinuousAt (fun q : ℝ × ℝ => sectionLiftStep pack ρ₂_s loc K b_k i ((q.1 : ℂ), (q.2 : ℂ))) p :=
          ContinuousAt.comp (g := sectionLiftStep pack ρ₂_s loc K b_k i)
            ((hTp.2.1 _).1.comp ((p.1 : ℂ), (p.2 : ℂ)) hWp.1).continuousAt continuous_realToComplexPair.continuousAt
        exact (((Complex.continuous_re.comp continuous_fst).continuousAt.comp h1).sub continuousAt_const).prodMk
          ((Complex.continuous_re.comp continuous_snd).continuousAt.comp h1)
      have hLp_in : (L_shift p).1 ∈ Ioo (0 : ℝ) 1 ∧ |b_k * (L_shift p).2| < loc.r_E :=
        ⟨⟨by dsimp [L_shift]; linarith [hcp.2.2.2.2.2.1], by dsimp [L_shift]; linarith [hcp.2.2.2.2.2.2]⟩,
         by dsimp [L_shift]; rw [hv.2.2.2]; exact hcp.2.2.2.1⟩
      have hraw_c : ContinuousAt (sectionEmbRaw pack ρ₂_s loc K b_k j) (L_shift p) := by
        have := (hasFDerivAt_sectionEmbRaw hρ_pos loc hK0 hKK' hh14 j (ht₀ j) hLp_in.1 hLp_in.2).continuousAt
        rwa [Prod.mk.eta] at this
      exact (hraw_c.comp hLp_cont).continuousWithinAt
    exact hcont_lhs.sub hcont_rhs
  have hint_val : ∀ p ∈ ball (x, w) δ, ∃ n₁ n₂ : ℤ,
      (F_lhs p - F_rhs p).1 = (n₁ : ℝ) * (2 * Real.pi) ∧ (F_lhs p - F_rhs p).2 = (n₂ : ℝ) * (2 * Real.pi) := fun p hp => by
    have heq := hball_eq_mod p hp
    have h1 : (((F_lhs p).1 / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) = (((F_rhs p).1 / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) :=
      congrArg Prod.fst heq
    have h2 : (((F_lhs p).2 / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) = (((F_rhs p).2 / (2 * Real.pi) : ℝ) : SmallParameterStandardMap.Circle) :=
      congrArg Prod.snd heq
    obtain ⟨n₁, hn1⟩ := QuotientAddGroup.eq.mp h1.symm
    obtain ⟨n₂, hn2⟩ := QuotientAddGroup.eq.mp h2.symm
    simp only [zsmul_eq_mul, mul_one] at hn1 hn2
    refine ⟨n₁, n₂, ?_, ?_⟩
    · have : (F_lhs p).1 / (2 * Real.pi) - (F_rhs p).1 / (2 * Real.pi) = (n₁ : ℝ) := by linarith
      rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at this; exact this
    · have : (F_lhs p).2 / (2 * Real.pi) - (F_rhs p).2 / (2 * Real.pi) = (n₂ : ℝ) := by linarith
      rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at this; exact this
  have hdiff_const : ∀ p ∈ ball (x, w) δ, F_lhs p - F_rhs p = F_lhs (x, w) - F_rhs (x, w) := fun p hp =>
    Prod.ext
      (continuousOn_ball_int_mul_two_pi_const hδ (continuous_fst.comp_continuousOn hcont_diff)
        (fun q hq => let ⟨n₁, _, h1, _⟩ := hint_val q hq; ⟨n₁, h1⟩) p hp)
      (continuousOn_ball_int_mul_two_pi_const hδ (continuous_snd.comp_continuousOn hcont_diff)
        (fun q hq => let ⟨_, n₂, _, h2⟩ := hint_val q hq; ⟨n₂, h2⟩) p hp)
  have hL_at_xw : L_shift (x, w) = (x_next, w') := by
    refine Prod.ext ?_ (hL_val_re (x, w) hbw hw'_ne hbw'_32.le).2.2.2
    change (sectionLiftStep pack ρ₂_s loc K b_k i ((x : ℂ), (w : ℂ))).1.re - (⌊X_out⌋ : ℝ) = X_out - (⌊X_out⌋ : ℝ)
    rw [hX_out_eq]
  set D := !![(jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ)) 0 0).re,
        (jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ)) 0 1).re;
      (jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ)) 1 0).re,
        (jacMat (sectionLiftStep pack ρ₂_s loc K b_k i) ((x : ℂ), (w : ℂ)) 1 1).re]
  have hfd_Lshift : HasFDerivAt L_shift (realProdMatCLM D) (x, w) := by
    have h1 := hfd_lift.sub_const ((⌊X_out⌋ : ℝ), (0 : ℝ))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    ext <;> simp [L_shift]
  set A := sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w)
  set B := sectionEmbJacMat pack ρ₂_s loc K b_k j (x_next, w')
  set C := SmallParameterStandardMap.cocycleProd (SmallParameterStandardMap.standardMap k) (SmallParameterStandardMap.standardDerivMat k)
        (sectionEmb pack ρ₂_s loc K b_k i (x, w)) τ
  have hfd_lhs : HasFDerivAt F_lhs (realProdMatCLM (C * A)) (x, w) := by
    have hsec_eq : sectionEmb pack ρ₂_s loc K b_k i (x, w) =
        SmallParameterStandardMap.radianToTorus (sectionEmbRaw pack ρ₂_s loc K b_k i (x, w)) := by
      unfold sectionEmb; simp only [hbw, ↓reduceIte]
    rw [← realProdMatCLM_comp]
    have hstep := hasFDerivAt_standardRadianLift_iter k (sectionEmbRaw pack ρ₂_s loc K b_k i (x, w)) τ
    rw [← hsec_eq] at hstep
    exact hstep.comp (x, w) (hasFDerivAt_sectionEmbRaw hρ_pos loc hK0 hKK' hh14 i (ht₀ i) hx hbw)
  have hfd_rhs : HasFDerivAt F_rhs (realProdMatCLM (B * D)) (x, w) := by
    have h1 : HasFDerivAt (sectionEmbRaw pack ρ₂_s loc K b_k j) (realProdMatCLM B) (L_shift (x, w)) := by
      rw [hL_at_xw]; exact hasFDerivAt_sectionEmbRaw hρ_pos loc hK0 hKK' hh14 j (ht₀ j) hx_next_Ioo hbw'
    have h2 : HasFDerivAt (fun p => sectionEmbRaw pack ρ₂_s loc K b_k j (L_shift p))
        ((realProdMatCLM B).comp (realProdMatCLM D)) (x, w) :=
      HasFDerivAt.comp (x, w) h1 hfd_Lshift
    rw [realProdMatCLM_comp] at h2
    exact h2
  have hfd_eq : realProdMatCLM (C * A) = realProdMatCLM (B * D) := by
    have hev : F_lhs =ᶠ[𝓝 (x, w)] fun p => F_rhs p + (F_lhs (x, w) - F_rhs (x, w)) := by
      filter_upwards [Metric.ball_mem_nhds (x, w) hδ] with p hp
      exact eq_add_of_sub_eq' (hdiff_const p hp)
    exact hfd_lhs.unique ((hfd_rhs.add_const _).congr_of_eventuallyEq hev)
  have hmat_eq : C * A = B * D := by
    ext r c
    fin_cases c
    · have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (1, 0)) hfd_eq
      fin_cases r
      · simpa using congrArg Prod.fst h1
      · simpa using congrArg Prod.snd h1
    · have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (0, 1)) hfd_eq
      fin_cases r
      · simpa using congrArg Prod.fst h1
      · simpa using congrArg Prod.snd h1
  have hA_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_emb_x)
  have hB_inv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet_emb_next)
  calc D * A⁻¹ = (B⁻¹ * B) * (D * A⁻¹) := by rw [hB_inv, Matrix.one_mul]
    _ = B⁻¹ * (B * D) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (C * A) * A⁻¹ := by rw [← hmat_eq]
    _ = B⁻¹ * C * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * C := by rw [hA_inv, Matrix.mul_one]

end SmallParameterStandardMap.ReturnGeom.R02
