module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b2b2_KickHoloAsymp

@[expose] public section

/-!
# `R02` Stage 4a1: Logarithmic Delay Map `delayHolo` / `delayMap`, Analyticity, Reversibility, and Exponential Asymptotics

Builds on `Step3b2b2_KickHoloAsymp` (`R02` Sec 5) to define the exact logarithmic delay
`P_{ij}(w) = (g_i + g_j - L_wait(b w)) / h + (sgn_i + sgn_j) / 3` and the delay shear map
`delayMap i (x, w) = (x + P_{ij}(w), w)` on the complex sectors `{0 < σ * Re w, |Im w| < σ * Re w}`:
1. `A_sub_one_le` and `I_sub_id_le`: quadratic closeness `‖I(e) - e‖ ≤ ‖e‖² / RA`.
2. `delayConst_symm`, `delayHolo_symm`, `delayHolo_real`, `delayMap_rev`: exact symmetry `P_{ij} = P_{ji}`,
   realness on `ℝ \ {0}`, and exact reversibility `revDiag (T_j (revDiag (T_i p))) = p`.
3. `delayHolo_diff_and_asymp`: holomorphy, unit determinant `det D(delayMap) = 1`, and explicit
   `O((‖b w‖ / h) * (1 + |log(d² / ‖b w‖)|))` error bound on the complex sectors.
4. `delayHolo_exp_asymp_and_deriv`: under `SplittingHypothesis`, uniform `O(e^{-c_exp / h})`
   error across ALL nonzero `w` with `‖h w‖ ≤ B_s` (real and complex sectors) plus Cauchy derivative
   estimate `deriv P(w) = 1 / (h w) + O(e^{-c_exp / h} / |w₀|)` on relative disks `ball w₀ (|w₀| / 4)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Quantitative Taylor bounds for `A_can` and `I_of_E` -/

lemma A_sub_one_le (pack : SaddleChartsPack) {K : ℝ} (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀)
    {I : ℂ} (hI : ‖I‖ ≤ pack.RA / 4) :
    ‖pack.A_can K I - 1‖ ≤ (1 / (4 * pack.RA)) * ‖I‖ := by
  have hRA : 0 < pack.RA := pack.hRA
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (fun z => pack.A_can K z - 1) ((0 : ℂ) + (s : ℂ) * (I - 0)) ∧
      ‖deriv (fun z => pack.A_can K z - 1) ((0 : ℂ) + (s : ℂ) * (I - 0))‖ ≤ 1 / (4 * pack.RA) := by
    intro s hs
    set z : ℂ := (0 : ℂ) + (s : ℂ) * (I - 0)
    have hz_le : ‖z‖ ≤ pack.RA / 4 := by
      dsimp only [z]; rw [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hI
    have hsub : closedBall z (pack.RA / 2) ⊆ ball (0 : ℂ) pack.RA := fun w hw => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hw
      have ht := norm_add_le (w - z) z; rw [sub_add_cancel] at ht; linarith
    have hdiff_cb : DifferentiableOn ℂ (fun w => pack.A_can K w - 1) (closedBall z (pack.RA / 2)) :=
      ((pack.A_diff hK0 hKK₀).sub (differentiableOn_const 1)).mono hsub
    refine ⟨((pack.A_diff hK0 hKK₀).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).sub (differentiableAt_const 1), ?_⟩
    have hc := norm_deriv_le_of_closedBall hdiff_cb (by positivity : 0 < pack.RA / 2) Subset.rfl
      (fun w hw => pack.A_bd hK0 hKK₀ w (hsub hw))
    exact hc.trans (by rw [show (1 / 8 : ℝ) / (pack.RA / 2) = 1 / (4 * pack.RA) by field_simp [hRA.ne']; ring])
  have hmvt := complex_mvt_line (f := fun z => pack.A_can K z - 1) (a := 0) (b := I)
    (M := 1 / (4 * pack.RA)) (fun s hs => (hder s hs).1) (fun s hs => (hder s hs).2)
  simpa [pack.A_zero hK0 hKK₀] using hmvt

lemma I_sub_id_le (pack : SaddleChartsPack) {K : ℝ} (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀)
    {e : ℂ} (he : ‖e‖ ≤ pack.RA / 32) :
    ‖pack.I_of_E K e - e‖ ≤ (1 / pack.RA) * ‖e‖ ^ 2 := by
  have hRA : 0 < pack.RA := pack.hRA
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (fun z => pack.I_of_E K z - z) ((0 : ℂ) + (s : ℂ) * (e - 0)) ∧
      ‖deriv (fun z => pack.I_of_E K z - z) ((0 : ℂ) + (s : ℂ) * (e - 0))‖ ≤ (1 / pack.RA) * ‖e‖ := by
    intro s hs
    set z : ℂ := (0 : ℂ) + (s : ℂ) * (e - 0)
    have hz_le : ‖z‖ ≤ ‖e‖ := by
      dsimp only [z]; rw [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hz_16 : z ∈ ball (0 : ℂ) (pack.RA / 16) := mem_ball_zero_iff.mpr (by linarith)
    have hd : HasDerivAt (fun u => pack.I_of_E K u - u) ((pack.A_can K (pack.I_of_E K z))⁻¹ - 1) z :=
      (pack.I_der hK0 hKK₀ z hz_16).sub (hasDerivAt_id' z)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hI_le := (pack.I_inv hK0 hKK₀ z (mem_closedBall_zero_iff.mpr (by linarith))).2.1
    have hI_RA : pack.I_of_E K z ∈ ball (0 : ℂ) pack.RA := mem_ball_zero_iff.mpr (by linarith)
    have hA_bd := pack.A_bd hK0 hKK₀ _ hI_RA
    have hA_ge : 7 / 8 ≤ ‖pack.A_can K (pack.I_of_E K z)‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (-(pack.A_can K (pack.I_of_E K z) - 1))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at ht
      rw [show (1 : ℂ) + (pack.A_can K (pack.I_of_E K z) - 1) = pack.A_can K (pack.I_of_E K z) by ring] at ht
      linarith
    have hA_ne : pack.A_can K (pack.I_of_E K z) ≠ 0 := by intro h0; rw [h0, norm_zero] at hA_ge; linarith
    have heq : (pack.A_can K (pack.I_of_E K z))⁻¹ - 1 =
        -(pack.A_can K (pack.I_of_E K z) - 1) / pack.A_can K (pack.I_of_E K z) := by
      field_simp [hA_ne]; ring
    rw [heq, norm_div, norm_neg]
    have hnum : ‖pack.A_can K (pack.I_of_E K z) - 1‖ ≤ (1 / (2 * pack.RA)) * ‖e‖ := by
      calc ‖pack.A_can K (pack.I_of_E K z) - 1‖
          ≤ (1 / (4 * pack.RA)) * ‖pack.I_of_E K z‖ := A_sub_one_le pack hK0 hKK₀ (by linarith)
        _ ≤ (1 / (4 * pack.RA)) * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ ≤ (1 / (4 * pack.RA)) * (2 * ‖e‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 / (2 * pack.RA)) * ‖e‖ := by ring
    calc ‖pack.A_can K (pack.I_of_E K z) - 1‖ / ‖pack.A_can K (pack.I_of_E K z)‖
        ≤ ((1 / (2 * pack.RA)) * ‖e‖) / (7 / 8) := div_le_div₀ (by positivity) hnum (by norm_num) hA_ge
      _ ≤ (1 / pack.RA) * ‖e‖ := by
          have : (0 : ℝ) ≤ (1 / pack.RA) * ‖e‖ := by positivity
          have : ((1 / (2 * pack.RA)) * ‖e‖) / (7 / 8) = (4 / 7) * ((1 / pack.RA) * ‖e‖) := by
            field_simp [hRA.ne']; ring
          linarith
  have hmvt := complex_mvt_line (f := fun z => pack.I_of_E K z - z) (a := 0) (b := e)
    (M := (1 / pack.RA) * ‖e‖) (fun s hs => (hder s hs).1) (fun s hs => (hder s hs).2)
  rw [pack.I_zero hK0 hKK₀, sub_zero, sub_zero, sub_zero] at hmvt
  calc ‖pack.I_of_E K e - e‖ ≤ (1 / pack.RA) * ‖e‖ * ‖e‖ := hmvt
    _ = (1 / pack.RA) * ‖e‖ ^ 2 := by ring

/-! ## 2. Exact logarithmic delay `delayHolo`, `delayReal`, and shear `delayMap` -/

/-- Exact real delay constant `c_{ij,k} = (g_i + g_j - log(d² / b)) / h + (sgn_i + sgn_j) / 3`. -/
noncomputable def delayConst (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i j : Bool) : ℝ :=
  let h := Splitting.R01.hSaddle K
  let g_i := -symCrossingTime pack ρ₂_s loc K (sheetSign i)
  let g_j := -symCrossingTime pack ρ₂_s loc K (sheetSign j)
  (g_i + g_j - Real.log (loc.d ^ 2 / b_k)) / h + (sheetSign i + sheetSign j) / 3

lemma delayConst_symm (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i j : Bool) :
    delayConst pack ρ₂_s loc K b_k i j = delayConst pack ρ₂_s loc K b_k j i := by
  unfold delayConst; ring

/-- Complex logarithmic waiting time `L_wait(b w) = log(d² / (σ I(b w))) / A(I(b w))`,
where `σ = sgn(Re w)`. -/
noncomputable def delayWaitHolo (pack : SaddleChartsPack) (d K b_k : ℝ) (w : ℂ) : ℂ :=
  let σ : ℝ := if 0 < w.re then 1 else -1
  let I_w := pack.I_of_E K ((b_k : ℂ) * w)
  Complex.log ((d : ℂ) ^ 2 / ((σ : ℂ) * I_w)) / pack.A_can K I_w

/-- Complex logarithmic delay `P_{ij}(w)` (`R02` (7)) on `{Re w ≠ 0}` with `j = if 0 < Re w then i else !i`. -/
noncomputable def delayHolo (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (w : ℂ) : ℂ :=
  let h := Splitting.R01.hSaddle K
  let j : Bool := if 0 < w.re then i else !i
  let g_i := -symCrossingTime pack ρ₂_s loc K (sheetSign i)
  let g_j := -symCrossingTime pack ρ₂_s loc K (sheetSign j)
  (((g_i + g_j : ℝ) : ℂ) - delayWaitHolo pack loc.d K b_k w) / (h : ℂ) +
    (((sheetSign i + sheetSign j) / 3 : ℝ) : ℂ)

/-- Real logarithmic delay `P_{ij}(w)` on `ℝ \ {0}`. -/
noncomputable def delayReal (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (w : ℝ) : ℝ :=
  (delayHolo pack ρ₂_s loc K b_k i (w : ℂ)).re

/-- Delay shear map `T_i(x, w) = (x + delayHolo i w, w)`. -/
noncomputable def delayMap (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + delayHolo pack ρ₂_s loc K b_k i p.2, p.2)

lemma delayHolo_symm (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) {w : ℂ} :
    let j : Bool := if 0 < w.re then i else !i
    delayHolo pack ρ₂_s loc K b_k j w = delayHolo pack ρ₂_s loc K b_k i w := by
  dsimp only [delayHolo]
  split_ifs with hpos
  · rfl
  · simp only [Bool.not_not]
    have h1 : -symCrossingTime pack ρ₂_s loc K (sheetSign (!i)) + -symCrossingTime pack ρ₂_s loc K (sheetSign i) =
        -symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign (!i)) := by ring
    have h2 : sheetSign (!i) + sheetSign i = sheetSign i + sheetSign (!i) := by ring
    rw [h1, h2]

/-- Exact global reversibility of `delayMap`: `revDiag (T_j (revDiag (T_i p))) = p`. -/
lemma delayMap_rev (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) :
    let j : Bool := if 0 < p.2.re then i else !i
    revDiag (delayMap pack ρ₂_s loc K b_k j (revDiag (delayMap pack ρ₂_s loc K b_k i p))) = p := by
  dsimp only [revDiag, delayMap]
  have hsym := delayHolo_symm pack ρ₂_s loc K b_k i (w := p.2)
  dsimp only at hsym
  rw [hsym]; ext <;> ring

lemma delayHolo_real {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K b_k w : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hb0 : 0 < b_k)
    (hw_ne : w ≠ 0) (hbw : |b_k * w| ≤ pack.RA / 32) (i : Bool) :
    (delayHolo pack ρ₂_s loc K b_k i (w : ℂ)).im = 0 := by
  have hRA : 0 < pack.RA := pack.hRA
  set σ : ℝ := if 0 < w then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσw_pos : 0 < σ * w := by
    dsimp [σ]; split_ifs with h
    · linarith
    · have : w < 0 := lt_of_le_of_ne (not_lt.mp h) hw_ne
      linarith
  have hI_im : (pack.I_of_E K ((b_k * w : ℝ) : ℂ)).im = 0 :=
    pack.I_real hK0 hKK₀ (b_k * w) (by linarith)
  have hI_sub : ‖pack.I_of_E K ((b_k * w : ℝ) : ℂ) - ((b_k * w : ℝ) : ℂ)‖ ≤ (1 / 32) * |b_k * w| := by
    have h1 := I_sub_id_le pack hK0 hKK₀ (e := ((b_k * w : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    calc ‖pack.I_of_E K ((b_k * w : ℝ) : ℂ) - ((b_k * w : ℝ) : ℂ)‖
        ≤ (1 / pack.RA) * |b_k * w| ^ 2 := h1
      _ = (|b_k * w| / pack.RA) * |b_k * w| := by ring
      _ ≤ (1 / 32) * |b_k * w| := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hRA).mpr (by linarith)) (abs_nonneg _)
  have hσI_pos : 0 < σ * (pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re := by
    have hre := (Complex.abs_re_le_norm (pack.I_of_E K ((b_k * w : ℝ) : ℂ) - ((b_k * w : ℝ) : ℂ))).trans hI_sub
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    have hσ_eq : |σ * (pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re - σ * (b_k * w)| ≤ (1 / 32) * (b_k * (σ * w)) := by
      rw [← mul_sub, abs_mul, hσ_abs, one_mul]
      have hab : |b_k * w| = b_k * (σ * w) := by
        rw [abs_mul, abs_of_pos hb0]; dsimp [σ] at hσw_pos ⊢; split_ifs with h
        · rw [abs_of_pos h]; ring
        · have : w < 0 := lt_of_le_of_ne (not_lt.mp h) hw_ne; rw [abs_of_neg this]; ring
      linarith
    linarith [(abs_le.mp hσ_eq).1, mul_pos hb0 hσw_pos]
  have hI_eq : pack.I_of_E K ((b_k : ℂ) * (w : ℂ)) = ((pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re : ℂ) := by
    rw [← Complex.ofReal_mul]; exact Complex.ext rfl (by simpa using hI_im)
  have hA_im : (pack.A_can K (pack.I_of_E K ((b_k : ℂ) * (w : ℂ)))).im = 0 := by
    rw [hI_eq]
    have hI_le : |(pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re| ≤ pack.RA := by
      have h1 := (Complex.abs_re_le_norm _).trans (pack.I_inv hK0 hKK₀ ((b_k * w : ℝ) : ℂ)
        (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith))).2.1
      rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
    exact pack.A_real hK0 hKK₀ _ hI_le
  have hA_eq : pack.A_can K (pack.I_of_E K ((b_k : ℂ) * (w : ℂ))) =
      ((pack.A_can K (pack.I_of_E K ((b_k : ℂ) * (w : ℂ)))).re : ℂ) :=
    Complex.ext rfl (by simpa using hA_im)
  have hwait_im : (delayWaitHolo pack loc.d K b_k (w : ℂ)).im = 0 := by
    unfold delayWaitHolo; dsimp only
    have hσ_c : (if (0 : ℝ) < (w : ℂ).re then (1 : ℝ) else -1) = σ := by simp [σ]
    rw [hσ_c, hA_eq, Complex.div_ofReal_im, hI_eq]
    have harg_pos : 0 < loc.d ^ 2 / (σ * (pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re) :=
      div_pos (sq_pos_of_pos loc.hd_pos) hσI_pos
    have harg_eq : (loc.d : ℂ) ^ 2 / ((σ : ℂ) * ((pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re : ℂ)) =
        ((loc.d ^ 2 / (σ * (pack.I_of_E K ((b_k * w : ℝ) : ℂ)).re) : ℝ) : ℂ) := by push_cast; rfl
    rw [harg_eq, ← Complex.ofReal_log harg_pos.le, Complex.ofReal_im, zero_div]
  unfold delayHolo; dsimp only
  simp [Complex.add_im, Complex.div_ofReal_im, Complex.sub_im, hwait_im]

/-! ## 3. Sector holomorphy, unit determinant, and explicit logarithmic error bound -/

private lemma norm_log_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (fun u => Complex.log (1 + u)) ((0 : ℂ) + (s : ℂ) * (z - 0)) ∧
      ‖deriv (fun u => Complex.log (1 + u)) ((0 : ℂ) + (s : ℂ) * (z - 0))‖ ≤ 2 := fun s hs => by
    set u : ℂ := (0 : ℂ) + (s : ℂ) * (z - 0)
    have hu_le : ‖u‖ ≤ 1 / 2 := by
      dsimp only [u]; rw [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
    have hre_pos : 0 < (1 + u).re := by
      have := (Complex.abs_re_le_norm u).trans hu_le
      simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp this).1]
    have h1u_ge : 1 / 2 ≤ ‖1 + u‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (-u); rw [sub_neg_eq_add, norm_one, norm_neg] at ht; linarith
    have hd : HasDerivAt (fun v : ℂ => Complex.log (1 + v)) (1 + u)⁻¹ u :=
      ((Complex.hasDerivAt_log (Or.inl hre_pos)).comp u ((hasDerivAt_id' u).const_add 1)).congr_deriv (mul_one _)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, norm_inv]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hmvt := complex_mvt_line (f := fun u => Complex.log (1 + u)) (a := 0) (b := z) (M := 2)
    (fun s hs => (hder s hs).1) (fun s hs => (hder s hs).2)
  simpa using hmvt

/-- On the open complex sector `{0 < σ * Re w, |Im w| < σ * Re w, ‖b_k * w‖ < RA / 32}`,
`delayHolo` is holomorphic, `delayMap` has unit complex Jacobian determinant, and `delayHolo`
satisfies the explicit logarithmic error bound. -/
theorem delayHolo_diff_and_asymp {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K b_k σ : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hb0 : 0 < b_k) (hσ : σ = 1 ∨ σ = -1)
    (i : Bool) {w : ℂ}
    (hw_re : 0 < σ * w.re) (hw_im : |w.im| < σ * w.re)
    (hbw : ‖(b_k : ℂ) * w‖ < pack.RA / 32) :
    let h := Splitting.R01.hSaddle K
    let j : Bool := if 0 < σ then i else !i
    DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K b_k i) w ∧
    (∀ x : ℂ, DifferentiableAt ℂ (delayMap pack ρ₂_s loc K b_k i) (x, w) ∧
      (jacMat (delayMap pack ρ₂_s loc K b_k i) (x, w)).det = 1) ∧
    ‖delayHolo pack ρ₂_s loc K b_k i w -
      ((delayConst pack ρ₂_s loc K b_k i j : ℂ) + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * w))‖ ≤
      (4 / pack.RA) * (‖(b_k : ℂ) * w‖ / h) * (4 + |Real.log (loc.d ^ 2 / ‖(b_k : ℂ) * w‖)|) := by
  have hRA : 0 < pack.RA := pack.hRA
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set h := Splitting.R01.hSaddle K
  set j : Bool := if 0 < σ then i else !i
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_n : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ_ne : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hb_cne : (b_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re, mul_zero] at hw_re; linarith
  have hbw_pos : 0 < ‖(b_k : ℂ) * w‖ := norm_pos_iff.mpr (mul_ne_zero hb_cne hw_ne)
  -- Local agreement on a neighborhood of `w` where `0 < σ * z.re` fixes the branch sign
  have hsign_eq : ∀ z : ℂ, 0 < σ * z.re →
      (if 0 < z.re then (1 : ℝ) else -1) = σ ∧ (if 0 < z.re then i else !i) = j := fun z hz => by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hz; simp [hz, j]
    · have hzneg : ¬(0 < z.re) := by linarith
      simp [hzneg, j]
  have hre_I_pos : ∀ z : ℂ, 0 < σ * z.re → |z.im| < σ * z.re → ‖(b_k : ℂ) * z‖ < pack.RA / 32 →
      0 < ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z)).re ∧
      0 < ((loc.d : ℂ) ^ 2 / ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z))).re := fun z hzr hzi hzb => by
    have hz_n : ‖z‖ ≤ 2 * (σ * z.re) := by
      have ht := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have hre_abs : |z.re| = σ * z.re := by
        rcases hσ with rfl | rfl
        · rw [one_mul] at hzr ⊢; exact abs_of_pos hzr
        · rw [abs_of_neg (by linarith)]; ring
      linarith
    have hI_err := I_sub_id_le pack hK0 hKK₀ hzb.le
    have hre_diff : |((σ : ℂ) * (pack.I_of_E K ((b_k : ℂ) * z) - (b_k : ℂ) * z)).re| ≤
        (1 / 16) * (b_k * (σ * z.re)) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hσ_n, one_mul]
      calc ‖pack.I_of_E K ((b_k : ℂ) * z) - (b_k : ℂ) * z‖
          ≤ (1 / pack.RA) * ‖(b_k : ℂ) * z‖ ^ 2 := hI_err
        _ = (‖(b_k : ℂ) * z‖ / pack.RA) * (b_k * ‖z‖) := by
            rw [sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]; ring
        _ ≤ (1 / 32) * (b_k * (2 * (σ * z.re))) := mul_le_mul ((div_le_iff₀ hRA).mpr (by linarith))
            (mul_le_mul_of_nonneg_left hz_n hb0.le) (by positivity) (by norm_num)
        _ = (1 / 16) * (b_k * (σ * z.re)) := by ring
    have hσbz : ((σ : ℂ) * ((b_k : ℂ) * z)).re = b_k * (σ * z.re) := by
      simp [Complex.mul_re]; ring
    have h1 : 0 < ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z)).re := by
      have hsub : ((σ : ℂ) * (pack.I_of_E K ((b_k : ℂ) * z) - (b_k : ℂ) * z)).re =
          ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z)).re - b_k * (σ * z.re) := by
        rw [mul_sub, Complex.sub_re, hσbz]
      rw [hsub] at hre_diff
      linarith [(abs_le.mp hre_diff).1, mul_pos hb0 hzr]
    refine ⟨h1, ?_⟩
    rw [div_eq_mul_inv, show (loc.d : ℂ) ^ 2 = ((loc.d ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]
    exact mul_pos (sq_pos_of_pos loc.hd_pos) (div_pos h1 (Complex.normSq_pos.mpr (by intro h0; rw [h0, Complex.zero_re] at h1; linarith)))
  -- Holomorphy of `delayHolo` at `w`
  have hP_diff : DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K b_k i) w := by
    let g_loc : ℂ → ℂ := fun z =>
      (((-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j) : ℝ) : ℂ) -
        Complex.log ((loc.d : ℂ) ^ 2 / ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z))) /
          pack.A_can K (pack.I_of_E K ((b_k : ℂ) * z))) / (h : ℂ) +
      (((sheetSign i + sheetSign j) / 3 : ℝ) : ℂ)
    have hU : IsOpen {z : ℂ | 0 < σ * z.re} :=
      isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
    have hev : delayHolo pack ρ₂_s loc K b_k i =ᶠ[𝓝 w] g_loc := by
      filter_upwards [hU.mem_nhds hw_re] with z hz
      unfold delayHolo delayWaitHolo; dsimp only [g_loc]
      rw [(hsign_eq z hz).1, (hsign_eq z hz).2]
    have hI_at : DifferentiableAt ℂ (fun z => pack.I_of_E K ((b_k : ℂ) * z)) w :=
      ((pack.I_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).comp
        w (differentiableAt_id.const_mul (b_k : ℂ))
    have hI_inv_w := pack.I_inv hK0 hKK₀ ((b_k : ℂ) * w) (mem_closedBall_zero_iff.mpr (by linarith))
    have hA_at : DifferentiableAt ℂ (fun z => pack.A_can K (pack.I_of_E K ((b_k : ℂ) * z))) w :=
      ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
        have := mem_closedBall_zero_iff.mp hI_inv_w.1; linarith)))).comp w hI_at
    have hA_ne : pack.A_can K (pack.I_of_E K ((b_k : ℂ) * w)) ≠ 0 := by
      have hbd := pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr (by
        have := mem_closedBall_zero_iff.mp hI_inv_w.1; linarith))
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hbd; linarith
    have hσI_ne : (σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * w) ≠ 0 := by
      intro h0; have := (hre_I_pos w hw_re hw_im hbw).1; rw [h0, Complex.zero_re] at this; linarith
    have hlog_at : DifferentiableAt ℂ
        (fun z => Complex.log ((loc.d : ℂ) ^ 2 / ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z)))) w :=
      (Complex.differentiableAt_log (Or.inl (hre_I_pos w hw_re hw_im hbw).2)).comp
        (f := fun z => (loc.d : ℂ) ^ 2 / ((σ : ℂ) * pack.I_of_E K ((b_k : ℂ) * z))) w
        ((differentiableAt_const _).div (hI_at.const_mul (σ : ℂ)) hσI_ne)
    have hg_at : DifferentiableAt ℂ g_loc w :=
      (((differentiableAt_const _).sub (hlog_at.div hA_at hA_ne)).div_const _).add (differentiableAt_const _)
    exact hg_at.congr_of_eventuallyEq hev
  -- Holomorphy and unit determinant of `delayMap`
  have hT_dd : ∀ x : ℂ, DifferentiableAt ℂ (delayMap pack ρ₂_s loc K b_k i) (x, w) ∧
      (jacMat (delayMap pack ρ₂_s loc K b_k i) (x, w)).det = 1 := fun x => by
    have hP_f : HasFDerivAt (fun p : ℂ × ℂ => delayHolo pack ρ₂_s loc K b_k i p.2)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (delayHolo pack ρ₂_s loc K b_k i) w)).comp
          (ContinuousLinearMap.snd ℂ ℂ ℂ)) (x, w) :=
      HasFDerivAt.comp (g := delayHolo pack ρ₂_s loc K b_k i) (x, w)
        hP_diff.hasDerivAt.hasFDerivAt (hasFDerivAt_snd (𝕜 := ℂ))
    have h1 : HasFDerivAt (delayMap pack ρ₂_s loc K b_k i)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ +
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv (delayHolo pack ρ₂_s loc K b_k i) w)).comp
            (ContinuousLinearMap.snd ℂ ℂ ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) (x, w) :=
      ((hasFDerivAt_fst (𝕜 := ℂ)).add hP_f).prodMk (hasFDerivAt_snd (𝕜 := ℂ))
    refine ⟨h1.differentiableAt, ?_⟩
    rw [jacMat, h1.fderiv, Matrix.det_fin_two]; simp
  refine ⟨hP_diff, hT_dd, ?_⟩
  -- Explicit logarithmic error estimate
  set e : ℂ := (b_k : ℂ) * w
  set I_w : ℂ := pack.I_of_E K e
  set A_w : ℂ := pack.A_can K I_w
  set r : ℂ := (I_w - e) / e
  have he_ne : e ≠ 0 := mul_ne_zero hb_cne hw_ne
  have hr_bd : ‖r‖ ≤ (1 / pack.RA) * ‖e‖ := by
    dsimp only [r]; rw [norm_div]
    calc ‖I_w - e‖ / ‖e‖ ≤ ((1 / pack.RA) * ‖e‖ ^ 2) / ‖e‖ := div_le_div_of_nonneg_right (I_sub_id_le pack hK0 hKK₀ hbw.le) (norm_nonneg _)
      _ = (1 / pack.RA) * ‖e‖ := by field_simp [hbw_pos.ne']
  have hr_32 : ‖r‖ ≤ 1 / 32 := hr_bd.trans (by rw [div_mul_eq_mul_div, one_mul]; exact (div_le_iff₀ hRA).mpr (by linarith))
  have h1r_re : 0 < (1 + r).re := by
    have := (Complex.abs_re_le_norm r).trans hr_32; simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp this).1]
  have h1r_im : |(Complex.log (1 + r)).im| < Real.pi / 4 := by
    have h1 := (Complex.abs_im_le_norm _).trans ((norm_log_one_add_le (by linarith)).trans (by linarith : 2 * ‖r‖ ≤ 1 / 16))
    linarith [Real.pi_gt_three]
  have hσw_im : |(Complex.log ((σ : ℂ) * w)).im| < Real.pi / 4 := by
    rw [Complex.log_im]
    have harg_re : ((σ : ℂ) * w).re = σ * w.re := by simp [Complex.mul_re]
    have harg_im : |((σ : ℂ) * w).im| < ((σ : ℂ) * w).re := by
      rw [harg_re]; simp [Complex.mul_im, abs_mul, hσ_abs]; exact hw_im
    have hne : (σ : ℂ) * w ≠ 0 := mul_ne_zero hσ_ne hw_ne
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos (((σ : ℂ) * w).arg) := by
      rw [Complex.cos_arg hne, Real.cos_pi_div_four, harg_re]
      have hsq : ‖(σ : ℂ) * w‖ ^ 2 < 2 * (σ * w.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, harg_re]
        have him2 : ((σ : ℂ) * w).im ^ 2 < (σ * w.re) ^ 2 := by
          rw [← sq_abs ((σ : ℂ) * w).im, ← sq_abs (σ * w.re), abs_of_pos hw_re]
          exact sq_lt_sq' (by linarith [abs_nonneg ((σ : ℂ) * w).im]) (by rw [← harg_re]; exact harg_im)
        nlinarith
      have hnorm_lt : ‖(σ : ℂ) * w‖ < Real.sqrt 2 * (σ * w.re) := by
        have h1 : ‖(σ : ℂ) * w‖ ^ 2 < (Real.sqrt 2 * (σ * w.re)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
        nlinarith [norm_nonneg ((σ : ℂ) * w), mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hw_re]
      rw [div_lt_div_iff₀ (by norm_num) (norm_pos_iff.mpr hne)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hw_re]
    by_contra hge; push Not at hge
    have harg_le : |((σ : ℂ) * w).arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hcos_le : Real.cos (((σ : ℂ) * w).arg) ≤ Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs (((σ : ℂ) * w).arg)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by positivity, harg_le⟩ hge
    linarith
  -- Split `Complex.log (d² / (σ I_w)) = log(d² / b) - log(σ w) - log(1 + r)` via `Complex.log_exp`
  have hlog_split : Complex.log ((loc.d : ℂ) ^ 2 / ((σ : ℂ) * I_w)) =
      (Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w) - Complex.log (1 + r) := by
    have harg : (loc.d : ℂ) ^ 2 / ((σ : ℂ) * I_w) =
        Complex.exp ((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w) - Complex.log (1 + r)) := by
      rw [Complex.exp_sub, Complex.exp_sub, ← Complex.ofReal_exp,
        Real.exp_log (div_pos (sq_pos_of_pos loc.hd_pos) hb0),
        Complex.exp_log (mul_ne_zero hσ_ne hw_ne),
        Complex.exp_log (by intro h0; rw [h0, Complex.zero_re] at h1r_re; linarith)]
      have hIw_eq : I_w = e * (1 + r) := by dsimp only [r]; field_simp [he_ne]; ring
      rw [hIw_eq]; dsimp only [e]; push_cast; field_simp [hb_cne, hσ_ne, hw_ne,
        (by intro h0; rw [h0, Complex.zero_re] at h1r_re; linarith : (1 + r) ≠ 0)]
    have him_lt : |((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w) - Complex.log (1 + r)).im| < Real.pi := by
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
      have ht := abs_sub (-((Complex.log ((σ : ℂ) * w)).im)) ((Complex.log (1 + r)).im)
      rw [abs_neg] at ht; linarith [Real.pi_pos]
    rw [harg, Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le]
  -- Bound `‖delayWaitHolo - (log(d² / b) - log(σ w))‖`
  have hI_inv_e := pack.I_inv hK0 hKK₀ e (mem_closedBall_zero_iff.mpr (by linarith))
  have hA_sub : ‖A_w - 1‖ ≤ (1 / (2 * pack.RA)) * ‖e‖ := by
    calc ‖A_w - 1‖ ≤ (1 / (4 * pack.RA)) * ‖I_w‖ := A_sub_one_le pack hK0 hKK₀ (by linarith [hI_inv_e.2.1])
      _ ≤ (1 / (4 * pack.RA)) * (2 * ‖e‖) := mul_le_mul_of_nonneg_left hI_inv_e.2.1 (by positivity)
      _ = (1 / (2 * pack.RA)) * ‖e‖ := by ring
  have hA_ge : 7 / 8 ≤ ‖A_w‖ := by
    have hbd := pack.A_bd hK0 hKK₀ I_w (mem_ball_zero_iff.mpr (by linarith [hI_inv_e.2.1]))
    have ht := norm_sub_norm_le (1 : ℂ) (-(A_w - 1)); simp only [sub_neg_eq_add, norm_one, norm_neg] at ht
    rw [show (1 : ℂ) + (A_w - 1) = A_w by ring] at ht; linarith
  have hA_ne : A_w ≠ 0 := by intro h0; rw [h0, norm_zero] at hA_ge; linarith
  have hL0_norm : ‖(Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w)‖ ≤
      |Real.log (loc.d ^ 2 / ‖e‖)| + Real.pi / 4 := by
    have hre : ((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w)).re =
        Real.log (loc.d ^ 2 / ‖e‖) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.log_re, norm_mul, hσ_n, one_mul]
      rw [Real.log_div (sq_pos_of_pos loc.hd_pos).ne' hb0.ne',
        Real.log_div (sq_pos_of_pos loc.hd_pos).ne' hbw_pos.ne',
        show ‖e‖ = b_k * ‖w‖ by dsimp [e]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0],
        Real.log_mul hb0.ne' (norm_pos_iff.mpr hw_ne).ne']
      ring
    have him : |((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w)).im| ≤ Real.pi / 4 := by
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]; exact hσw_im.le
    have ht := norm_add_le ((((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w)).re : ℂ))
      ((((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w)).im : ℂ) * Complex.I)
    rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, hre] at ht
    linarith
  have hwait_err : ‖delayWaitHolo pack loc.d K b_k w - ((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w))‖ ≤
      (4 / pack.RA) * ‖e‖ * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|) := by
    unfold delayWaitHolo; rw [(hsign_eq w hw_re).1]
    change ‖Complex.log ((loc.d : ℂ) ^ 2 / ((σ : ℂ) * I_w)) / A_w - _‖ ≤ _
    rw [hlog_split]
    set L0 : ℂ := (Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w)
    have hsplit : (L0 - Complex.log (1 + r)) / A_w - L0 =
        (-(A_w - 1) * L0 - Complex.log (1 + r)) / A_w := by field_simp [hA_ne]; ring
    rw [hsplit, norm_div]
    have hnum : ‖-(A_w - 1) * L0 - Complex.log (1 + r)‖ ≤
        (1 / (2 * pack.RA)) * ‖e‖ * (|Real.log (loc.d ^ 2 / ‖e‖)| + Real.pi / 4) + (2 / pack.RA) * ‖e‖ := by
      have ht := norm_sub_le (-(A_w - 1) * L0) (Complex.log (1 + r))
      rw [norm_mul, norm_neg] at ht
      have hm1 := mul_le_mul hA_sub hL0_norm (norm_nonneg _) (by positivity)
      have hm2 : ‖Complex.log (1 + r)‖ ≤ (2 / pack.RA) * ‖e‖ :=
        (norm_log_one_add_le (by linarith)).trans (by
          calc 2 * ‖r‖ ≤ 2 * ((1 / pack.RA) * ‖e‖) := mul_le_mul_of_nonneg_left hr_bd (by norm_num)
            _ = (2 / pack.RA) * ‖e‖ := by ring)
      linarith
    calc ‖-(A_w - 1) * L0 - Complex.log (1 + r)‖ / ‖A_w‖
        ≤ ((1 / (2 * pack.RA)) * ‖e‖ * (|Real.log (loc.d ^ 2 / ‖e‖)| + Real.pi / 4) + (2 / pack.RA) * ‖e‖) / (7 / 8) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hA_ge
      _ ≤ (4 / pack.RA) * ‖e‖ * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|) := by
          have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
          have he_ra : 0 ≤ ‖e‖ / pack.RA := by positivity
          have hl_nn : 0 ≤ |Real.log (loc.d ^ 2 / ‖e‖)| := abs_nonneg _
          have h1 : ((1 / (2 * pack.RA)) * ‖e‖ * (|Real.log (loc.d ^ 2 / ‖e‖)| + Real.pi / 4) + (2 / pack.RA) * ‖e‖) / (7 / 8) ≤
              (‖e‖ / pack.RA) * ((4 / 7) * (|Real.log (loc.d ^ 2 / ‖e‖)| + 1) + 16 / 7) := by
            have heq1 : ((1 / (2 * pack.RA)) * ‖e‖ * (|Real.log (loc.d ^ 2 / ‖e‖)| + Real.pi / 4) + (2 / pack.RA) * ‖e‖) / (7 / 8) =
                (‖e‖ / pack.RA) * ((4 / 7) * (|Real.log (loc.d ^ 2 / ‖e‖)| + Real.pi / 4) + 16 / 7) := by
              field_simp [hRA.ne']; ring
            rw [heq1]; exact mul_le_mul_of_nonneg_left (by linarith) he_ra
          have h2 : (‖e‖ / pack.RA) * ((4 / 7) * (|Real.log (loc.d ^ 2 / ‖e‖)| + 1) + 16 / 7) ≤
              (‖e‖ / pack.RA) * (4 * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|)) :=
            mul_le_mul_of_nonneg_left (by linarith) he_ra
          linarith [show (‖e‖ / pack.RA) * (4 * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|)) =
              (4 / pack.RA) * ‖e‖ * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|) by ring]
  have hdiff_eq : delayHolo pack ρ₂_s loc K b_k i w -
      ((delayConst pack ρ₂_s loc K b_k i j : ℂ) + (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * w)) =
      -(delayWaitHolo pack loc.d K b_k w - ((Real.log (loc.d ^ 2 / b_k) : ℂ) - Complex.log ((σ : ℂ) * w))) / (h : ℂ) := by
    unfold delayHolo delayConst; dsimp only; rw [(hsign_eq w hw_re).2]
    have hh_cne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
    change (((-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j) : ℝ) : ℂ) -
        delayWaitHolo pack loc.d K b_k w) / (h : ℂ) + (((sheetSign i + sheetSign j) / 3 : ℝ) : ℂ) -
        (((((-symCrossingTime pack ρ₂_s loc K (sheetSign i) + -symCrossingTime pack ρ₂_s loc K (sheetSign j) -
          Real.log (loc.d ^ 2 / b_k)) / h + (sheetSign i + sheetSign j) / 3 : ℝ) : ℂ)) +
          (h : ℂ)⁻¹ * Complex.log ((σ : ℂ) * w)) = _
    push_cast; field_simp [hh_cne]; ring
  rw [hdiff_eq, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
  calc ‖delayWaitHolo pack loc.d K b_k w - _‖ / h
      ≤ ((4 / pack.RA) * ‖e‖ * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|)) / h := div_le_div_of_nonneg_right hwait_err hh0.le
    _ = (4 / pack.RA) * (‖e‖ / h) * (4 + |Real.log (loc.d ^ 2 / ‖e‖)|) := by ring


end SmallParameterStandardMap.ReturnGeom.R02
