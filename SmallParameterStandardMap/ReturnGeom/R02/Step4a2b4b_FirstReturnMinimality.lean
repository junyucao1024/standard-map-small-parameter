module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b4a_ChartRegimes

@[expose] public section

/-!
# `R02` Stage 4a2b4b: First-Return Regimes 2b & 2c and Main Minimality Theorem

Builds on `Step4a2b4a_ChartRegimes` to prove:
1. `firstReturn_regime2b`: excludes `3 (N - M_chart) ≤ m < 3 N` (arrival chart) via `standardMap_injective`
   and `|u_back.2| > d / 3 > d / 25 > |u_dep'.2|`.
2. `firstReturn_regime2c`: excludes `3 M_chart < m < 3 (N - M_chart)` (middle outside flight) via
   `slowStep3_shadow_connLim`, `slowStep_asymp`, and `|z_{q,a}.2| ≥ (7/4) d > (29/20) d ≥ |z'.2|`.
3. `physOrbit_firstReturn_minimal`: combines all four regimes into the full first-return minimality
   theorem for `sectionEmb`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Regime 2b (`3 (N - M_chart) ≤ m < 3 N`) and Regime 2c (`3 M_chart < m < 3 (N - M_chart)`) -/

private lemma firstReturn_regime2b {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {k b_k r_min C_st : ℝ} (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀')
    (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4)
    (hK64 : SmallParameterStandardMap.K k ≤ 1 / 64) (hKinv1 : |SmallParameterStandardMap.K k| ≤ kMaxInv 1) (hb0 : 0 < b_k)
    (ha_small : 2 * aOfK (SmallParameterStandardMap.K k) * (loc.R_s + 2) < 1)
    (hstep_sm : aOfK (SmallParameterStandardMap.K k) * (3 / 8) + C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k) ≤ 1 / 16 ∧
      aOfK (SmallParameterStandardMap.K k) / 3 + C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k) ≤ 1 / 16)
    (hstep1 : ∀ q Y : ℂ, |q.im| ≤ 0 → ‖Y‖ ≤ 1 →
      ‖(slowStep (SmallParameterStandardMap.K k) (q, Y)).1 - (q + (ω : ℂ) + (aOfK (SmallParameterStandardMap.K k) : ℂ) * Y)‖ ≤
        C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k) ∧
      ‖(slowStep (SmallParameterStandardMap.K k) (q, Y)).2 - (Y + ((aOfK (SmallParameterStandardMap.K k) : ℂ) / 3) * Complex.sin (3 * q))‖ ≤
        C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k))
    (hax64 : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart (SmallParameterStandardMap.K k) (pack.Φ_sym (SmallParameterStandardMap.K k)) (pack.A_can (SmallParameterStandardMap.K k)) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64 ∧
      ‖psiChart (SmallParameterStandardMap.K k) (pack.Φ_sym (SmallParameterStandardMap.K k)) (pack.A_can (SmallParameterStandardMap.K k)) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64)
    (hr_rE : r_min ≤ loc.r_E) (hr_d2 : r_min ≤ loc.d ^ 2 / 200)
    (hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    {i i' : Bool} {x w x' w'' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hbw : |b_k * w| < r_min)
    (hbw' : |b_k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re| < r_min)
    (hT_bd : |(flightMapRaw pack (SmallParameterStandardMap.K k) (sheetSign i) loc.d (flightSteps loc.H (SmallParameterStandardMap.K k))
      (((symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) +
        Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * (x - 1 / 2) : ℝ) : ℂ), ((b_k * w : ℝ) : ℂ))).1.re| < 3 / 4)
    (hx' : x' ∈ Ico (0 : ℝ) 1) (hbw'' : |b_k * w''| < r_min)
    {m : ℕ} (hm_lt : m < 3 * flightSteps loc.H (SmallParameterStandardMap.K k))
    (hs_le : ((3 * flightSteps loc.H (SmallParameterStandardMap.K k) - m : ℕ) : ℝ) * (Splitting.R01.hSaddle (SmallParameterStandardMap.K k) / 3) ≤ 2)
    (hcol : (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w)) =
      sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i' (x', w'')) : False := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set N := flightSteps loc.H K
  set sgn_i := sheetSign i
  have hsgn_i : sgn_i = 1 ∨ sgn_i = -1 := by cases i <;> simp [sgn_i, sheetSign]
  have hsgn_i2 : sgn_i ^ 2 = 1 := by rcases hsgn_i with h1 | h1 <;> rw [h1] <;> norm_num
  set t₀_i := symCrossingTime pack ρ₂_s loc K sgn_i
  set t_red : ℝ := t₀_i + h * (x - 1 / 2)
  have ht_lt : |t_red| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith only [ht₀ i, hh14, hh0, this])
  have hbw_rE : |b_k * w| < loc.r_E := hbw.trans_le hr_rE
  have hbw'_rE : |b_k * (kickMap pack ρ₂_s loc K sgn_i b_k ((x : ℂ), (w : ℂ))).2.re| < loc.r_E := hbw'.trans_le hr_rE
  set S := flightMapRaw pack K sgn_i loc.d N
  have hloc_p := loc.hloc hK0 hKK' sgn_i hsgn_i ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
    (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw_rE)
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i) u_dep
  have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw_rE.le.trans loc.hrE_le)
  have hz₀_im : z₀.1.im = 0 ∧ z₀.2.im = 0 := by
    have hn : ‖u_dep‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [Prod.norm_def] at hn; dsimp [z₀]
    rw [show u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)]
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn_i) _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hstart : sectionEmb pack ρ₂_s loc K b_k i (x, w) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K z₀).1.re, (slowToRad K z₀).2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
    simp only [hbw_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
    have hwe : (b_k : ℂ) * (w : ℂ) = ((b_k * w : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2), (b_k : ℂ) * (w : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  set w' : ℝ := (kickMap pack ρ₂_s loc K sgn_i b_k ((x : ℂ), (w : ℂ))).2.re
  set T_r : ℝ := (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).1.re
  have hreal_S := loc.hreal hK0 hKK' sgn_i hsgn_i t_red (b_k * w) (ht_lt.trans (by norm_num)) hbw_rE
  have hS_eq : S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ)) = ((T_r : ℂ), ((b_k * w' : ℝ) : ℂ)) := by
    refine Prod.ext (Complex.ext rfl hreal_S.1) ?_
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
    have hw'_eq : w' = (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).2.re / b_k := by
      dsimp only [w', kickMap]; rw [Complex.ofReal_re, hfl]; push_cast
      have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 0 - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
      rw [hte, Complex.div_ofReal_re]
    exact Complex.ext (by simpa [hw'_eq] using (mul_div_cancel₀ _ hb0.ne').symm) hreal_S.2
  set s : ℕ := 3 * N - m
  set k_back : Fin 3 := ⟨((arrIdx sgn_i).val + 3 - s % 3) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hk_shift : fin3Shift k_back s = arrIdx sgn_i := by
    ext; dsimp [fin3Shift, k_back]; have := (arrIdx sgn_i).isLt; omega
  set u_back := arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d
    (((T_r - (s : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ))
  have hub_im : u_back.1.im = 0 ∧ u_back.2.im = 0 := by
    have hsw : u_back = Prod.swap (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d
        (((-(T_r - (s : ℝ) * (h / 3)) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ))) := by
      dsimp [u_back]; rw [swap_depUV]; push_cast; rw [neg_neg]
    have hd := depUV_real_im pack hK0 hKK₀ (hbw'_rE.le.trans loc.hrE_le) (sgn := sgn_i) (d := loc.d) (t := -(T_r - (s : ℝ) * (h / 3)))
    rw [hsw]; exact ⟨hd.2, hd.1⟩
  have hub_step : ∀ l ≤ s, sigmaCan ((l : ℝ) * (h / 3)) (pack.A_can K) u_back =
      arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d
        (((T_r - ((s - l : ℕ) : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ)) := fun l hl => by
    dsimp only [u_back]
    rw [sigmaCan_arrUV _ (pack.A_can K) (pack.I_of_E K) hsgn_i2 loc.hd_pos.ne']
    have hsub : ((s - l : ℕ) : ℝ) = (s : ℝ) - (l : ℝ) := Nat.cast_sub hl
    congr 2; rw [hsub]; push_cast; ring
  have hball_b : ∀ l ≤ s, sigmaCan ((l : ℝ) * (h / 3)) (pack.A_can K) u_back ∈
      ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := fun l hl => by
    rw [hub_step l hl]
    have htb : |-(T_r - ((s - l : ℕ) : ℝ) * (h / 3))| < 3 := by
      rw [abs_neg]
      have hnn : 0 ≤ ((s - l : ℕ) : ℝ) * (h / 3) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hh0])
      have h1 : ((s - l : ℕ) : ℝ) * (h / 3) ≤ 2 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le s l)) (by linarith [hh0])).trans hs_le
      have h2 := abs_sub T_r (((s - l : ℕ) : ℝ) * (h / 3))
      rw [abs_of_nonneg hnn] at h2; linarith only [h2, h1, hT_bd]
    have hdep_in := (loc.hloc hK0 hKK' sgn_i hsgn_i (((-(T_r - ((s - l : ℕ) : ℝ) * (h / 3)) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ))
      (by simpa using htb) (by simpa using hρ_pos) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw'_rE)).1
    have hsw : arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d
        (((T_r - ((s - l : ℕ) : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ)) =
        Prod.swap (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d
          (((-(T_r - ((s - l : ℕ) : ℝ) * (h / 3)) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ))) := by
      rw [swap_depUV]; push_cast; rw [neg_neg]
    rw [hsw, mem_ball_zero_iff, Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]
    simpa [mem_ball_zero_iff, Prod.norm_def] using hdep_in
  have hzN_eq : (slowStep3 K)^[N] z₀ = psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn_i)
      (arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((T_r : ℂ), ((b_k * w' : ℝ) : ℂ))) := by
    have hwa : arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))) =
        psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn_i) ((slowStep3 K)^[N] z₀) := hloc_p.2.2.2.2.2.2.1
    rw [hS_eq] at hwa
    have hinv_z := hloc_p.2.2.1; rw [hwa]; unfold arrIdx at hinv_z ⊢
    rcases hsgn_i with hs1' | hs1'
    · rw [hs1'] at hinv_z ⊢; simp only [↓reduceIte] at hinv_z ⊢
      have h1 : (slowStep3 K)^[N] z₀ ∈ ball (2 * (ω : ℂ), (0 : ℂ)) (pack.r_inv / 2) := by
        simpa [arrCenter, z₀, u_dep, hs1'] using hinv_z
      exact (pack.Ψinv2_props hK0 hKK₀ _ (ball_subset_ball (by linarith [pack.hr_inv]) h1)).2.2.2.symm
    · rw [hs1'] at hinv_z ⊢; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hinv_z ⊢
      have h1 : (slowStep3 K)^[N] z₀ ∈ ball ((ω : ℂ), (0 : ℂ)) (pack.r_inv / 2) := by
        simpa [arrCenter, z₀, u_dep, hs1', show (-1 : ℝ) ≠ 1 by norm_num] using hinv_z
      exact (pack.Ψinv1_props hK0 hKK₀ _ (ball_subset_ball (by linarith [pack.hr_inv]) h1)).2.2.2.symm
  have hm_back : (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc K b_k i (x, w)) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) k_back u_back)).1.re,
        (slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) k_back u_back)).2.re) := by
    apply (standardMap_injective k).iterate s
    rw [← Function.iterate_add_apply, show s + m = 3 * N by omega, hstart,
      (standardMap_iter3_slowToRad hk0 hKinv1 hz₀_im.1 hz₀_im.2 N).2.2, hzN_eq,
      psiChart_iter_one_step hk0 hKK₀ hKinv1 k_back hub_im.1 hub_im.2 s
        (fun l hl => ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) (hball_b l hl)),
      hk_shift, hub_step s le_rfl]
    rw [show ((s - s : ℕ) : ℝ) = 0 by simp, zero_mul, sub_zero]
  rw [hm_back] at hcol
  have hub_in : u_back ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 32)) := by
    have h0 := hball_b 0 (Nat.zero_le s)
    rw [show sigmaCan ((0 : ℕ) * (h / 3)) (pack.A_can K) u_back = u_back by unfold sigmaCan; simp] at h0
    exact ball_subset_ball (min_le_min le_rfl (by linarith [pack.hr_inv])) h0
  have hub_prod : |u_back.1.re * u_back.2.re| ≤ 2 * r_min := by
    have hpr : u_back.1 * u_back.2 = pack.I_of_E K ((b_k * w' : ℝ) : ℂ) :=
      arrUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn_i2 loc.hd_pos.ne' _
    have hI := (pack.I_inv hK0 hKK₀ ((b_k * w' : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw'_rE, loc.hrE_le, pack.hRA]))).2.1
    rw [Complex.norm_real, Real.norm_eq_abs] at hI
    have hre : ‖u_back.1 * u_back.2‖ = |u_back.1.re * u_back.2.re| := by
      conv_lhs => rw [show u_back.1 = (u_back.1.re : ℂ) from Complex.ext rfl hub_im.1,
        show u_back.2 = (u_back.2.re : ℂ) from Complex.ext rfl hub_im.2]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hre, hpr]; linarith only [hI, hbw']
  obtain ⟨_, hu_eq⟩ := psiChart_loc_and_eq_sectionEmb hρ_pos loc hK0 hKK' hh14 hK64 hKinv1
    ha_small hstep_sm hstep1 hax64 hr_rE hr_ax ht₀ k_back hub_im hub_in hub_prod i' hx' hbw'' hcol
  have h2_eq := congrArg (fun p : ℂ × ℂ => ‖p.2‖) hu_eq
  have hI1_in := (pack.I_inv hK0 hKK₀ ((b_k * w' : ℝ) : ℂ)
    (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw'_rE, loc.hrE_le, pack.hRA]))).1
  have hA1_re : |(pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).re - 1| ≤ 1 / 8 := by
    have := (Complex.abs_re_le_norm _).trans (pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hI1_in).trans_lt (by linarith [pack.hRA])))); simpa using this
  have hbig : loc.d / 3 < ‖u_back.2‖ := by
    dsimp [u_back, arrUV]
    have hs_n : ‖(sgn_i : ℂ)‖ = 1 := by rcases hsgn_i with h1 | h1 <;> rw [h1] <;> simp
    rw [norm_mul, norm_mul, hs_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos loc.hd_pos,
      Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hexp_gt : 1 / 3 < Real.exp (-((T_r - (s : ℝ) * (h / 3)) * (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).re)) := by
      have harg : -1 < -((T_r - (s : ℝ) * (h / 3)) * (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).re) := by
        have hnn : 0 ≤ (s : ℝ) * (h / 3) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hh0])
        have hT_hi : T_r - (s : ℝ) * (h / 3) < 3 / 4 := by linarith only [(abs_lt.mp hT_bd).2, hnn]
        nlinarith only [(abs_le.mp hA1_re).1, (abs_le.mp hA1_re).2, hT_hi]
      calc (1 / 3 : ℝ) < Real.exp (-1) := by
            rw [Real.exp_neg, ← one_div]
            exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
        _ < Real.exp _ := Real.exp_lt_exp.mpr harg
    nlinarith only [loc.hd_pos, hexp_gt]
  set t' : ℝ := symCrossingTime pack ρ₂_s loc K (sheetSign i') + h * (x' - 1 / 2)
  have hsmall : ‖(depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i') loc.d ((t' : ℂ), ((b_k * w'' : ℝ) : ℂ))).2‖ < loc.d / 25 := by
    dsimp [depUV]
    have hs_n : ‖(sheetSign i' : ℂ)‖ = 1 := by cases i' <;> simp [sheetSign]
    have hbw''_rE : |b_k * w''| < loc.r_E := hbw''.trans_le hr_rE
    have hI2 := pack.I_inv hK0 hKK₀ ((b_k * w'' : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw''_rE, loc.hrE_le, pack.hRA]))
    have hA2_re : |(pack.A_can K (pack.I_of_E K ((b_k * w'' : ℝ) : ℂ))).re - 1| ≤ 1 / 8 := by
      have := (Complex.abs_re_le_norm _).trans (pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hI2.1).trans_lt (by linarith [pack.hRA])))); simpa using this
    rw [norm_mul, norm_mul, hs_n, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos loc.hd_pos,
      Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have ht'_lt : |t'| < 1 / 2 := (abs_add_le _ _).trans_lt (by
      rw [abs_mul, abs_of_pos hh0]; have : |x' - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
      nlinarith only [ht₀ i', hh14, hh0, this])
    have hexp_le : Real.exp (-(t' * (pack.A_can K (pack.I_of_E K ((b_k * w'' : ℝ) : ℂ))).re)) ≤ 2 := by
      have harg : -(t' * (pack.A_can K (pack.I_of_E K ((b_k * w'' : ℝ) : ℂ))).re) ≤ 9 / 16 := by
        nlinarith only [(abs_lt.mp ht'_lt).1, (abs_lt.mp ht'_lt).2, (abs_le.mp hA2_re).1, (abs_le.mp hA2_re).2]
      calc Real.exp _ ≤ Real.exp (9 / 16) := Real.exp_le_exp.mpr harg
        _ ≤ 2 := by
          have hsq : Real.exp (9 / 16) ^ 2 = Real.exp (9 / 8) := by rw [sq, ← Real.exp_add]; ring_nf
          have h2 : Real.exp (9 / 8) ≤ 4 := by
            calc Real.exp (9 / 8) ≤ Real.exp (5 / 4) := Real.exp_le_exp.mpr (by norm_num)
              _ ≤ 4 := by
                have h4 : Real.exp (5 / 4) ^ 4 = Real.exp 1 ^ 5 := by
                  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
                have h5 : Real.exp 1 ^ 5 ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 5
                rw [← h4] at h5; norm_num at h5
                by_contra hgt; push Not at hgt
                have hgt4 := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : 4 ≠ 0)
                norm_num at hgt4; linarith only [h5, hgt4]
          nlinarith only [hsq, h2, Real.exp_pos (9 / 16)]
    have hI2n : ‖pack.I_of_E K ((b_k * w'' : ℝ) : ℂ)‖ < 2 * r_min := by
      have := hI2.2.1; rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith only [this, hbw'']
    have hr_nn : 0 ≤ r_min := le_of_lt ((abs_nonneg _).trans_lt hbw'')
    calc ‖pack.I_of_E K ((b_k * w'' : ℝ) : ℂ)‖ / loc.d * Real.exp _
        ≤ (2 * r_min / loc.d) * 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hI2n.le loc.hd_pos.le) hexp_le (Real.exp_pos _).le
            (div_nonneg (by linarith only [hr_nn]) loc.hd_pos.le)
      _ < loc.d / 25 := by rw [div_mul_eq_mul_div, div_lt_div_iff₀ loc.hd_pos (by norm_num)]; nlinarith only [hr_d2, loc.hd_pos]
  linarith only [h2_eq, hbig, hsmall, loc.hd_pos]

private lemma firstReturn_regime2c {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {k b_k r_min C_L η_sh ε_sh C_st : ℝ} (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀')
    (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4)
    (hK64 : SmallParameterStandardMap.K k ≤ 1 / 64) (hKinv1 : |SmallParameterStandardMap.K k| ≤ kMaxInv 1)
    (hCL : 0 < C_L) (hεsh : 0 < ε_sh) (hη_eq : η_sh = min (1 / 2) (loc.d / 8) / (2 * Real.exp (C_L * (2 * loc.H + 1))))
    (hε_eq : ε_sh = η_sh / (2 * loc.H + 1))
    (ha_small : 2 * aOfK (SmallParameterStandardMap.K k) * (loc.R_s + 2) < 1)
    (hstep_d : aOfK (SmallParameterStandardMap.K k) / 3 + C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k) ≤ loc.d / 16)
    (hstep_a : ∀ q Y : ℂ, |q.im| ≤ 0 → ‖Y‖ ≤ loc.R_s + 2 →
      ‖(slowStep (SmallParameterStandardMap.K k) (q, Y)).1 - (q + (ω : ℂ) + (aOfK (SmallParameterStandardMap.K k) : ℂ) * Y)‖ ≤
        C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k) ∧
      ‖(slowStep (SmallParameterStandardMap.K k) (q, Y)).2 - (Y + ((aOfK (SmallParameterStandardMap.K k) : ℂ) / 3) * Complex.sin (3 * q))‖ ≤
        C_st * SmallParameterStandardMap.K k * aOfK (SmallParameterStandardMap.K k))
    (hsh_ε : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ loc.H + 1 → |ξ.im| ≤ 0 →
      ∀ (z₀ : ℂ × ℂ) (n : ℕ), (n : ℝ) * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 2 * loc.H + 1 →
      Real.exp (C_L * (2 * loc.H + 1)) * (‖z₀ - connLim sgn ξ‖ + (2 * loc.H + 1) * ε_sh) ≤ 1 / 2 →
      ‖(slowStep3 (SmallParameterStandardMap.K k))^[n] z₀ - connLim sgn (ξ + ((n : ℝ) * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) : ℂ))‖ ≤
        Real.exp (C_L * ((n : ℝ) * Splitting.R01.hSaddle (SmallParameterStandardMap.K k))) *
          (‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) * ε_sh))
    (hax_η : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart (SmallParameterStandardMap.K k) (pack.Φ_sym (SmallParameterStandardMap.K k)) (pack.A_can (SmallParameterStandardMap.K k)) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ η_sh / 2)
    (hr_rE : r_min ≤ loc.r_E) (hr_η : r_min ≤ (η_sh / 2) / (pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1))
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    {i i' : Bool} {x w x' w'' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hbw : |b_k * w| < r_min)
    (hx' : x' ∈ Ico (0 : ℝ) 1) (hbw'' : |b_k * w''| < r_min)
    {m : ℕ} (hR2a : 3 * Nat.floor (2 / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) < m)
    (hR2b : m < 3 * (flightSteps loc.H (SmallParameterStandardMap.K k) - Nat.floor (2 / Splitting.R01.hSaddle (SmallParameterStandardMap.K k))))
    (hcol : (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w)) =
      sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i' (x', w'')) : False := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set N := flightSteps loc.H K
  set M_chart : ℕ := Nat.floor (2 / h)
  have hM_gt : 2 - h < (M_chart : ℝ) * h := by have := (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (2 / h)); linarith
  have hN_dist := flightSteps_dist (H := loc.H) (K := K) (by linarith [loc.hH_ge]) hh0
  set sgn_i := sheetSign i
  have hsgn_i : sgn_i = 1 ∨ sgn_i = -1 := by cases i <;> simp [sgn_i, sheetSign]
  set t_red : ℝ := symCrossingTime pack ρ₂_s loc K sgn_i + h * (x - 1 / 2)
  have ht_lt : |t_red| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith only [ht₀ i, hh14, hh0, this])
  have hbw_rE : |b_k * w| < loc.r_E := hbw.trans_le hr_rE
  have hloc_p := loc.hloc hK0 hKK' sgn_i hsgn_i ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
    (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw_rE)
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i) u_dep
  have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw_rE.le.trans loc.hrE_le)
  have hz₀_im : z₀.1.im = 0 ∧ z₀.2.im = 0 := by
    have hn : ‖u_dep‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [Prod.norm_def] at hn; dsimp [z₀]
    rw [show u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)]
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn_i) _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hstart : sectionEmb pack ρ₂_s loc K b_k i (x, w) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K z₀).1.re, (slowToRad K z₀).2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
    simp only [hbw_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    have hte : (symCrossingTime pack ρ₂_s loc K sgn_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2) = (t_red : ℂ) := by
      dsimp [t_red]; push_cast; ring
    have hwe : (b_k : ℂ) * (w : ℂ) = ((b_k * w : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((symCrossingTime pack ρ₂_s loc K sgn_i : ℂ) +
          (h : ℂ) * ((x : ℂ) - 1 / 2), (b_k : ℂ) * (w : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  set q : ℕ := m / 3
  set a : ℕ := m % 3
  have hma : m = 3 * q + a := by omega
  have ha_lt : a < 3 := Nat.mod_lt m (by norm_num)
  have hq_ge : M_chart ≤ q := by omega
  have hq_lt : q < N - M_chart := by omega
  have hq_leN : q ≤ N := by omega
  set z_q := (slowStep3 K)^[q] z₀
  have hzq_im : z_q.1.im = 0 ∧ z_q.2.im = 0 := slowStep3_iter_real hKinv5 q z₀ hz₀_im.1 hz₀_im.2
  have hzq_Y : ‖z_q.2‖ < loc.R_s := (hloc_p.2.1 q hq_leN).2
  have hdep_sh : ‖z₀ - connLim sgn_i ((t_red - loc.H : ℝ) : ℂ)‖ ≤ η_sh :=
    psiChart_depUV_close_connLim hρ_pos loc hK0 hKK' hsgn_i ht_lt hbw_rE (hbw.le.trans hr_η) (hax_η sgn_i hsgn_i)
  have hqh_le : (q : ℝ) * h ≤ 2 * loc.H + 1 := by
    have hqN : (q : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_leN) hh0.le
    linarith only [hqN, (abs_le.mp hN_dist).2, hh14]
  have h2η : (2 * loc.H + 1) * ε_sh = η_sh := by rw [hε_eq]; exact mul_div_cancel₀ _ (by linarith [loc.hH_ge])
  have h3η : Real.exp (C_L * (2 * loc.H + 1)) * (2 * η_sh) = min (1 / 2) (loc.d / 8) := by
    rw [hη_eq]; field_simp [(Real.exp_pos _).ne']
  have hξ0_re : |(((t_red - loc.H : ℝ) : ℂ)).re| ≤ loc.H + 1 := by
    rw [Complex.ofReal_re]
    have h1 : |t_red - loc.H| ≤ |t_red| + |loc.H| := abs_sub t_red loc.H
    have hH0 : 0 < loc.H := by linarith only [loc.hH_ge]
    rw [abs_of_pos hH0] at h1
    linarith only [h1, ht_lt]
  have hinit_le : Real.exp (C_L * (2 * loc.H + 1)) *
      (‖z₀ - connLim sgn_i ((t_red - loc.H : ℝ) : ℂ)‖ + (2 * loc.H + 1) * ε_sh) ≤ 1 / 2 := by
    have hsum : ‖z₀ - connLim sgn_i ((t_red - loc.H : ℝ) : ℂ)‖ + (2 * loc.H + 1) * ε_sh ≤ 2 * η_sh := by
      linarith only [hdep_sh, h2η]
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (C_L * (2 * loc.H + 1))).le
    rw [h3η] at hmul; exact hmul.trans (min_le_left _ _)
  have hsh_q := hsh_ε sgn_i hsgn_i ((t_red - loc.H : ℝ) : ℂ) hξ0_re (by simp) z₀ q hqh_le hinit_le
  have hzq_dist : ‖z_q - connLim sgn_i (((t_red - loc.H + (q : ℝ) * h : ℝ) : ℂ))‖ ≤ loc.d / 8 := by
    have h1 : Real.exp (C_L * ((q : ℝ) * h)) ≤ Real.exp (C_L * (2 * loc.H + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqh_le hCL.le)
    have hqε : ((q : ℝ) * h) * ε_sh ≤ (2 * loc.H + 1) * ε_sh := mul_le_mul_of_nonneg_right hqh_le hεsh.le
    have h4 : ‖z₀ - connLim sgn_i ((t_red - loc.H : ℝ) : ℂ)‖ + ((q : ℝ) * h) * ε_sh ≤ 2 * η_sh := by
      linarith only [hdep_sh, hqε, h2η]
    have hcast : ((t_red - loc.H : ℝ) : ℂ) + ((q : ℝ) * h : ℂ) = ((t_red - loc.H + (q : ℝ) * h : ℝ) : ℂ) := by push_cast; ring
    rw [hcast] at hsh_q
    exact hsh_q.trans ((mul_le_mul h1 h4 (by positivity) (Real.exp_pos _).le).trans (by rw [h3η]; exact min_le_right _ _))
  have hξq_bd : |t_red - loc.H + (q : ℝ) * h| ≤ loc.H - 5 / 4 := by
    have hq1 : (M_chart : ℝ) * h ≤ (q : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_ge) hh0.le
    have hq2 : (q : ℝ) * h ≤ (N : ℝ) * h - (M_chart : ℝ) * h - h := by
      have hcast : (q : ℝ) + (M_chart : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show q + M_chart + 1 ≤ N by omega)
      nlinarith only [hcast, hh0]
    rw [abs_le]; constructor <;> linarith only [(abs_lt.mp ht_lt).1, (abs_lt.mp ht_lt).2, hq1, hq2, hM_gt, (abs_le.mp hN_dist).2, hh14]
  have hYq_lb : (15 / 8) * loc.d ≤ |z_q.2.re| := by
    have hY_conn := (abs_Y_conn_bounds loc.hd_pos loc.hH_eq loc.hH_ge hsgn_i).2 _ hξq_bd
    have hsub : |z_q.2.re - (Y_conn_C sgn_i ((t_red - loc.H + (q : ℝ) * h : ℝ) : ℂ)).re| ≤ loc.d / 8 :=
      (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hzq_dist)
    have htri := abs_sub_abs_le_abs_sub (Y_conn_C sgn_i ((t_red - loc.H + (q : ℝ) * h : ℝ) : ℂ)).re z_q.2.re
    rw [abs_sub_comm] at htri; linarith only [hY_conn, hsub, htri]
  have hstep_one_Y : ∀ z : ℂ × ℂ, z.1.im = 0 → z.2.im = 0 → ‖z.2‖ ≤ loc.R_s + 1 →
      (slowStep K z).1.im = 0 ∧ (slowStep K z).2.im = 0 ∧
      |(slowStep K z).2.re - z.2.re| ≤ loc.d / 16 ∧ ‖(slowStep K z).2‖ ≤ ‖z.2‖ + loc.d / 16 := by
    intro z hz1 hz2 hY
    have him := slowStep_real_im hKinv5 z.1.re z.2.re
    rw [show ((z.1.re : ℂ), (z.2.re : ℂ)) = z from Prod.ext (Complex.ext rfl hz1.symm) (Complex.ext rfl hz2.symm)] at him
    have hs := (hstep_a z.1 z.2 (by rw [hz1, abs_zero]) (hY.trans (by linarith))).2
    have hsin : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)‖ ≤ aOfK K / 3 := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aOfK_pos hK0), Complex.norm_ofNat]
      have h1 : ‖Complex.sin (3 * z.1)‖ ≤ 1 := by
        rw [show 3 * z.1 = ((3 * z.1.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hz1],
          ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      nlinarith only [aOfK_pos hK0, h1]
    have hdiff : ‖(slowStep K z).2 - z.2‖ ≤ loc.d / 16 := by
      have ht := norm_add_le ((slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)))
        (((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1))
      rw [show (slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)) +
        ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1) = (slowStep K z).2 - z.2 by ring] at ht
      linarith only [ht, hs, hsin, hstep_d]
    refine ⟨him.1, him.2, (Complex.abs_re_le_norm _).trans hdiff, ?_⟩
    have ht := norm_add_le ((slowStep K z).2 - z.2) z.2; rw [sub_add_cancel] at ht; linarith only [ht, hdiff]
  have hqa_props : ((slowStep K)^[a] z_q).1.im = 0 ∧ ((slowStep K)^[a] z_q).2.im = 0 ∧
      |((slowStep K)^[a] z_q).2.re - z_q.2.re| ≤ loc.d / 8 ∧ ‖((slowStep K)^[a] z_q).2‖ ≤ loc.R_s + 2 ∧
      (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc K b_k i (x, w)) =
        SmallParameterStandardMap.radianToTorus ((slowToRad K ((slowStep K)^[a] z_q)).1.re, (slowToRad K ((slowStep K)^[a] z_q)).2.re) := by
    have hm_q : (SmallParameterStandardMap.standardMap k)^[3 * q] (sectionEmb pack ρ₂_s loc K b_k i (x, w)) =
        SmallParameterStandardMap.radianToTorus ((slowToRad K z_q).1.re, (slowToRad K z_q).2.re) := by
      rw [hstart]; exact (standardMap_iter3_slowToRad hk0 hKinv1 hz₀_im.1 hz₀_im.2 q).2.2
    have hhd : loc.d / 16 ≤ 1 / 2 := by linarith only [loc.hd_le]
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha_cases with ha0 | ha1 | ha2
    · rw [ha0, Function.iterate_zero_apply]
      exact ⟨hzq_im.1, hzq_im.2, by rw [sub_self, abs_zero]; linarith only [loc.hd_pos], by linarith only [hzq_Y],
        by rw [hma, ha0, add_zero]; exact hm_q⟩
    · rw [ha1, Function.iterate_one]
      obtain ⟨i1, i2, d1, n1⟩ := hstep_one_Y z_q hzq_im.1 hzq_im.2 (by linarith only [hzq_Y])
      refine ⟨i1, i2, by linarith only [d1, loc.hd_pos], by linarith only [n1, hzq_Y, hhd], ?_⟩
      rw [hma, ha1, add_comm, Function.iterate_add_apply, hm_q, Function.iterate_one]
      exact (standardMap_radianToTorus_slowToRad hk0 hKinv1 hzq_im.1 hzq_im.2).2.2
    · rw [ha2, Function.iterate_succ_apply', Function.iterate_one]
      obtain ⟨i1, i2, d1, n1⟩ := hstep_one_Y z_q hzq_im.1 hzq_im.2 (by linarith only [hzq_Y])
      obtain ⟨i3, i4, d2, n2⟩ := hstep_one_Y (slowStep K z_q) i1 i2 (by linarith only [n1, hzq_Y, hhd])
      refine ⟨i3, i4, ?_, by linarith only [n2, n1, hzq_Y, hhd], ?_⟩
      · have ht := abs_add_le ((slowStep K (slowStep K z_q)).2.re - (slowStep K z_q).2.re) ((slowStep K z_q).2.re - z_q.2.re)
        rw [sub_add_sub_cancel] at ht; linarith only [ht, d1, d2]
      · rw [hma, ha2, add_comm, Function.iterate_add_apply, hm_q]
        change SmallParameterStandardMap.standardMap k (SmallParameterStandardMap.standardMap k _) = _
        rw [(standardMap_radianToTorus_slowToRad hk0 hKinv1 hzq_im.1 hzq_im.2).2.2,
          (standardMap_radianToTorus_slowToRad hk0 hKinv1 i1 i2).2.2]
  set z_qa := (slowStep K)^[a] z_q
  set sgn' := sheetSign i'
  have hsgn' : sgn' = 1 ∨ sgn' = -1 := by cases i' <;> simp [sgn', sheetSign]
  set t' : ℝ := symCrossingTime pack ρ₂_s loc K sgn' + h * (x' - 1 / 2)
  have ht'_lt : |t'| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x' - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
    nlinarith only [ht₀ i', hh14, hh0, this])
  have hbw''_rE : |b_k * w''| < loc.r_E := hbw''.trans_le hr_rE
  have hloc' := loc.hloc hK0 hKK' sgn' hsgn' ((t' : ℂ), ((b_k * w'' : ℝ) : ℂ))
    (by simpa using ht'_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw''_rE)
  set u' := depUV (pack.A_can K) (pack.I_of_E K) sgn' loc.d ((t' : ℂ), ((b_k * w'' : ℝ) : ℂ))
  set z' := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn') u'
  have hu'_im : u'.1.im = 0 ∧ u'.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw''_rE.le.trans loc.hrE_le)
  have hz'_im : z'.1.im = 0 ∧ z'.2.im = 0 := by
    have hn : ‖u'‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hloc'.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [Prod.norm_def] at hn; dsimp [z']
    rw [show u' = ((u'.1.re : ℂ), (u'.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu'_im.1) (Complex.ext rfl hu'_im.2)]
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn') _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hsec'_eq : sectionEmb pack ρ₂_s loc K b_k i' (x', w'') =
      SmallParameterStandardMap.radianToTorus ((slowToRad K z').1.re, (slowToRad K z').2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    have hfl : ⌊x'⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx'.1, hx'.2⟩
    simp only [hbw''_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    have hte : (symCrossingTime pack ρ₂_s loc K sgn' : ℂ) + (h : ℂ) * ((x' : ℂ) - 1 / 2) = (t' : ℂ) := by
      dsimp [t']; push_cast; ring
    have hwe : (b_k : ℂ) * (w'' : ℂ) = ((b_k * w'' : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn')
        (depUV (pack.A_can K) (pack.I_of_E K) sgn' loc.d ((symCrossingTime pack ρ₂_s loc K sgn' : ℂ) +
          (h : ℂ) * ((x' : ℂ) - 1 / 2), (b_k : ℂ) * (w'' : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  have hz'_sh : ‖z' - connLim sgn' ((t' - loc.H : ℝ) : ℂ)‖ ≤ η_sh :=
    psiChart_depUV_close_connLim hρ_pos loc hK0 hKK' hsgn' ht'_lt hbw''_rE (hbw''.le.trans hr_η) (hax_η sgn' hsgn')
  have hη_le : η_sh ≤ loc.d / 8 := by
    rw [hη_eq]
    have he1 : 1 ≤ Real.exp (C_L * (2 * loc.H + 1)) := Real.one_le_exp (by have := loc.hH_ge; positivity)
    exact (div_le_self (by have := loc.hd_pos; positivity) (by linarith)).trans (min_le_right _ _)
  have hY'_ub : |z'.2.re| ≤ (6 / 5) * loc.d + loc.d / 8 := by
    have hYc := (abs_Y_conn_bounds loc.hd_pos loc.hH_eq loc.hH_ge hsgn').1 t' ht'_lt
    have hsub : |z'.2.re - (Y_conn_C sgn' ((t' - loc.H : ℝ) : ℂ)).re| ≤ loc.d / 8 :=
      ((Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hz'_sh)).trans hη_le
    have htri := abs_add_le (z'.2.re - (Y_conn_C sgn' ((t' - loc.H : ℝ) : ℂ)).re) (Y_conn_C sgn' ((t' - loc.H : ℝ) : ℂ)).re
    rw [sub_add_cancel] at htri; linarith only [hYc, hsub, htri]
  have hz'_Y : ‖z'.2‖ ≤ loc.R_s + 2 := by
    have hnorm : ‖z'.2‖ = |z'.2.re| := by
      conv_lhs => rw [show z'.2 = (z'.2.re : ℂ) from Complex.ext rfl hz'_im.2]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]; linarith only [hY'_ub, loc.hd_le, loc.hRs]
  rw [hqa_props.2.2.2.2, hsec'_eq] at hcol
  have hre_eq : z_qa.2.re = z'.2.re :=
    congrArg Complex.re (radianToTorus_slowToRad_eq_iff hK0 hK64 hKinv1 ha_small
      ⟨hqa_props.1, hqa_props.2.1⟩ hz'_im hqa_props.2.2.2.1 hz'_Y hcol).1
  have hqa_lb : (7 / 4) * loc.d ≤ |z_qa.2.re| := by
    have htri := abs_sub_abs_le_abs_sub z_q.2.re z_qa.2.re
    rw [abs_sub_comm] at htri; linarith only [htri, hYq_lb, hqa_props.2.2.1]
  rw [hre_eq] at hqa_lb; linarith only [hqa_lb, hY'_ub, loc.hd_pos]

/-! ## 2. Main theorem: `physOrbit_firstReturn_minimal` -/

/-- First-return minimality: for sufficiently small `K > 0` and `|b_k * w|, |b_k * w'| < r_min`,
the orbit `(standardMap k)^[m] (sectionEmb i (x, w))` avoids the entire two-sheet section
for every `1 ≤ m < physReturnTime`. -/
theorem physOrbit_firstReturn_minimal {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) :
    ∃ K_min r_min : ℝ, 0 < K_min ∧ 0 < r_min ∧ r_min ≤ loc.r_E ∧
      ∀ {k b_k : ℝ}, 0 < k → SmallParameterStandardMap.K k ≤ min loc.K₀' K_min →
        Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4 → 0 < b_k →
        (∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4) →
        ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 → |b_k * w| < r_min →
          let K := SmallParameterStandardMap.K k
          let w' := (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re
          w' ≠ 0 → |b_k * w'| < r_min →
          0 < physWaitSteps pack ρ₂_s loc K b_k i (x, w) →
          ∀ m : ℕ, 1 ≤ m → m < physReturnTime pack ρ₂_s loc K b_k i (x, w) →
          ∀ (i' : Bool) (x' w'' : ℝ), x' ∈ Ico (0 : ℝ) 1 → |b_k * w''| < r_min →
            (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc K b_k i (x, w)) ≠
              sectionEmb pack ρ₂_s loc K b_k i' (x', w'') := by
  obtain ⟨_, _, C_L, K_sh, _, _, hCL, hKsh, _, hsh⟩ :=
    slowStep3_shadow_connLim (H := loc.H) (ρ₂ := 0) (by positivity)
  set η_sh : ℝ := min (1 / 2) (loc.d / 8) / (2 * Real.exp (C_L * (2 * loc.H + 1)))
  have hηsh_pos : 0 < η_sh := by have := loc.hd_pos; dsimp [η_sh]; positivity
  set ε_sh : ℝ := η_sh / (2 * loc.H + 1)
  have hεsh_pos : 0 < ε_sh := by have := loc.hH_ge; dsimp [ε_sh]; positivity
  obtain ⟨K_ε, hKε, hsh_ε⟩ := hsh ε_sh hεsh_pos
  obtain ⟨K_st, C_st, hKst, hCst, hstep_a⟩ := slowStep_asymp 0 (loc.R_s + 2) le_rfl (by linarith [loc.hRs])
  obtain ⟨K_ax, hKax, hax⟩ := pack.axis_limit (min (1 / 64) (η_sh / 2)) (by positivity)
  obtain ⟨K_lim, hKlim, hlim⟩ := loc.hlim0 (1 / 8) (by norm_num)
  set r_min : ℝ := min (min loc.r_E (loc.d ^ 2 / 200))
    (min (min (1 / (32 * 32 * 8 * (pack.L_fwd + 1) ^ 2)) (loc.r_E / (32 * loc.M_S + 2)))
      ((η_sh / 2) / (pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1)))
  have hr_pos : 0 < r_min := by
    have := loc.hrE_pos; have := loc.hd_pos; have := pack.hLfwd_pos; have := loc.hMS_pos; have := pack.hRA
    dsimp [r_min]; positivity
  have hr_rE : r_min ≤ loc.r_E := (min_le_left _ _).trans (min_le_left _ _)
  have hr_d2 : r_min ≤ loc.d ^ 2 / 200 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_M : r_min ≤ loc.r_E / (32 * loc.M_S + 2) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_η : r_min ≤ (η_sh / 2) / (pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32 := by
    have h1 : r_min ≤ 1 / (32 * 32 * 8 * (pack.L_fwd + 1) ^ 2) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hsq : (pack.L_fwd * (2 * Real.sqrt (2 * r_min))) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hm := (le_div_iff₀ (by have := pack.hLfwd_pos; positivity : (0 : ℝ) < 32 * 32 * 8 * (pack.L_fwd + 1) ^ 2)).mp h1
      nlinarith only [pack.hLfwd_pos, sq_nonneg pack.L_fwd, hr_pos, hm]
    nlinarith only [pack.hLfwd_pos, Real.sqrt_nonneg (2 * r_min), hsq]
  set K_a : ℝ := min (min (1 / 64) (kMaxInv 1))
    (min (1 / (4 * (loc.R_s + 2) + 1)) (min (1 / (16 * (1 + C_st) + 1)) (loc.d / (16 * (1 + C_st) + 1))))
  set K_min : ℝ := min (min K_sh K_ε) (min (min K_st K_ax) (min K_lim K_a))
  have hKmin_pos : 0 < K_min := by
    have := kMaxInv_pos 1; have := loc.hRs; have := loc.hd_pos; dsimp [K_min, K_a]; positivity
  refine ⟨K_min, r_min, hKmin_pos, hr_pos, hr_rE, ?_⟩
  intro k b_k hk0 hK_le hh14 hb0 ht₀ i x w hx hbw
  dsimp only
  intro hw'_ne hbw' hr_pos m hm1 hm_lt i' x' w'' hx' hbw'' hcol
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK' : K ≤ loc.K₀' := hK_le.trans (min_le_left _ _)
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKKmin : K ≤ K_min := hK_le.trans (min_le_right _ _)
  have hKKsh : K ≤ min K_sh K_ε := hKKmin.trans (min_le_left _ _)
  have hKKst : K ≤ K_st := ((hKKmin.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hKKax : K ≤ K_ax := ((hKKmin.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hKKlim : K ≤ K_lim := ((hKKmin.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hKKa : K ≤ K_a := ((hKKmin.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hK64 : K ≤ 1 / 64 := (hKKa.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hKinv1 : |K| ≤ kMaxInv 1 := by rw [abs_of_pos hK0]; exact (hKKa.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ha_le_K : aOfK K ≤ K := by
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith only [sq_nonneg K, hK64, hK0]
    nlinarith only [hsq, aOfK_pos hK0, hK0]
  have ha_small : 2 * aOfK K * (loc.R_s + 2) < 1 := by
    have h2 : K * (4 * (loc.R_s + 2) + 1) ≤ 1 :=
      (le_div_iff₀ (by linarith [loc.hRs])).mp ((hKKa.trans (min_le_right _ _)).trans (min_le_left _ _))
    nlinarith only [ha_le_K, loc.hRs, hK0, h2]
  have hstep_sm : aOfK K * (3 / 8) + C_st * K * aOfK K ≤ 1 / 16 ∧ aOfK K / 3 + C_st * K * aOfK K ≤ 1 / 16 := by
    have h2 : K * (16 * (1 + C_st) + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (((hKKa.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    constructor <;> nlinarith only [ha_le_K, hK64, hCst, aOfK_pos hK0, h2]
  have hstep_d : aOfK K / 3 + C_st * K * aOfK K ≤ loc.d / 16 := by
    have h2 : K * (16 * (1 + C_st) + 1) ≤ loc.d :=
      (le_div_iff₀ (by positivity)).mp (((hKKa.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hKa : C_st * K * aOfK K ≤ C_st * K := by
      have h1 : K * aOfK K ≤ K := by nlinarith only [ha_le_K, hK64, hK0, aOfK_pos hK0]
      nlinarith only [hCst, h1]
    linarith only [ha_le_K, hKa, h2, hK0]
  have hax64 : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64 ∧
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 64 := fun sgn hsgn u hu =>
    let ha := hax hK0 (le_min hKK₀ hKKax) sgn hsgn u hu
    ⟨ha.1.trans (min_le_left _ _), ha.2.trans (min_le_left _ _)⟩
  have hstep1 : ∀ q Y : ℂ, |q.im| ≤ 0 → ‖Y‖ ≤ 1 →
      ‖(slowStep K (q, Y)).1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y)‖ ≤ C_st * K * aOfK K ∧
      ‖(slowStep K (q, Y)).2 - (Y + ((aOfK K : ℂ) / 3) * Complex.sin (3 * q))‖ ≤ C_st * K * aOfK K :=
    fun q Y hq hY => hstep_a hK0 hKKst hq (hY.trans (by linarith [loc.hRs]))
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set N := flightSteps loc.H K
  set M_chart : ℕ := Nat.floor (2 / h)
  have hM_le : (M_chart : ℝ) * h ≤ 2 := (le_div_iff₀ hh0).mp (Nat.floor_le (by positivity))
  by_cases hR1 : 3 * N ≤ m
  · exact firstReturn_regime1 hρ_pos loc hk0 hKK' hh14 hK64 hKinv1 hb0 ha_small hstep_sm hstep1 hax64 hr_rE hr_ax ht₀
      hx hbw hw'_ne hbw' hr_pos hx' hbw'' hR1 hm_lt hcol
  · push Not at hR1
    by_cases hR2a : m ≤ 3 * M_chart
    · have hm_h : (m : ℝ) * (h / 3) ≤ 2 := by
        have h1 : (m : ℝ) ≤ 3 * (M_chart : ℝ) := by exact_mod_cast hR2a
        nlinarith only [h1, hM_le, hh0]
      exact firstReturn_regime2a hρ_pos loc hk0 hKK' hh14 hK64 hKinv1 ha_small hstep_sm hstep1 hax64 hr_rE hr_ax ht₀
        hx hbw hx' hbw'' hm1 hm_h hcol
    · push Not at hR2a
      by_cases hR2b : 3 * (N - M_chart) ≤ m
      · have hsgn_i : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
        have ht_lt : |symCrossingTime pack ρ₂_s loc K (sheetSign i) + h * (x - 1 / 2)| < 1 / 2 := (abs_add_le _ _).trans_lt (by
          rw [abs_mul, abs_of_pos hh0]; have : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          nlinarith only [ht₀ i, hh14, hh0, this])
        have hT_bd := flight_time_close hρ_pos loc hK0 hKK' hsgn_i ht_lt (hbw.le.trans hr_M)
          (hlim hK0 (le_min hKK' hKKlim) (sheetSign i) hsgn_i _ (by simpa using ht_lt.le.trans (by norm_num)) (by simp [hρ_pos.le])).1
        have hs_h : ((3 * N - m : ℕ) : ℝ) * (h / 3) ≤ 2 := by
          have h1 : ((3 * N - m : ℕ) : ℝ) ≤ 3 * (M_chart : ℝ) := by exact_mod_cast (show 3 * N - m ≤ 3 * M_chart by omega)
          nlinarith only [h1, hM_le, hh0]
        exact firstReturn_regime2b hρ_pos loc hk0 hKK' hh14 hK64 hKinv1 hb0 ha_small hstep_sm hstep1 hax64 hr_rE hr_d2 hr_ax ht₀
          hx hbw hbw' hT_bd hx' hbw'' hR1 hs_h hcol
      · push Not at hR2b
        exact firstReturn_regime2c hρ_pos loc hk0 hKK' hh14 hK64 hKinv1 hCL hεsh_pos rfl rfl ha_small hstep_d
          (fun q Y hq hY => hstep_a hK0 hKKst hq hY)
          (fun sgn hsgn ξ hre him z₀ n hn hinit => hsh_ε hK0 hKKsh sgn hsgn ξ hre him z₀ n hn hinit)
          (fun sgn hsgn u hu => (hax hK0 (le_min hKK₀ hKKax) sgn hsgn u hu).1.trans (min_le_right _ _))
          hr_rE hr_η ht₀ hx hbw hx' hbw'' hR2a hR2b hcol

end SmallParameterStandardMap.ReturnGeom.R02
