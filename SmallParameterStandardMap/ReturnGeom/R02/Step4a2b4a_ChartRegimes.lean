module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2b3_SectionFrameAndLift

@[expose] public section

/-!
# `R02` Stage 4a2b4a: Flight Helpers and First-Return Regimes 1 & 2a

Builds on `Step4a2b3_SectionFrameAndLift` to prove:
1. `flight_time_close`: uniform flight-time bound `|T_r| < 3/4` for small `K` and `|e|`.
2. `psiChart_depUV_close_connLim`: departure-chart shadowing of `connLim sgn (t_r - H)`.
3. `firstReturn_regime1` (`3 N ≤ m < 3 N + r`) and `firstReturn_regime2a` (`1 ≤ m ≤ 3 M_chart`).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Shared helpers: flight-time closeness and departure-to-`connLim` shadowing -/

lemma flight_time_close {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K t_r e_r sgn : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hs : sgn = 1 ∨ sgn = -1) (ht_lt : |t_r| < 1 / 2)
    (he_le : |e_r| ≤ loc.r_E / (32 * loc.M_S + 2))
    (hlim : ‖(flightMapRaw pack K sgn loc.d (flightSteps loc.H K) ((t_r : ℂ), 0)).1 - (t_r : ℂ)‖ ≤ 1 / 8) :
    |(flightMapRaw pack K sgn loc.d (flightSteps loc.H K) ((t_r : ℂ), (e_r : ℂ))).1.re| < 3 / 4 := by
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  have he_half : |e_r| ≤ loc.r_E / 2 :=
    he_le.trans (div_le_div_of_nonneg_left loc.hrE_pos.le (by norm_num) (by linarith [loc.hMS_pos]))
  let g : ℂ → ℂ := fun e => (S ((t_r : ℂ), e)).1 - (t_r : ℂ)
  have hg_diff : ∀ e ∈ closedBall (0 : ℂ) (loc.r_E / 2), ‖deriv g e‖ ≤ loc.M_S / (loc.r_E / 4) := fun e he => by
    have hsub : closedBall e (loc.r_E / 4) ⊆ ball (0 : ℂ) loc.r_E := fun z hz => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_closedBall, dist_eq_norm, sub_zero] at he
      have := norm_add_le (z - e) e; rw [sub_add_cancel] at this; linarith [loc.hrE_pos]
    refine norm_deriv_le_of_closedBall (fun z hz => ?_) (by linarith [loc.hrE_pos]) Subset.rfl (fun z hz => ?_)
    · have hzE : ‖z‖ < loc.r_E := mem_ball_zero_iff.mp (hsub hz)
      have hd := (loc.hloc hK0 hKK' sgn hs ((t_r : ℂ), z)
        (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos) hzE).2.2.2.2.2.2.2.1
      exact ((differentiableAt_fst.comp _ (hd.comp z ((differentiableAt_const _).prodMk (differentiableAt_id (𝕜 := ℂ))))).sub
        (differentiableAt_const _)).differentiableWithinAt
    · exact (loc.hloc hK0 hKK' sgn hs ((t_r : ℂ), z)
        (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos) (mem_ball_zero_iff.mp (hsub hz))).2.2.2.2.2.2.2.2.2.1
  have hmv := (convex_closedBall (0 : ℂ) (loc.r_E / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun e he => by
      have hzE : ‖e‖ < loc.r_E := (mem_closedBall_zero_iff.mp he).trans_lt (by linarith [loc.hrE_pos])
      have hd := (loc.hloc hK0 hKK' sgn hs ((t_r : ℂ), e)
        (by simpa using ht_lt.trans (by norm_num)) (by simpa using hρ_pos) hzE).2.2.2.2.2.2.2.1
      exact (differentiableAt_fst.comp _ (hd.comp e ((differentiableAt_const _).prodMk (differentiableAt_id (𝕜 := ℂ))))).sub
        (differentiableAt_const _))
    hg_diff (mem_closedBall_self (by linarith [loc.hrE_pos]))
    (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact he_half))
  have hrew : g (e_r : ℂ) - g 0 = (S ((t_r : ℂ), (e_r : ℂ))).1 - (S ((t_r : ℂ), 0)).1 := by dsimp [g]; ring
  rw [hrew, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hmv
  have hlip_e : ‖(S ((t_r : ℂ), (e_r : ℂ))).1 - (S ((t_r : ℂ), 0)).1‖ ≤ 1 / 8 := by
    have h1 : |e_r| * (32 * loc.M_S + 2) ≤ loc.r_E := (le_div_iff₀ (by linarith [loc.hMS_pos])).mp he_le
    refine hmv.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [loc.hrE_pos])]; linarith [abs_nonneg e_r]
  have htri := norm_add_le ((S ((t_r : ℂ), (e_r : ℂ))).1 - (S ((t_r : ℂ), 0)).1) ((S ((t_r : ℂ), 0)).1 - (t_r : ℂ))
  rw [sub_add_sub_cancel] at htri
  have hre := (Complex.abs_re_le_norm _).trans htri
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have := abs_add_le ((S ((t_r : ℂ), (e_r : ℂ))).1.re - t_r) t_r; rw [sub_add_cancel] at this; linarith

lemma psiChart_depUV_close_connLim {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {K sgn t_r e_r η : ℝ} (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (ht_lt : |t_r| < 1 / 2) (he_rE : |e_r| < loc.r_E)
    (he_η : |e_r| ≤ (η / 2) / (pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1))
    (hax : ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ η / 2) :
    ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), (e_r : ℂ))) -
      connLim sgn ((t_r - loc.H : ℝ) : ℂ)‖ ≤ η := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-loc.H) = loc.d := by
    rw [loc.hH_eq, Real.exp_neg, Real.exp_log (by have := loc.hd_pos; positivity)]
    field_simp [loc.hd_pos.ne']
  set u_lim : ℂ := (sgn : ℂ) * (loc.d : ℂ) * Complex.exp (t_r : ℂ)
  have hu_eq : u_lim = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp ((t_r - loc.H : ℝ) : ℂ) := by
    have hnegH : Complex.exp (-(loc.H : ℂ)) = ((Real.exp (-loc.H) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have h1 : ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-loc.H) : ℝ) : ℂ) = (loc.d : ℂ) := by
      rw [← Complex.ofReal_mul, hexp_negH]
    dsimp only [u_lim]
    rw [show ((t_r - loc.H : ℝ) : ℂ) = (t_r : ℂ) + (-(loc.H : ℂ)) by push_cast; ring, Complex.exp_add, hnegH]
    calc (sgn : ℂ) * (loc.d : ℂ) * Complex.exp (t_r : ℂ)
        = (sgn : ℂ) * (((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-loc.H) : ℝ) : ℂ)) * Complex.exp (t_r : ℂ) := by rw [h1]
      _ = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * (Complex.exp (t_r : ℂ) * ((Real.exp (-loc.H) : ℝ) : ℂ)) := by ring
  have hconn : connLim sgn ((t_r - loc.H : ℝ) : ℂ) =
      (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u_lim).1), (sepLim u_lim).2) := by
    rw [hu_eq]
    exact connLim_matches_sepLim_neg hsgn (by simp; linarith [(abs_lt.mp ht_lt).2, loc.hH_ge]) (by simp [Real.pi_pos])
  have hul_in : (u_lim, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 2) := by
    have h0 := (loc.hloc hK0 hKK' sgn hsgn ((t_r : ℂ), 0) (by simpa using ht_lt.trans (by norm_num))
      (by simpa using hρ_pos) (by simp [loc.hrE_pos])).1
    have hd0 : depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), 0) = (u_lim, 0) := by
      unfold depUV; simp [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, u_lim]
    rw [hd0] at h0; exact ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) h0
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), (e_r : ℂ))
  have hu_in : u_dep ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 2) :=
    ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
      (loc.hloc hK0 hKK' sgn hsgn ((t_r : ℂ), (e_r : ℂ)) (by simpa using ht_lt.trans (by norm_num))
        (by simpa using hρ_pos) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact he_rE)).1
  have hlip := pack.Ψ_lip hK0 hKK₀ (depIdx sgn) u_dep hu_in (u_lim, 0) hul_in
  have hdep_cl := depUV_close_zero pack.hRA hsgn loc.hd_pos (by linarith [loc.hd_le])
    (pack.A_diff hK0 hKK₀) (pack.A_zero hK0 hKK₀) (pack.A_bd hK0 hKK₀)
    (fun e he => ⟨(pack.I_inv hK0 hKK₀ e he).1, (pack.I_inv hK0 hKK₀ e he).2.1⟩)
    (t := (t_r : ℂ)) (e := (e_r : ℂ)) (by simpa using ht_lt.le.trans (by norm_num)) (by simp)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (he_rE.le.trans loc.hrE_le).trans (by linarith [pack.hRA]))
  rw [Complex.norm_real, Real.norm_eq_abs] at hdep_cl
  have h1 : pack.L_fwd * ‖u_dep - (u_lim, 0)‖ ≤ η / 2 := by
    have hden : 0 < pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1 := by
      have := pack.hLfwd_pos; have := loc.hd_pos; have := pack.hRA; positivity
    have hm := (le_div_iff₀ hden).mp he_η
    have hmul := mul_le_mul_of_nonneg_left hdep_cl pack.hLfwd_pos.le
    nlinarith only [pack.hLfwd_pos, loc.hd_pos, pack.hRA, abs_nonneg e_r, hm, hmul]
  have h2 : ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) - connLim sgn ((t_r - loc.H : ℝ) : ℂ)‖ ≤ η / 2 := by
    rw [hconn]
    exact hax u_lim (by rw [mem_ball_zero_iff]; simpa [mem_ball_zero_iff, Prod.norm_def] using hul_in)
  have ht := norm_add_le
    (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep - psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0))
    (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) - connLim sgn ((t_r - loc.H : ℝ) : ℂ))
  rw [sub_add_sub_cancel] at ht; linarith only [ht, hlip, h1, h2]

/-! ## 3. First-return exclusions for Regime 1 (`3 N ≤ m < 3 N + r`) and Regime 2a (`1 ≤ m ≤ 3 M_chart`) -/

lemma firstReturn_regime1 {pack : SaddleChartsPack} {ρ₂_s : ℝ}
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
    (hr_rE : r_min ≤ loc.r_E) (hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    {i i' : Bool} {x w x' w'' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hbw : |b_k * w| < r_min)
    (hw'_ne : (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re ≠ 0)
    (hbw' : |b_k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re| < r_min)
    (hr_pos : 0 < physWaitSteps pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w))
    (hx' : x' ∈ Ico (0 : ℝ) 1) (hbw'' : |b_k * w''| < r_min)
    {m : ℕ} (hR1 : 3 * flightSteps loc.H (SmallParameterStandardMap.K k) ≤ m)
    (hm_lt : m < physReturnTime pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w))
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
  set s : ℕ := m - 3 * N
  set r : ℕ := (physWaitSteps pack ρ₂_s loc K b_k i (x, w)).toNat
  have hs_lt : s < r := by dsimp [s, r]; unfold physReturnTime at hm_lt; omega
  have hm_eq : m = 3 * N + s := by omega
  set w_out := kickMap pack ρ₂_s loc K sgn_i b_k ((x : ℂ), (w : ℂ))
  set w' : ℝ := w_out.2.re
  set T_r : ℝ := (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).1.re
  have hreal_S := loc.hreal hK0 hKK' sgn_i hsgn_i t_red (b_k * w) (ht_lt.trans (by norm_num)) hbw_rE
  have hS_eq : S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ)) = ((T_r : ℂ), ((b_k * w' : ℝ) : ℂ)) := by
    refine Prod.ext (Complex.ext rfl hreal_S.1) ?_
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
    have hw'_eq : w' = (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).2.re / b_k := by
      dsimp only [w', w_out, kickMap]; rw [Complex.ofReal_re, hfl]; push_cast
      have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 0 - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
      rw [hte, Complex.div_ofReal_re]
    exact Complex.ext (by simpa [hw'_eq] using (mul_div_cancel₀ _ hb0.ne').symm) hreal_S.2
  set j : Bool := if 0 < w' then i else !i
  set sgn_j := sheetSign j
  have hsgn_j : sgn_j = 1 ∨ sgn_j = -1 := by dsimp [sgn_j, sheetSign]; split_ifs <;> simp
  have hsgn_j2 : sgn_j ^ 2 = 1 := by rcases hsgn_j with h' | h' <;> rw [h'] <;> norm_num
  set X_out : ℝ := w_out.1.re + delayReal pack ρ₂_s loc K b_k i w'
  set x_next : ℝ := X_out - (⌊X_out⌋ : ℝ)
  set t_next : ℝ := symCrossingTime pack ρ₂_s loc K sgn_j + h * (x_next - 1 / 2)
  have ht_next_lt : |t_next| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]
    have : |x_next - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [Int.floor_le X_out, Int.lt_floor_add_one X_out]
    nlinarith only [ht₀ j, hh14, hh0, this])
  set w_arr := arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((T_r : ℂ), ((b_k * w' : ℝ) : ℂ))
  have hwa_eq : w_arr = psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn_i) ((slowStep3 K)^[N] z₀) := by
    have hwa : arrUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))) =
        psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn_i) ((slowStep3 K)^[N] z₀) := hloc_p.2.2.2.2.2.2.1
    rw [hS_eq] at hwa; exact hwa
  have hzN_eq : (slowStep3 K)^[N] z₀ = psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn_i) w_arr := by
    have hinv_z := hloc_p.2.2.1; rw [hwa_eq]; unfold arrIdx at hinv_z ⊢
    rcases hsgn_i with hs1 | hs1
    · rw [hs1] at hinv_z ⊢; simp only [↓reduceIte] at hinv_z ⊢
      have h1 : (slowStep3 K)^[N] z₀ ∈ ball (2 * (ω : ℂ), (0 : ℂ)) (pack.r_inv / 2) := by
        simpa [arrCenter, z₀, u_dep, hs1] using hinv_z
      exact (pack.Ψinv2_props hK0 hKK₀ _ (ball_subset_ball (by linarith [pack.hr_inv]) h1)).2.2.2.symm
    · rw [hs1] at hinv_z ⊢; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hinv_z ⊢
      have h1 : (slowStep3 K)^[N] z₀ ∈ ball ((ω : ℂ), (0 : ℂ)) (pack.r_inv / 2) := by
        simpa [arrCenter, z₀, u_dep, hs1, show (-1 : ℝ) ≠ 1 by norm_num] using hinv_z
      exact (pack.Ψinv1_props hK0 hKK₀ _ (ball_subset_ball (by linarith [pack.hr_inv]) h1)).2.2.2.symm
  have hwarr_im : w_arr.1.im = 0 ∧ w_arr.2.im = 0 := by
    have hsw : w_arr = Prod.swap (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (((-T_r : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ))) := by
      dsimp [w_arr]; rw [swap_depUV]; push_cast; rw [neg_neg]
    have hd := depUV_real_im pack hK0 hKK₀ (hbw'_rE.le.trans loc.hrE_le) (sgn := sgn_i) (d := loc.d) (t := -T_r)
    rw [hsw]; exact ⟨hd.2, hd.1⟩
  have hwait_eq : T_r + (r : ℝ) * (h / 3) - t_next = (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re := by
    have hr_cast : (r : ℝ) = (physWaitSteps pack ρ₂_s loc K b_k i (x, w) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_pos.le
    have hdel_re : delayReal pack ρ₂_s loc K b_k i w' =
        ((-t₀_i + -symCrossingTime pack ρ₂_s loc K sgn_j) - (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re) / h +
          (sgn_i + sgn_j) / 3 := by
      unfold delayReal delayHolo; dsimp only
      have hjc : (if (0 : ℝ) < (w' : ℂ).re then i else !i) = j := by simp [j]
      rw [hjc, Complex.add_re, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have hr_def : (physWaitSteps pack ρ₂_s loc K b_k i (x, w) : ℝ) = sgn_i + sgn_j - 3 * (⌊X_out⌋ : ℝ) := by
      unfold physWaitSteps; dsimp only [sgn_i, sgn_j, sheetSign]
      change (((if i then (1 : ℤ) else -1) + (if j then (1 : ℤ) else -1) - 3 * ⌊X_out⌋ : ℤ) : ℝ) = _
      cases i <;> by_cases hw : 0 < w' <;> simp [j, hw] <;> ring
    have hx'_eq : w_out.1.re = (T_r + t₀_i) / h + 1 / 2 := by
      have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
      have hw1 : w_out.1 = ((S ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))).1 + (t₀_i : ℂ)) / (h : ℂ) + 1 / 2 := by
        dsimp only [w_out, kickMap]; rw [Complex.ofReal_re, hfl]; push_cast
        have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 0 - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
        rw [hte, zero_add]
      rw [hw1, hS_eq, show (T_r : ℂ) + (t₀_i : ℂ) = ((T_r + t₀_i : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_div, Complex.add_re, Complex.ofReal_re]; norm_num
    have hX_val : X_out = (T_r + t₀_i) / h + 1 / 2 +
        ((-t₀_i + -symCrossingTime pack ρ₂_s loc K sgn_j) - (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re) / h +
        (sgn_i + sgn_j) / 3 := by dsimp only [X_out]; rw [hx'_eq, hdel_re]; ring
    dsimp only [t_next, x_next]; rw [hr_cast, hr_def]
    calc T_r + (sgn_i + sgn_j - 3 * (⌊X_out⌋ : ℝ)) * (h / 3) -
          (symCrossingTime pack ρ₂_s loc K sgn_j + h * (X_out - (⌊X_out⌋ : ℝ) - 1 / 2))
        = T_r + (sgn_i + sgn_j) * (h / 3) - symCrossingTime pack ρ₂_s loc K sgn_j - h * X_out + h / 2 := by ring
      _ = (delayWaitHolo pack loc.d K b_k (w' : ℂ)).re := by rw [hX_val]; field_simp [hh0.ne']; ring
  have hwait_end := arrUV_wait_eq_depUV loc hK0 hKK₀ hb0 hw'_ne (hbw'_rE.le.trans loc.hrE_le) i hwait_eq
  have hloc_next := loc.hloc hK0 hKK' sgn_j hsgn_j ((t_next : ℂ), ((b_k * w' : ℝ) : ℂ))
    (by simpa using ht_next_lt.trans (by norm_num)) (by simpa using hρ_pos)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw'_rE)
  have hI_in := (pack.I_inv hK0 hKK₀ ((b_k * w' : ℝ) : ℂ)
    (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw'_rE, loc.hrE_le, pack.hRA]))).1
  have hI_im := pack.I_real hK0 hKK₀ (b_k * w') (by linarith [hbw'_rE, loc.hrE_le, pack.hRA])
  have hA_im : (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).im = 0 := by
    rw [show pack.I_of_E K ((b_k * w' : ℝ) : ℂ) = ((pack.I_of_E K ((b_k * w' : ℝ) : ℂ)).re : ℂ) from Complex.ext rfl hI_im]
    exact pack.A_real hK0 hKK₀ _ ((Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.mp hI_in).trans (by linarith [pack.hRA])))
  set Ar : ℝ := (pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ))).re
  have hA_c : pack.A_can K (pack.I_of_E K ((b_k * w' : ℝ) : ℂ)) = (Ar : ℂ) := Complex.ext rfl hA_im
  have hA_pos : 0 < Ar := by
    have hbd := pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hI_in).trans_lt (by linarith [pack.hRA])))
    have hre := (Complex.abs_re_le_norm _).trans hbd; rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
  have hpr_wa : w_arr.1 * w_arr.2 = pack.I_of_E K ((b_k * w' : ℝ) : ℂ) :=
    arrUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn_i2 loc.hd_pos.ne' _
  have hball_s : ∀ l ≤ r, sigmaCan ((l : ℝ) * (h / 3)) (pack.A_can K) w_arr ∈
      ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := fun l hl => by
    have h0_in : ‖w_arr‖ < min (pack.ρ₂ / 4) (pack.r_inv / 64) := by
      have := mem_ball_zero_iff.mp hloc_p.2.2.2.1; rwa [← hwa_eq] at this
    have hr_in : ‖sigmaCan ((r : ℝ) * (h / 3)) (pack.A_can K) w_arr‖ < min (pack.ρ₂ / 4) (pack.r_inv / 64) := by
      rw [hwait_end]; exact mem_ball_zero_iff.mp hloc_next.1
    have hnorm_sc : ∀ τ : ℝ, ‖(sigmaCan τ (pack.A_can K) w_arr).1‖ = Real.exp (τ * Ar) * ‖w_arr.1‖ ∧
        ‖(sigmaCan τ (pack.A_can K) w_arr).2‖ = Real.exp (-(τ * Ar)) * ‖w_arr.2‖ := fun τ => by
      unfold sigmaCan; dsimp only; rw [hpr_wa, hA_c, norm_mul, norm_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.norm_exp, Complex.norm_exp,
        Complex.ofReal_re, Complex.ofReal_re]; exact ⟨rfl, rfl⟩
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ ?_
    · rw [(hnorm_sc _).1]
      have hle : Real.exp ((l : ℝ) * (h / 3) * Ar) ≤ Real.exp ((r : ℝ) * (h / 3) * Ar) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)) hA_pos.le)
      calc Real.exp ((l : ℝ) * (h / 3) * Ar) * ‖w_arr.1‖
          ≤ Real.exp ((r : ℝ) * (h / 3) * Ar) * ‖w_arr.1‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖(sigmaCan ((r : ℝ) * (h / 3)) (pack.A_can K) w_arr).1‖ := ((hnorm_sc _).1).symm
        _ < min (pack.ρ₂ / 4) (pack.r_inv / 64) := (le_max_left _ _).trans_lt hr_in
    · rw [(hnorm_sc _).2]
      have hle : Real.exp (-((l : ℝ) * (h / 3) * Ar)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-((l : ℝ) * (h / 3) * Ar)) * ‖w_arr.2‖ ≤ 1 * ‖w_arr.2‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < min (pack.ρ₂ / 4) (pack.r_inv / 64) := by rw [one_mul]; exact (le_max_right _ _).trans_lt h0_in
  rw [hm_eq, add_comm, Function.iterate_add_apply, hstart,
    (standardMap_iter3_slowToRad hk0 hKinv1 hz₀_im.1 hz₀_im.2 N).2.2, hzN_eq,
    psiChart_iter_one_step hk0 hKK₀ hKinv1 (arrIdx sgn_i) hwarr_im.1 hwarr_im.2 s
      (fun l hl => ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) (hball_s l (hl.trans hs_lt.le)))] at hcol
  set u_s := sigmaCan ((s : ℝ) * (h / 3)) (pack.A_can K) w_arr
  have hus_dep : u_s = depUV (pack.A_can K) (pack.I_of_E K) sgn_j loc.d
      (((t_next - ((r - s : ℕ) : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w' : ℝ) : ℂ)) := by
    have h1 : u_s = sigmaCan (-(((r - s : ℕ) : ℝ) * (h / 3))) (pack.A_can K)
        (sigmaCan ((r : ℝ) * (h / 3)) (pack.A_can K) w_arr) := by
      dsimp only [u_s]; rw [sigmaCan_add_local]
      have hsub : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hs_lt.le
      have heq : (s : ℝ) * (h / 3) = -(((r - s : ℕ) : ℝ) * (h / 3)) + (r : ℝ) * (h / 3) := by rw [hsub]; ring
      rw [heq]
    rw [h1, hwait_end, sigmaCan_depUV _ (pack.A_can K) (pack.I_of_E K) hsgn_j2 loc.hd_pos.ne']
    congr 2; push_cast; ring
  have hus_im : u_s.1.im = 0 ∧ u_s.2.im = 0 := by
    rw [hus_dep]; exact depUV_real_im pack hK0 hKK₀ (hbw'_rE.le.trans loc.hrE_le)
  have hus_prod : |u_s.1.re * u_s.2.re| ≤ 2 * r_min := by
    have hpr : u_s.1 * u_s.2 = pack.I_of_E K ((b_k * w' : ℝ) : ℂ) := by
      rw [hus_dep]; exact depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn_j2 loc.hd_pos.ne' _
    have hI := (pack.I_inv hK0 hKK₀ ((b_k * w' : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw'_rE, loc.hrE_le, pack.hRA]))).2.1
    rw [Complex.norm_real, Real.norm_eq_abs] at hI
    have hre : ‖u_s.1 * u_s.2‖ = |u_s.1.re * u_s.2.re| := by
      conv_lhs => rw [show u_s.1 = (u_s.1.re : ℂ) from Complex.ext rfl hus_im.1,
        show u_s.2 = (u_s.2.re : ℂ) from Complex.ext rfl hus_im.2]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hre, hpr]; linarith only [hI, hbw']
  have hus_in : u_s ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 32)) :=
    ball_subset_ball (min_le_min le_rfl (by linarith [pack.hr_inv])) (hball_s s hs_lt.le)
  obtain ⟨hj_eq, hu_eq⟩ := psiChart_loc_and_eq_sectionEmb hρ_pos loc hK0 hKK' hh14 hK64 hKinv1
    ha_small hstep_sm hstep1 hax64 hr_rE hr_ax ht₀ (fin3Shift (arrIdx sgn_i) s) hus_im hus_in hus_prod i' hx' hbw'' hcol
  rw [hus_dep] at hu_eq
  obtain ⟨hji', ht_eq⟩ := depUV_eq_imp_same_sheet_and_time hK0 hKK₀ loc.hd_pos (hbw'_rE.le.trans loc.hrE_le) j i' hu_eq
  subst hji'
  have hmod3 : fin3Shift (arrIdx sgn_i) s = fin3Shift (arrIdx sgn_i) r :=
    hj_eq.trans (arrIdx_fin3Shift_waitSteps i j hr_pos.le ⟨⌊X_out⌋, rfl⟩).symm
  have hrs3 : 3 ≤ r - s := by have hval := congrArg Fin.val hmod3; dsimp [fin3Shift] at hval; omega
  have hge1 : (1 : ℝ) ≤ x_next - x' := by
    have hsub : h * (x_next - x') = ((r - s : ℕ) : ℝ) * (h / 3) := by dsimp [t_next] at ht_eq; linarith only [ht_eq]
    have h3 : (3 : ℝ) ≤ ((r - s : ℕ) : ℝ) := by exact_mod_cast hrs3
    nlinarith only [hsub, h3, hh0]
  linarith only [hge1, Int.floor_le X_out, Int.lt_floor_add_one X_out, hx'.1, hx'.2]

lemma firstReturn_regime2a {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {k b_k r_min C_st : ℝ} (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀')
    (hh14 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 4)
    (hK64 : SmallParameterStandardMap.K k ≤ 1 / 64) (hKinv1 : |SmallParameterStandardMap.K k| ≤ kMaxInv 1)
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
    (hr_rE : r_min ≤ loc.r_E) (hr_ax : pack.L_fwd * (2 * Real.sqrt (2 * r_min)) ≤ 1 / 32)
    (ht₀ : ∀ s : Bool, |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign s)| < 1 / 4)
    {i i' : Bool} {x w x' w'' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hbw : |b_k * w| < r_min)
    (hx' : x' ∈ Ico (0 : ℝ) 1) (hbw'' : |b_k * w''| < r_min)
    {m : ℕ} (hm1 : 1 ≤ m) (hR2a : (m : ℝ) * (Splitting.R01.hSaddle (SmallParameterStandardMap.K k) / 3) ≤ 2)
    (hcol : (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i (x, w)) =
      sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) b_k i' (x', w'')) : False := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 hKK₀).1
  set sgn_i := sheetSign i
  have hsgn_i : sgn_i = 1 ∨ sgn_i = -1 := by cases i <;> simp [sgn_i, sheetSign]
  have hsgn_i2 : sgn_i ^ 2 = 1 := by rcases hsgn_i with h1 | h1 <;> rw [h1] <;> norm_num
  set t₀_i := symCrossingTime pack ρ₂_s loc K sgn_i
  set t_red : ℝ := t₀_i + h * (x - 1 / 2)
  have ht_lt : |t_red| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith only [ht₀ i, hh14, hh0, this])
  have hbw_rE : |b_k * w| < loc.r_E := hbw.trans_le hr_rE
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t_red : ℂ), ((b_k * w : ℝ) : ℂ))
  have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw_rE.le.trans loc.hrE_le)
  have hstart : sectionEmb pack ρ₂_s loc K b_k i (x, w) =
      SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i) u_dep)).1.re,
        (slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i) u_dep)).2.re) := by
    unfold sectionEmb sectionEmbRaw sectionEmbHoloUnshifted
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hx.2⟩
    simp only [hbw_rE, ↓reduceIte, hfl, Int.cast_zero, sub_zero]
    have hte : (t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2) = (t_red : ℂ) := by dsimp [t_red]; push_cast; ring
    have hwe : (b_k : ℂ) * (w : ℂ) = ((b_k * w : ℝ) : ℂ) := by push_cast; rfl
    change SmallParameterStandardMap.radianToTorus ((slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn_i)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d ((t₀_i : ℂ) + (h : ℂ) * ((x : ℂ) - 1 / 2), (b_k : ℂ) * (w : ℂ))))).1.re, _) = _
    rw [hte, hwe]
  have hdep_step : ∀ l : ℕ, sigmaCan ((l : ℝ) * (h / 3)) (pack.A_can K) u_dep =
      depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (((t_red + (l : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w : ℝ) : ℂ)) := fun l => by
    dsimp only [u_dep]; rw [sigmaCan_depUV _ (pack.A_can K) (pack.I_of_E K) hsgn_i2 loc.hd_pos.ne']; congr 2; push_cast; ring
  have hball_m : ∀ l ≤ m, sigmaCan ((l : ℝ) * (h / 3)) (pack.A_can K) u_dep ∈
      ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := fun l hl => by
    rw [hdep_step l]
    have hl_nn : 0 ≤ (l : ℝ) * (h / 3) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hh0])
    have hl_le : (l : ℝ) * (h / 3) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by linarith [hh0])).trans hR2a
    have htl : |t_red + (l : ℝ) * (h / 3)| < 3 :=
      (abs_add_le _ _).trans_lt (by rw [abs_of_nonneg hl_nn]; linarith only [ht_lt, hl_le])
    exact (loc.hloc hK0 hKK' sgn_i hsgn_i (((t_red + (l : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w : ℝ) : ℂ))
      (by simpa using htl) (by simpa using hρ_pos) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbw_rE)).1
  rw [hstart, psiChart_iter_one_step hk0 hKK₀ hKinv1 (depIdx sgn_i) hu_im.1 hu_im.2 m
    (fun l hl => ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) (hball_m l hl)),
    hdep_step m] at hcol
  set u_m := depUV (pack.A_can K) (pack.I_of_E K) sgn_i loc.d (((t_red + (m : ℝ) * (h / 3) : ℝ) : ℂ), ((b_k * w : ℝ) : ℂ))
  have hum_im : u_m.1.im = 0 ∧ u_m.2.im = 0 := depUV_real_im pack hK0 hKK₀ (hbw_rE.le.trans loc.hrE_le)
  have hum_in : u_m ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 32)) := by
    have hbm := hball_m m le_rfl; rw [hdep_step m] at hbm
    exact ball_subset_ball (min_le_min le_rfl (by linarith [pack.hr_inv])) hbm
  have hum_prod : |u_m.1.re * u_m.2.re| ≤ 2 * r_min := by
    have hpr : u_m.1 * u_m.2 = pack.I_of_E K ((b_k * w : ℝ) : ℂ) :=
      depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn_i2 loc.hd_pos.ne' _
    have hI := (pack.I_inv hK0 hKK₀ ((b_k * w : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hbw_rE, loc.hrE_le, pack.hRA]))).2.1
    rw [Complex.norm_real, Real.norm_eq_abs] at hI
    have hre : ‖u_m.1 * u_m.2‖ = |u_m.1.re * u_m.2.re| := by
      conv_lhs => rw [show u_m.1 = (u_m.1.re : ℂ) from Complex.ext rfl hum_im.1,
        show u_m.2 = (u_m.2.re : ℂ) from Complex.ext rfl hum_im.2]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hre, hpr]; linarith only [hI, hbw]
  obtain ⟨hj_eq, hu_eq⟩ := psiChart_loc_and_eq_sectionEmb hρ_pos loc hK0 hKK' hh14 hK64 hKinv1
    ha_small hstep_sm hstep1 hax64 hr_rE hr_ax ht₀ (fin3Shift (depIdx sgn_i) m) hum_im hum_in hum_prod i' hx' hbw'' hcol
  obtain ⟨hii', ht_eq⟩ := depUV_eq_imp_same_sheet_and_time hK0 hKK₀ loc.hd_pos (hbw_rE.le.trans loc.hrE_le) i i' hu_eq
  subst hii'
  have hm3 : 3 ≤ m := by
    have hval := congrArg Fin.val hj_eq; have hlt := (depIdx sgn_i).isLt
    change ((depIdx sgn_i).val + m) % 3 = (depIdx sgn_i).val at hval; omega
  have hge1 : (1 : ℝ) ≤ x' - x := by
    have hsub : h * (x' - x) = (m : ℝ) * (h / 3) := by dsimp [t_red] at ht_eq; linarith only [ht_eq]
    have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith only [hsub, h3, hh0]
  linarith only [hge1, hx.1, hx.2, hx'.1, hx'.2]

end SmallParameterStandardMap.ReturnGeom.R02
