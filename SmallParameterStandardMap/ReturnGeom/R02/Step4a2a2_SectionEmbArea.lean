module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a2a1_SectionEmbHolo
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

/-!
# `R02` Stage 4a2a2: Two-Sheet Localization, Injectivity, and Exact Physical Area Pullback

Builds on `Step4a2a1_SectionEmbHolo` to prove:
1. `sectionEmbTurn_localized_and_injOn`: for sufficiently small `K > 0` and `|b_k * w| < r_emb`,
   the two sheets land inside disjoint rectangles `(1/5, 9/20) × (1/4, 5/12)` and
   `(11/20, 4/5) × (1/4, 5/12)` of `[0, 1)²`, and `sectionEmb` is globally injective across both
   sheets on `Ico 0 1 × { |b_k * w| < r_emb }`.
2. `sectionEmb_area_pullback`: exact area law
   `SmallParameterStandardMap.area (sectionEmb i '' S) = ENNReal.ofReal (aOfK K * h * b_k / (4 π²)) * volume S`
   for every measurable `S ⊆ Ico 0 1 × { |b_k * w| < r_emb }`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Torus quotient injectivity and measure pullback on `[0, 1)²` -/

private lemma coe_circle_injOn_Ico : InjOn (fun t : ℝ => (t : SmallParameterStandardMap.Circle)) (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  have h1 : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (a : SmallParameterStandardMap.Circle)).val =
      (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (b : SmallParameterStandardMap.Circle)).val := congrArg Subtype.val (congrArg _ hab)
  have ha' : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (a : SmallParameterStandardMap.Circle)).val = a := by
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract_eq_self.mpr ha]
  have hb' : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (b : SmallParameterStandardMap.Circle)).val = b := by
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract_eq_self.mpr hb]
  linarith

private lemma area_qTorus_image_eq {T : Set (ℝ × ℝ)} (hT_meas : MeasurableSet T)
    (hT_sub : T ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    SmallParameterStandardMap.area ((fun z : ℝ × ℝ => ((z.1 : SmallParameterStandardMap.Circle), (z.2 : SmallParameterStandardMap.Circle))) '' T) =
      volume T := by
  let qTorus : ℝ × ℝ → Torus := fun z => ((z.1 : SmallParameterStandardMap.Circle), (z.2 : SmallParameterStandardMap.Circle))
  let torusRep : Torus → ℝ × ℝ := fun z =>
    ((AddCircle.equivIco (1 : ℝ) (0 : ℝ) z.1).val, (AddCircle.equivIco (1 : ℝ) (0 : ℝ) z.2).val)
  have hmp : MeasurePreserving qTorus (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) SmallParameterStandardMap.area := by
    have hp := (AddCircle.measurePreserving_mk (1 : ℝ) 0).prod (AddCircle.measurePreserving_mk (1 : ℝ) 0)
    simp only [zero_add] at hp
    rw [← restrict_Ico_eq_restrict_Ioc, Measure.prod_restrict] at hp
    exact hp
  have hq_inj : InjOn qTorus (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := fun a ha b hb hab =>
    Prod.ext (coe_circle_injOn_Ico ha.1 hb.1 (congrArg Prod.fst hab))
      (coe_circle_injOn_Ico ha.2 hb.2 (congrArg Prod.snd hab))
  have hrep_meas : Measurable torusRep :=
    (measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (1 : ℝ) (0 : ℝ)).measurable.comp measurable_fst)).prodMk
      (measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (1 : ℝ) (0 : ℝ)).measurable.comp measurable_snd))
  have hrep_mem : ∀ z : Torus, torusRep z ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := fun z => by
    have h1 := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) z.1).property
    have h2 := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) z.2).property
    simp only [zero_add] at h1 h2; exact ⟨h1, h2⟩
  have hq_rep : ∀ z : Torus, qTorus (torusRep z) = z := fun z =>
    Prod.ext (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)))
      (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)))
  have hrep_q : ∀ y ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, torusRep (qTorus y) = y := fun y hy =>
    hq_inj (hrep_mem (qTorus y)) hy (hq_rep (qTorus y))
  have himg_pre : qTorus '' T = torusRep ⁻¹' T := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rwa [mem_preimage, hrep_q y (hT_sub hy)]
    · intro hz; exact ⟨torusRep z, hz, hq_rep z⟩
  have himg_meas : MeasurableSet (qTorus '' T) := by rw [himg_pre]; exact hrep_meas hT_meas
  rw [← hmp.measure_preimage himg_meas.nullMeasurableSet,
    Measure.restrict_apply (hmp.measurable himg_meas)]
  have hpre_eq : qTorus ⁻¹' (qTorus '' T) ∩ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = T := by
    ext y; constructor
    · rintro ⟨⟨y', hy', hy'eq⟩, hy_sq⟩; rwa [← hq_inj (hT_sub hy') hy_sq hy'eq]
    · intro hy; exact ⟨⟨y, hy, rfl⟩, hT_sub hy⟩
  rw [hpre_eq]

/-! ## 2. Uniform localization in `[0, 1)²` and two-sheet injectivity -/

private lemma sectionEmbTurn_box_point {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {K b_k r_emb : ℝ} (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hK64 : K ≤ 1 / 64) (hKinv1 : |K| ≤ kMaxInv 1)
    (hr_rE : r_emb ≤ loc.r_E)
    (hr_lip : r_emb ≤ 1 / (32 * pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1))
    (hax : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ 1 / 16)
    (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    {p : ℝ × ℝ} (hp1 : p.1 ∈ Ico (0 : ℝ) 1) (hbw : |b_k * p.2| < r_emb) :
    (if i then (1 / 5 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 ∧
        (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 < 9 / 20
     else (11 / 20 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 ∧
        (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 < 4 / 5) ∧
    (1 / 4 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).2 ∧
    (sectionEmbTurn pack ρ₂_s loc K b_k i p).2 < 5 / 12 := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hKinv0 : |K| ≤ kMaxInv 0 := hKinv1.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv1.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 1))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have ha_le : aOfK K ≤ 1 / 16 := by
    unfold aOfK
    have h1 : K ^ 3 / 8 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg K]
    calc (K ^ 3 / 8) ^ ((1 : ℝ) / 2) ≤ ((1 / 16 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 1 / 16 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  set sgn := sheetSign i
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i <;> simp [sgn, sheetSign]
  set t_r : ℝ := symCrossingTime pack ρ₂_s loc K sgn + Splitting.R01.hSaddle K * (p.1 - 1 / 2)
  have ht_lt : |t_r| < 1 / 2 := by
    have h1 : |p.1 - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hp1.1, hp1.2]
    exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_of_pos hh0]; nlinarith [ht₀, hh14])
  set e_r : ℝ := b_k * p.2
  have he_rE : |e_r| < loc.r_E := hbw.trans_le hr_rE
  have hloc_p := loc.hloc hK0 hKK' sgn hsgn ((t_r : ℂ), (e_r : ℂ)) (by simpa using ht_lt.trans (by norm_num))
    (by simpa using hρ_pos) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact he_rE)
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), (e_r : ℂ))
  set u_lim : ℂ := (sgn : ℂ) * (loc.d : ℂ) * Complex.exp (t_r : ℂ)
  have hul_le : ‖u_lim‖ ≤ 1 / 32 := by
    dsimp [u_lim]
    have hsgn_n : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with h1 | h1 <;> rw [h1] <;> simp
    rw [norm_mul, norm_mul, hsgn_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos loc.hd_pos,
      Complex.norm_exp, Complex.ofReal_re]
    have hexp : Real.exp t_r ≤ 2 := by
      have h1 : t_r ≤ 1 / 2 := (le_abs_self _).trans ht_lt.le
      calc Real.exp t_r ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
        _ ≤ 2 := by
            have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
            have h3 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2)]
    nlinarith [loc.hd_le, loc.hd_pos]
  have hdep_cl := depUV_close_zero pack.hRA hsgn loc.hd_pos (by linarith [loc.hd_le])
    (pack.A_diff hK0 hKK₀) (pack.A_zero hK0 hKK₀) (pack.A_bd hK0 hKK₀)
    (fun e he => ⟨(pack.I_inv hK0 hKK₀ e he).1, (pack.I_inv hK0 hKK₀ e he).2.1⟩)
    (t := (t_r : ℂ)) (e := (e_r : ℂ))
    (by simpa using ht_lt.le.trans (by norm_num)) (by simp)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (he_rE.le.trans loc.hrE_le).trans (by linarith [pack.hRA]))
  have hdep_sm : pack.L_fwd * ‖u_dep - (u_lim, 0)‖ ≤ 1 / 32 := by
    have h1 : |e_r| ≤ 1 / (32 * pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1) := hbw.le.trans hr_lip
    have hden : 0 < 32 * pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1 := by
      have := pack.hLfwd_pos; have := loc.hd_pos; have := pack.hRA; positivity
    rw [Complex.norm_real, Real.norm_eq_abs] at hdep_cl
    have h2 : pack.L_fwd * ((162 / loc.d + 600 / pack.RA) * |e_r|) ≤ 1 / 32 := by
      have hm := (le_div_iff₀ hden).mp h1
      nlinarith [pack.hLfwd_pos, loc.hd_pos, pack.hRA, abs_nonneg e_r]
    exact (mul_le_mul_of_nonneg_left hdep_cl pack.hLfwd_pos.le).trans h2
  have hu_in : u_dep ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 2) :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
  have hul_in : (u_lim, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (pack.ρ₂ / 2) := by
    have h0 := (loc.hloc hK0 hKK' sgn hsgn ((t_r : ℂ), 0) (by simpa using ht_lt.trans (by norm_num))
      (by simpa using hρ_pos) (by simp [loc.hrE_pos])).1
    have hdep0 : depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), 0) = (u_lim, 0) := by
      unfold depUV; simp [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, u_lim]
    rw [hdep0, mem_ball_zero_iff] at h0
    exact mem_ball_zero_iff.mpr (h0.trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  set ctr : ℂ × ℂ := (if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ), 0)
  have hz₀_dist : ‖z₀ - ctr‖ ≤ 3 / 8 := by
    have h1 := pack.Ψ_lip hK0 hKK₀ (depIdx sgn) u_dep hu_in (u_lim, 0) hul_in
    have h2 := hax sgn hsgn u_lim
      (by rw [mem_ball_zero_iff]; simpa [mem_ball_zero_iff, Prod.norm_def] using hul_in)
    have h3 : ‖sepLim u_lim‖ ≤ 1 / 4 := by
      have hl := sepLim_lip_half_ball (u₁ := u_lim) (u₂ := 0) (by linarith) (by simp)
      have hs0 : sepLim 0 = (0, 0) := by unfold sepLim atanC; simp
      rw [hs0] at hl; change ‖sepLim u_lim - 0‖ ≤ 8 * ‖u_lim - 0‖ at hl
      rw [sub_zero, sub_zero] at hl; linarith
    have ht1 := norm_add_le (z₀ - psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0))
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) - ctr)
    rw [sub_add_sub_cancel] at ht1
    have ht2 := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) -
        (ctr.1 + (sepLim u_lim).1, (sepLim u_lim).2)) (sepLim u_lim)
    have hsub_eq : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) -
        (ctr.1 + (sepLim u_lim).1, (sepLim u_lim).2)) + sepLim u_lim =
        psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) - ctr := by
      ext <;> dsimp [ctr] <;> ring
    rw [hsub_eq] at ht2; linarith
  have hz₀_im : z₀.1.im = 0 ∧ z₀.2.im = 0 := by
    have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 :=
      depUV_real_im pack hK0 hKK₀ (he_rE.le.trans loc.hrE_le) (sgn := sgn) (d := loc.d) (t := t_r)
    have hu_eq : u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)
    have hu_ρ₂ : ‖u_dep‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hu_in).trans (by linarith [pack.hρ₂])
    rw [Prod.norm_def] at hu_ρ₂
    dsimp [z₀]; rw [hu_eq]
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn) _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hu_ρ₂))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hu_ρ₂))
  have hfl_p : ⌊p.1⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hp1.1, hp1.2⟩
  have hraw_eq : sectionEmbRaw pack ρ₂_s loc K b_k i p =
      ((slowToRad K z₀).1.re, (slowToRad K z₀).2.re) := by
    unfold sectionEmbRaw sectionEmbHoloUnshifted
    have hteq : (symCrossingTime pack ρ₂_s loc K sgn : ℂ) +
        (Splitting.R01.hSaddle K : ℂ) * (((p.1 - (⌊p.1⌋ : ℝ) : ℝ) : ℂ) - 1 / 2) = (t_r : ℂ) := by
      rw [hfl_p]; dsimp [t_r]; push_cast; ring
    have hweq : (b_k : ℂ) * (p.2 : ℂ) = (e_r : ℂ) := by dsimp [e_r]; push_cast; rfl
    dsimp only; rw [show sheetSign i = sgn from rfl, hteq, hweq]
  have hq_dist : |z₀.1.re - ctr.1.re| ≤ 3 / 8 :=
    (Complex.abs_re_le_norm (z₀.1 - ctr.1)).trans ((le_max_left _ _).trans hz₀_dist)
  have hY_le : ‖z₀.2‖ ≤ 3 / 8 := by simpa [ctr] using (le_max_right _ _).trans hz₀_dist
  have hξ_le : ‖ξSlow K z₀.1‖ ≤ 1 / 4 :=
    norm_ξSlow_le_quarter (ρ := 0) le_rfl (by rw [hz₀_im.1, abs_zero]; norm_num) hKinv0
  have hX_dist : |(slowToRad K z₀).1.re - ctr.1.re| ≤ 5 / 8 := by
    change |(φSlow K z₀.1).re - ctr.1.re| ≤ 5 / 8
    unfold φSlow; rw [Complex.add_re]
    have h1 := abs_add_le (z₀.1.re - ctr.1.re) (ξSlow K z₀.1).re
    have h2 := (Complex.abs_re_le_norm (ξSlow K z₀.1)).trans hξ_le
    rw [show z₀.1.re + (ξSlow K z₀.1).re - ctr.1.re = (z₀.1.re - ctr.1.re) + (ξSlow K z₀.1).re by ring]
    linarith
  have hp_dist : |(slowToRad K z₀).2.re - ω| ≤ 1 / 2 := by
    change |(LSlow K z₀.1 + (aOfK K : ℂ) * z₀.2 / deriv (φSlow K) z₀.1).re - ω| ≤ 1 / 2
    have hL_sym := LSlow_eq_symm (ρ := 1) (q := z₀.1) (by rw [hz₀_im.1, abs_zero]; norm_num) hKs1
    have hL_sub : ‖LSlow K z₀.1 - (ω : ℂ)‖ ≤ 3 / 8 := by
      rw [hL_sym]; unfold φSlow
      have hrew : ((z₀.1 + (ω : ℂ) + ξSlow K (z₀.1 + (ω : ℂ))) - (z₀.1 - (ω : ℂ) + ξSlow K (z₀.1 - (ω : ℂ))) -
          (K : ℂ) * Complex.sin (z₀.1 + ξSlow K z₀.1)) / 2 - (ω : ℂ) =
          (ξSlow K (z₀.1 + (ω : ℂ)) - ξSlow K (z₀.1 - (ω : ℂ)) - (K : ℂ) * Complex.sin (z₀.1 + ξSlow K z₀.1)) / 2 := by ring
      rw [hrew, norm_div, Complex.norm_ofNat]
      have hξ1 : ‖ξSlow K (z₀.1 + (ω : ℂ))‖ ≤ 1 / 4 :=
        norm_ξSlow_le_quarter (ρ := 0) le_rfl (by simp [hz₀_im.1]) hKinv0
      have hξ2 : ‖ξSlow K (z₀.1 - (ω : ℂ))‖ ≤ 1 / 4 :=
        norm_ξSlow_le_quarter (ρ := 0) le_rfl (by simp [hz₀_im.1]) hKinv0
      have hsin : ‖Complex.sin (z₀.1 + ξSlow K z₀.1)‖ ≤ 2 := by
        refine (norm_csin_le_exp_abs_im _).trans ?_
        have him : |(z₀.1 + ξSlow K z₀.1).im| ≤ 1 / 4 := by
          rw [Complex.add_im, hz₀_im.1, zero_add]; exact (Complex.abs_im_le_norm _).trans hξ_le
        calc Real.exp |(z₀.1 + ξSlow K z₀.1).im| ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 2 := by
              have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
              have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
              nlinarith [Real.exp_pos (1 / 2)]
      have hKsin : ‖(K : ℂ) * Complex.sin (z₀.1 + ξSlow K z₀.1)‖ ≤ 1 / 32 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK0]; nlinarith [hK64, hsin]
      have ht1 := norm_sub_le (ξSlow K (z₀.1 + (ω : ℂ)) - ξSlow K (z₀.1 - (ω : ℂ)))
        ((K : ℂ) * Complex.sin (z₀.1 + ξSlow K z₀.1))
      have ht2 := norm_sub_le (ξSlow K (z₀.1 + (ω : ℂ))) (ξSlow K (z₀.1 - (ω : ℂ)))
      linarith
    have hφ'_ge : 1 / 2 ≤ ‖deriv (φSlow K) z₀.1‖ := by
      have h1 := norm_deriv_φSlow_sub_one_le (ρ := 0) le_rfl (by rw [hz₀_im.1, abs_zero]; norm_num) hKinv0
      have ht := norm_sub_norm_le (1 : ℂ) (-(deriv (φSlow K) z₀.1 - 1))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at ht
      rw [show (1 : ℂ) + (deriv (φSlow K) z₀.1 - 1) = deriv (φSlow K) z₀.1 by ring] at ht; linarith
    have hY_term : ‖(aOfK K : ℂ) * z₀.2 / deriv (φSlow K) z₀.1‖ ≤ 1 / 16 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aOfK_pos hK0)]
      rw [div_le_iff₀ (by linarith)]
      have h1 : aOfK K * ‖z₀.2‖ ≤ (1 / 16) * (3 / 8) :=
        mul_le_mul ha_le hY_le (norm_nonneg _) (by norm_num)
      linarith
    have ht := norm_add_le (LSlow K z₀.1 - (ω : ℂ)) ((aOfK K : ℂ) * z₀.2 / deriv (φSlow K) z₀.1)
    have hre := (Complex.abs_re_le_norm _).trans ht
    have heq : (LSlow K z₀.1 - (ω : ℂ) + (aOfK K : ℂ) * z₀.2 / deriv (φSlow K) z₀.1).re =
        (LSlow K z₀.1 + (aOfK K : ℂ) * z₀.2 / deriv (φSlow K) z₀.1).re - ω := by simp; ring
    rw [heq] at hre; linarith
  have h2pi_gt : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  unfold sectionEmbTurn; rw [hraw_eq]; dsimp only
  have hω_div : ω / (2 * Real.pi) = 1 / 3 := by unfold SmallParameterStandardMap.ω; field_simp [Real.pi_pos.ne']
  have hp_turn : |(slowToRad K z₀).2.re / (2 * Real.pi) - 1 / 3| < 1 / 12 := by
    rw [← hω_div, ← sub_div, abs_div, abs_of_pos h2pi_pos, div_lt_iff₀ h2pi_pos]; linarith
  refine ⟨?_, by linarith [(abs_lt.mp hp_turn).1], by linarith [(abs_lt.mp hp_turn).2]⟩
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hctr : ctr.1.re = 2 * ω := by
      change (if (-1 : ℝ) = 1 then (ω : ℂ) else 2 * (ω : ℂ)).re = 2 * ω
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; simp
    rw [hctr] at hX_dist
    have hX_turn : |(slowToRad K z₀).1.re / (2 * Real.pi) - 2 / 3| < 5 / 48 := by
      rw [show (2 / 3 : ℝ) = 2 * ω / (2 * Real.pi) by unfold SmallParameterStandardMap.ω; field_simp [Real.pi_pos.ne'],
        ← sub_div, abs_div, abs_of_pos h2pi_pos, div_lt_iff₀ h2pi_pos]; linarith
    constructor <;> linarith [(abs_lt.mp hX_turn).1, (abs_lt.mp hX_turn).2]
  · simp only [↓reduceIte]
    have hctr : ctr.1.re = ω := by
      change (if (1 : ℝ) = 1 then (ω : ℂ) else 2 * (ω : ℂ)).re = ω
      simp only [↓reduceIte]; simp
    rw [hctr] at hX_dist
    have hX_turn : |(slowToRad K z₀).1.re / (2 * Real.pi) - 1 / 3| < 5 / 48 := by
      rw [← hω_div, ← sub_div, abs_div, abs_of_pos h2pi_pos, div_lt_iff₀ h2pi_pos]; linarith
    constructor <;> linarith [(abs_lt.mp hX_turn).1, (abs_lt.mp hX_turn).2]

/-- For small `K > 0` and `|b_k * w| < r_emb`, the two sheets land in disjoint rectangles
`(1/5, 9/20) × (1/4, 5/12)` and `(11/20, 4/5) × (1/4, 5/12)` inside `[0, 1)²`, and `sectionEmb`
is globally injective across both sheets on `Ico 0 1 × { |b_k * w| < r_emb }`. -/
theorem sectionEmbTurn_localized_and_injOn {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) :
    ∃ K_emb r_emb : ℝ, 0 < K_emb ∧ 0 < r_emb ∧ r_emb ≤ loc.r_E ∧
      ∀ {K b_k : ℝ}, 0 < K → K ≤ min loc.K₀' K_emb →
        Splitting.R01.hSaddle K ≤ 1 / 4 → 0 < b_k →
        (∀ i : Bool, |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4) →
        (∀ i : Bool, ∀ p : ℝ × ℝ, p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| < r_emb →
          (if i then (1 / 5 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 ∧
              (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 < 9 / 20
           else (11 / 20 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 ∧
              (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 < 4 / 5) ∧
          (1 / 4 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).2 ∧
          (sectionEmbTurn pack ρ₂_s loc K b_k i p).2 < 5 / 12) ∧
        InjOn (fun q : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc K b_k q.1 q.2)
          { q | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * q.2.2| < r_emb } := by
  obtain ⟨K_ax, hKax, hax⟩ := pack.axis_limit (1 / 16) (by norm_num)
  set r_emb : ℝ := min loc.r_E (1 / (32 * pack.L_fwd * (162 / loc.d + 600 / pack.RA) + 1))
  have hr_pos : 0 < r_emb := by
    have := loc.hrE_pos; have := pack.hLfwd_pos; have := loc.hd_pos; have := pack.hRA
    dsimp [r_emb]; positivity
  set K_emb : ℝ := min K_ax (min (1 / 64) (kMaxInv 1))
  have hKemb_pos : 0 < K_emb := by
    have := kMaxInv_pos 1; dsimp [K_emb]; positivity
  refine ⟨K_emb, r_emb, hKemb_pos, hr_pos, min_le_left _ _, ?_⟩
  intro K b_k hK0 hK_le hh14 hb0 ht₀
  have hKK' : K ≤ loc.K₀' := hK_le.trans (min_le_left _ _)
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKKax : K ≤ K_ax := (hK_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hK64 : K ≤ 1 / 64 := ((hK_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hKinv1 : |K| ≤ kMaxInv 1 := by
    rw [abs_of_pos hK0]; exact ((hK_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have hloc_box : ∀ i : Bool, ∀ p : ℝ × ℝ, p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| < r_emb →
      (if i then (1 / 5 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 ∧
          (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 < 9 / 20
       else (11 / 20 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 ∧
          (sectionEmbTurn pack ρ₂_s loc K b_k i p).1 < 4 / 5) ∧
      (1 / 4 : ℝ) < (sectionEmbTurn pack ρ₂_s loc K b_k i p).2 ∧
      (sectionEmbTurn pack ρ₂_s loc K b_k i p).2 < 5 / 12 := fun i p hp1 hbw =>
    sectionEmbTurn_box_point hρ_pos loc hK0 hKK' hh14 hK64 hKinv1 (min_le_left _ _) (min_le_right _ _)
      (fun sgn hsgn u hu => (hax hK0 (le_min hKK₀ hKKax) sgn hsgn u hu).1) i (ht₀ i) hp1 hbw
  refine ⟨hloc_box, ?_⟩
  rintro ⟨i₁, x₁, w₁⟩ ⟨hx1, hw1⟩ ⟨i₂, x₂, w₂⟩ ⟨hx2, hw2⟩ heq
  dsimp only at hx1 hw1 hx2 hw2 heq
  have hw1E : |b_k * w₁| < loc.r_E := hw1.trans_le (min_le_left _ _)
  have hw2E : |b_k * w₂| < loc.r_E := hw2.trans_le (min_le_left _ _)
  simp only [sectionEmb, hw1E, hw2E, ↓reduceIte] at heq
  have hb1 := hloc_box i₁ (x₁, w₁) hx1 hw1
  have hb2 := hloc_box i₂ (x₂, w₂) hx2 hw2
  have hmem_sq : ∀ i p, p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| < r_emb →
      sectionEmbTurn pack ρ₂_s loc K b_k i p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := fun i p hp1 hp2 => by
    have hb := hloc_box i p hp1 hp2
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
      exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have hsq1 := hmem_sq i₁ (x₁, w₁) hx1 hw1
  have hsq2 := hmem_sq i₂ (x₂, w₂) hx2 hw2
  have hturn_eq : sectionEmbTurn pack ρ₂_s loc K b_k i₁ (x₁, w₁) =
      sectionEmbTurn pack ρ₂_s loc K b_k i₂ (x₂, w₂) :=
    Prod.ext (coe_circle_injOn_Ico hsq1.1 hsq2.1 (congrArg Prod.fst heq))
      (coe_circle_injOn_Ico hsq1.2 hsq2.2 (congrArg Prod.snd heq))
  have hi_eq : i₁ = i₂ := by
    cases i₁ <;> cases i₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2
      have := congrArg Prod.fst hturn_eq; linarith [hb1.1.1, hb2.1.2]
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2
      have := congrArg Prod.fst hturn_eq; linarith [hb1.1.2, hb2.1.1]
    · rfl
  subst hi_eq
  have hraw_eq : sectionEmbRaw pack ρ₂_s loc K b_k i₁ (x₁, w₁) =
      sectionEmbRaw pack ρ₂_s loc K b_k i₁ (x₂, w₂) := by
    have h1 := congrArg (fun p : ℝ × ℝ => (2 * Real.pi * p.1, 2 * Real.pi * p.2)) hturn_eq
    unfold sectionEmbTurn at h1; dsimp only at h1
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne',
      mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
    exact h1
  set sgn := sheetSign i₁
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i₁ <;> simp [sgn, sheetSign]
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h' | h' <;> rw [h'] <;> norm_num
  have hfl1 : ⌊x₁⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx1.1, hx1.2⟩
  have hfl2 : ⌊x₂⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx2.1, hx2.2⟩
  have hholo1 := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i₁ (ht₀ i₁)
    (x := x₁) (w := w₁) (by rw [abs_lt]; constructor <;> linarith [hx1.1, hx1.2]) hw1E
  have hholo2 := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i₁ (ht₀ i₁)
    (x := x₂) (w := w₂) (by rw [abs_lt]; constructor <;> linarith [hx2.1, hx2.2]) hw2E
  have hC_eq : sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i₁ ((x₁ : ℂ), (w₁ : ℂ)) =
      sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i₁ ((x₂ : ℂ), (w₂ : ℂ)) := by
    unfold sectionEmbRaw at hraw_eq; simp only [hfl1, hfl2, Int.cast_zero, sub_zero] at hraw_eq
    exact Prod.ext (Complex.ext (congrArg Prod.fst hraw_eq) (by rw [hholo1.2.2.1, hholo2.2.2.1]))
      (Complex.ext (congrArg Prod.snd hraw_eq) (by rw [hholo1.2.2.2, hholo2.2.2.2]))
  set t₁ : ℝ := symCrossingTime pack ρ₂_s loc K sgn + Splitting.R01.hSaddle K * (x₁ - 1 / 2)
  set t₂ : ℝ := symCrossingTime pack ρ₂_s loc K sgn + Splitting.R01.hSaddle K * (x₂ - 1 / 2)
  set u₁ := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₁ : ℂ), ((b_k * w₁ : ℝ) : ℂ))
  set u₂ := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₂ : ℂ), ((b_k * w₂ : ℝ) : ℂ))
  have ht1_lt : |t₁| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x₁ - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2]
    nlinarith [ht₀ i₁, hh14])
  have ht2_lt : |t₂| < 1 / 2 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hh0]; have : |x₂ - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx2.1, hx2.2]
    nlinarith [ht₀ i₁, hh14])
  have hloc1 := loc.hloc hK0 hKK' sgn hsgn ((t₁ : ℂ), ((b_k * w₁ : ℝ) : ℂ))
    (by simpa using ht1_lt.trans (by norm_num)) (by simpa using hρ_pos) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw1E)
  have hloc2 := loc.hloc hK0 hKK' sgn hsgn ((t₂ : ℂ), ((b_k * w₂ : ℝ) : ℂ))
    (by simpa using ht2_lt.trans (by norm_num)) (by simpa using hρ_pos) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw2E)
  have hz_eq : psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₁ =
      psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₂ := by
    have h1 := congrArg (radToSlow K) hC_eq
    unfold sectionEmbHoloUnshifted at h1
    have hte1 : (symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (Splitting.R01.hSaddle K : ℂ) * ((x₁ : ℂ) - 1 / 2) = (t₁ : ℂ) := by
      dsimp [t₁]; push_cast; ring
    have hte2 : (symCrossingTime pack ρ₂_s loc K sgn : ℂ) + (Splitting.R01.hSaddle K : ℂ) * ((x₂ : ℂ) - 1 / 2) = (t₂ : ℂ) := by
      dsimp [t₂]; push_cast; ring
    have hwe1 : (b_k : ℂ) * (w₁ : ℂ) = ((b_k * w₁ : ℝ) : ℂ) := by push_cast; rfl
    have hwe2 : (b_k : ℂ) * (w₂ : ℂ) = ((b_k * w₂ : ℝ) : ℂ) := by push_cast; rfl
    dsimp only at h1; rw [show sheetSign i₁ = sgn from rfl, hte1, hte2, hwe1, hwe2] at h1
    have hu1_im : u₁.1.im = 0 ∧ u₁.2.im = 0 :=
      depUV_real_im pack hK0 hKK₀ (hw1E.le.trans loc.hrE_le) (sgn := sgn) (d := loc.d) (t := t₁)
    have hu2_im : u₂.1.im = 0 ∧ u₂.2.im = 0 :=
      depUV_real_im pack hK0 hKK₀ (hw2E.le.trans loc.hrE_le) (sgn := sgn) (d := loc.d) (t := t₂)
    have hz1_im : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₁).1.im = 0 := by
      have hu_eq : u₁ = ((u₁.1.re : ℂ), (u₁.2.re : ℂ)) := Prod.ext (Complex.ext rfl hu1_im.1) (Complex.ext rfl hu1_im.2)
      have hn : ‖u₁‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hloc1.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
      rw [Prod.norm_def] at hn; rw [hu_eq]
      exact (pack.Ψ_real hK0 hKK₀ (depIdx sgn) _ _ ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))).1
    have hz2_im : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u₂).1.im = 0 := by
      have hu_eq : u₂ = ((u₂.1.re : ℂ), (u₂.2.re : ℂ)) := Prod.ext (Complex.ext rfl hu2_im.1) (Complex.ext rfl hu2_im.2)
      have hn : ‖u₂‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hloc2.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
      rw [Prod.norm_def] at hn; rw [hu_eq]
      exact (pack.Ψ_real hK0 hKK₀ (depIdx sgn) _ _ ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn))
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn))).1
    rwa [radToSlow_slowToRad (ρ := 0) le_rfl hK0 (by rw [hz1_im, abs_zero]) (by simpa using hKinv1),
         radToSlow_slowToRad (ρ := 0) le_rfl hK0 (by rw [hz2_im, abs_zero]) (by simpa using hKinv1)] at h1
  have hu_eq : u₁ = u₂ := by
    have h1 := congrArg (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (depIdx sgn)) hz_eq
    have hu1_32 : u₁ ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hloc1.1).trans_le ((min_le_right _ _).trans (by linarith [pack.hr_inv])))
    have hu2_32 : u₂ ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hloc2.1).trans_le ((min_le_right _ _).trans (by linarith [pack.hr_inv])))
    have hl1 := pack.Ψinv_left hK0 hKK₀ u₁ hu1_32
    have hl2 := pack.Ψinv_left hK0 hKK₀ u₂ hu2_32
    unfold depIdx at h1
    split_ifs at h1
    · rwa [hl1.1, hl2.1] at h1
    · rwa [hl1.2, hl2.2] at h1
  have hI_eq : pack.I_of_E K ((b_k * w₁ : ℝ) : ℂ) = pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ) := by
    rw [← depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn2 loc.hd_pos.ne' ((t₁ : ℂ), ((b_k * w₁ : ℝ) : ℂ)),
        ← depUV_prod_eq (pack.A_can K) (pack.I_of_E K) hsgn2 loc.hd_pos.ne' ((t₂ : ℂ), ((b_k * w₂ : ℝ) : ℂ))]
    exact congrArg (fun u : ℂ × ℂ => u.1 * u.2) hu_eq
  have he_eq : ((b_k * w₁ : ℝ) : ℂ) = ((b_k * w₂ : ℝ) : ℂ) := by
    have hE1 := (pack.I_inv hK0 hKK₀ ((b_k * w₁ : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hw1E, loc.hrE_le, pack.hRA]))).2.2
    have hE2 := (pack.I_inv hK0 hKK₀ ((b_k * w₂ : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hw2E, loc.hrE_le, pack.hRA]))).2.2
    rw [← hE1, hI_eq, hE2]
  have hw_eq : w₁ = w₂ := mul_left_cancel₀ hb0.ne' (Complex.ofReal_injective he_eq)
  have ht_eq : t₁ = t₂ := by
    have hfst := congrArg Prod.fst hu_eq
    dsimp only [u₁, u₂, depUV] at hfst
    rw [he_eq] at hfst
    have hI_im := pack.I_real hK0 hKK₀ (b_k * w₂) (by linarith [hw2E, loc.hrE_le, pack.hRA])
    have hI_c : pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ) = ((pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using hI_im)
    have hI_in := (pack.I_inv hK0 hKK₀ ((b_k * w₂ : ℝ) : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hw2E, loc.hrE_le, pack.hRA]))).1
    have hA_im : (pack.A_can K (pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ))).im = 0 := by
      rw [hI_c]
      exact pack.A_real hK0 hKK₀ _ ((Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.mp hI_in).trans (by linarith [pack.hRA])))
    have hA_c : pack.A_can K (pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ)) =
        ((pack.A_can K (pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ))).re : ℂ) := Complex.ext rfl (by simpa using hA_im)
    have hA_pos : 0 < (pack.A_can K (pack.I_of_E K ((b_k * w₂ : ℝ) : ℂ))).re := by
      have hbd := pack.A_bd hK0 hKK₀ _ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hI_in).trans_lt (by linarith [pack.hRA])))
      have hre := (Complex.abs_re_le_norm _).trans hbd
      rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]
    have hsd_ne : (sgn : ℂ) * (loc.d : ℂ) ≠ 0 := mul_ne_zero (by rcases hsgn with h' | h' <;> rw [h'] <;> norm_num)
      (Complex.ofReal_ne_zero.mpr loc.hd_pos.ne')
    have hexp_c := mul_left_cancel₀ hsd_ne hfst
    rw [hA_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hexp_c
    exact mul_right_cancel₀ hA_pos.ne' (Real.exp_injective (Complex.ofReal_injective hexp_c))
  have hx_eq : x₁ = x₂ := by
    dsimp [t₁, t₂] at ht_eq
    have : Splitting.R01.hSaddle K * (x₁ - 1 / 2) = Splitting.R01.hSaddle K * (x₂ - 1 / 2) := by linarith
    have := mul_left_cancel₀ hh0.ne' this; linarith
  exact Prod.ext rfl (Prod.ext hx_eq hw_eq)

/-! ## 3. Exact physical area pullback -/

/-- Exact physical area pullback: for any measurable `S ⊆ Ico 0 1 × { |b_k * w| < r_emb }`,
`SmallParameterStandardMap.area (sectionEmb i '' S) = ENNReal.ofReal (aOfK K * h * b_k / (4 π²)) * volume S`. -/
theorem sectionEmb_area_pullback {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {K b_k r_emb : ℝ} (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hb0 : 0 < b_k) (hr_le : r_emb ≤ loc.r_E)
    (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    (hsq : ∀ p : ℝ × ℝ, p.1 ∈ Ico (0 : ℝ) 1 → |b_k * p.2| < r_emb →
      sectionEmbTurn pack ρ₂_s loc K b_k i p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
    (hinj : InjOn (sectionEmb pack ρ₂_s loc K b_k i) { p | p.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2| < r_emb })
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ { p | p.1 ∈ Ico (0 : ℝ) 1 ∧ |b_k * p.2| < r_emb }) :
    SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S) =
      ENNReal.ofReal (aOfK K * Splitting.R01.hSaddle K * b_k / (4 * Real.pi ^ 2)) * volume S := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  let S₀ : Set (ℝ × ℝ) := S ∩ { p | 0 < p.1 }
  have hS₀_meas : MeasurableSet S₀ := hS_meas.inter (isOpen_lt continuous_const continuous_fst).measurableSet
  have hzero_line : volume ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hS_diff_null : volume (S \ S₀) = 0 := by
    refine measure_mono_null (fun p hp => ?_) hzero_line
    have hx := (hS_sub hp.1).1
    have hnot : ¬(0 < p.1) := fun h => hp.2 ⟨hp.1, h⟩
    exact ⟨by simp; linarith [hx.1], trivial⟩
  have hvol_S₀ : volume S₀ = volume S := by
    have hle : volume S ≤ volume S₀ := by
      calc volume S = volume (S₀ ∪ (S \ S₀)) := by rw [Set.union_sdiff_cancel inter_subset_left]
        _ ≤ volume S₀ + volume (S \ S₀) := measure_union_le _ _
        _ = volume S₀ := by rw [hS_diff_null, add_zero]
    exact le_antisymm (measure_mono inter_subset_left) hle
  let qTorus : ℝ × ℝ → Torus := fun z => ((z.1 : SmallParameterStandardMap.Circle), (z.2 : SmallParameterStandardMap.Circle))
  have hturn_inj : InjOn (sectionEmbTurn pack ρ₂_s loc K b_k i) S₀ := by
    intro a ha b hb hab
    refine hinj (hS_sub ha.1) (hS_sub hb.1) ?_
    have hwa : |b_k * a.2| < loc.r_E := (hS_sub ha.1).2.trans_le hr_le
    have hwb : |b_k * b.2| < loc.r_E := (hS_sub hb.1).2.trans_le hr_le
    simp only [sectionEmb, hwa, hwb, ↓reduceIte]
    exact congrArg qTorus hab
  have hD : ∀ p ∈ S₀, HasFDerivWithinAt (sectionEmbTurn pack ρ₂_s loc K b_k i)
      (realProdMatCLM ((2 * Real.pi)⁻¹ • sectionEmbJacMat pack ρ₂_s loc K b_k i p)) S₀ p := fun p hp =>
    (sectionEmbTurn_hasFDerivAt_det hρ_pos loc hK0 hKK' hh14 i ht₀
      ⟨hp.2, (hS_sub hp.1).1.2⟩ ((hS_sub hp.1).2.trans_le hr_le)).1.hasFDerivWithinAt
  have hvol_turn : volume (sectionEmbTurn pack ρ₂_s loc K b_k i '' S₀) =
      ENNReal.ofReal (aOfK K * Splitting.R01.hSaddle K * b_k / (4 * Real.pi ^ 2)) * volume S₀ := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS₀_meas hD hturn_inj]
    have hcongr : ∀ p ∈ S₀,
        ENNReal.ofReal |(realProdMatCLM ((2 * Real.pi)⁻¹ • sectionEmbJacMat pack ρ₂_s loc K b_k i p)).det| =
        ENNReal.ofReal (aOfK K * Splitting.R01.hSaddle K * b_k / (4 * Real.pi ^ 2)) := fun p hp => by
      rw [(sectionEmbTurn_hasFDerivAt_det hρ_pos loc hK0 hKK' hh14 i ht₀
        ⟨hp.2, (hS_sub hp.1).1.2⟩ ((hS_sub hp.1).2.trans_le hr_le)).2, abs_of_pos (by positivity)]
    rw [setLIntegral_congr_fun hS₀_meas hcongr, setLIntegral_const]
  have hS_img_eq : sectionEmb pack ρ₂_s loc K b_k i '' S₀ = qTorus '' (sectionEmbTurn pack ρ₂_s loc K b_k i '' S₀) := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨sectionEmbTurn pack ρ₂_s loc K b_k i p, ⟨p, hp, rfl⟩, ?_⟩
      have hw : |b_k * p.2| < loc.r_E := (hS_sub hp.1).2.trans_le hr_le
      unfold sectionEmb; simp only [hw, ↓reduceIte]; rfl
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      have hw : |b_k * p.2| < loc.r_E := (hS_sub hp.1).2.trans_le hr_le
      unfold sectionEmb; simp only [hw, ↓reduceIte]; rfl
  have hnull_bdy : SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' (S \ S₀)) = 0 := by
    let B₀ : Set (ℝ × ℝ) := { p | p.1 = 0 ∧ |b_k * p.2| < r_emb }
    have hB₀_vol : volume B₀ = 0 :=
      measure_mono_null (show B₀ ⊆ {(0 : ℝ)} ×ˢ (univ : Set ℝ) from fun p hp => ⟨by simpa using hp.1, trivial⟩) hzero_line
    let F0 : ℝ × ℝ → ℝ × ℝ := fun p =>
      let z := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i ((p.1 : ℂ), (p.2 : ℂ))
      (z.1.re / (2 * Real.pi), z.2.re / (2 * Real.pi))
    have hF0_eq : ∀ p ∈ B₀, F0 p = sectionEmbTurn pack ρ₂_s loc K b_k i p := fun p hp => by
      simp [F0, sectionEmbTurn, sectionEmbRaw, hp.1]
    have hF0_diff : ∀ p ∈ B₀, DifferentiableAt ℝ F0 p := fun p hp => by
      have hU_open : IsOpen { q : ℝ × ℝ | |q.1 - 1 / 2| < 2 ∧ |b_k * q.2| < loc.r_E } :=
        (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const)
      have hreal_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
          (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i ((q.1 : ℂ), (q.2 : ℂ))).1.im = 0 ∧
          (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i ((q.1 : ℂ), (q.2 : ℂ))).2.im = 0 := by
        filter_upwards [hU_open.mem_nhds ⟨by rw [hp.1]; norm_num, hp.2.trans_le hr_le⟩] with q hq
        have h1 := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i ht₀ hq.1 hq.2
        exact ⟨h1.2.2.1, h1.2.2.2⟩
      have h1 := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i ht₀
        (x := p.1) (w := p.2) (by rw [hp.1]; norm_num) (hp.2.trans_le hr_le)
      have hfd := (hasFDerivAt_realPart_of_holo h1.1 hreal_ev).1.const_smul (2 * Real.pi)⁻¹
      exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun q => by ext <;> simp [F0, div_eq_inv_mul])).differentiableAt
    have hF0_null : volume (F0 '' B₀) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun p hp => (hF0_diff p hp).differentiableWithinAt) hB₀_vol
    have hsub_img : sectionEmb pack ρ₂_s loc K b_k i '' (S \ S₀) ⊆ qTorus '' (F0 '' B₀) := by
      rintro z ⟨p, ⟨hpS, hpnot⟩, rfl⟩
      have hp_sub := hS_sub hpS
      have hp0 : p.1 = 0 := le_antisymm (not_lt.mp fun h => hpnot ⟨hpS, h⟩) hp_sub.1.1
      have hpB : p ∈ B₀ := ⟨hp0, hp_sub.2⟩
      refine ⟨F0 p, ⟨p, hpB, rfl⟩, ?_⟩
      rw [hF0_eq p hpB]
      have hw : |b_k * p.2| < loc.r_E := hp_sub.2.trans_le hr_le
      unfold sectionEmb; simp only [hw, ↓reduceIte]; rfl
    let M0 : Set (ℝ × ℝ) := toMeasurable volume (F0 '' B₀) ∩ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
    have hM0_meas : MeasurableSet M0 := (measurableSet_toMeasurable volume _).inter (measurableSet_Ico.prod measurableSet_Ico)
    have hM0_sub : F0 '' B₀ ⊆ M0 := fun y hy => by
      refine ⟨subset_toMeasurable volume _ hy, ?_⟩
      rcases hy with ⟨p, hpB, rfl⟩; rw [hF0_eq p hpB]; exact hsq p (by rw [hpB.1]; norm_num) hpB.2
    have hM0_vol : volume M0 = 0 :=
      measure_mono_null inter_subset_left (by rwa [measure_toMeasurable])
    exact measure_mono_null (hsub_img.trans (image_mono hM0_sub))
      (by rw [area_qTorus_image_eq hM0_meas inter_subset_right, hM0_vol])
  have hS₀_img_area : SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S₀) =
      volume (sectionEmbTurn pack ρ₂_s loc K b_k i '' S₀) := by
    rw [hS_img_eq]
    have hsub_sq : sectionEmbTurn pack ρ₂_s loc K b_k i '' S₀ ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
      rintro _ ⟨p, hp, rfl⟩; exact hsq p (hS_sub hp.1).1 (hS_sub hp.1).2
    have hcont : ContinuousOn (sectionEmbTurn pack ρ₂_s loc K b_k i) S₀ := fun p hp =>
      (hD p hp).continuousWithinAt
    have himg_meas : MeasurableSet (sectionEmbTurn pack ρ₂_s loc K b_k i '' S₀) :=
      hS₀_meas.image_of_continuousOn_injOn hcont hturn_inj
    exact area_qTorus_image_eq himg_meas hsub_sq
  have hunion : sectionEmb pack ρ₂_s loc K b_k i '' S =
      (sectionEmb pack ρ₂_s loc K b_k i '' S₀) ∪ (sectionEmb pack ρ₂_s loc K b_k i '' (S \ S₀)) := by
    rw [← image_union, Set.union_sdiff_cancel inter_subset_left]
  have harea_eq : SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S) =
      SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S₀) := by
    refine le_antisymm ?_ (measure_mono (image_mono inter_subset_left))
    calc SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S)
        = SmallParameterStandardMap.area ((sectionEmb pack ρ₂_s loc K b_k i '' S₀) ∪
            (sectionEmb pack ρ₂_s loc K b_k i '' (S \ S₀))) := by rw [hunion]
      _ ≤ SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S₀) +
            SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' (S \ S₀)) := measure_union_le _ _
      _ = SmallParameterStandardMap.area (sectionEmb pack ρ₂_s loc K b_k i '' S₀) := by rw [hnull_bdy, add_zero]
  rw [harea_eq, hS₀_img_area, hvol_turn, hvol_S₀]

end SmallParameterStandardMap.ReturnGeom.R02
