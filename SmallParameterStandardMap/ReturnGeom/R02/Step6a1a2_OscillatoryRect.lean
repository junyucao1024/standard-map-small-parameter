module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6a1a1_FourierAndFTC

@[expose] public section

/-!
# `R02` Stage 6a1a2: Oscillatory Sheared-Rectangle Equidistribution

Builds on `Step6a1a1_FourierAndFTC` to prove:
1. `oscillatory_character_interval_tendsto`: oscillatory cancellation on any subinterval away from
   `s = 0` for every 2D Fourier character `fourier2 (m, l)`.
2. `oscillatory_interval_tendsto`: uniform-continuity partition + 2D Fourier approximation on one-sided
   intervals `Ioo a b` or `Ioo (-b) (-a)`.
3. `oscillatory_rectangle_tendsto`: symmetric two-sided sheared-rectangle equidistribution on
   `Ioo (-C) (-δ) ∪ Ioo δ C`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

private lemma oscillatory_character_interval_tendsto {a b C M_del c_exp : ℝ}
    (ha : 0 < a) (hab : a < b) (hbC : b ≤ C) (_hMdel : 0 ≤ M_del) (hc_exp : 0 < c_exp)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {hs : ℕ → ℝ} (hhs_pos : ∀ n, 0 < hs n) (hhs_zero : Tendsto hs atTop (𝓝 0))
    {P : ℕ → ℝ → ℝ} {c_pos c_neg : ℕ → ℝ}
    (hP_meas : ∀ n, Measurable (P n))
    (hP_asymp : ∀ᶠ n in atTop, ∀ s : ℝ, s ≠ 0 → |s| < C →
      |P n s - ((if 0 < s then c_pos n else c_neg n) + (hs n)⁻¹ * Real.log |s / hs n|)| ≤
        M_del * Real.exp (-c_exp / hs n))
    (mn : ℤ × ℤ) :
    Tendsto
      (fun n => ∫ s in (if sgn = 1 then Ioo a b else Ioo (-b) (-a)),
        ∫ x in Ico (0 : ℝ) 1, fourier2 mn (shearedQP (P n) s x))
      atTop
      (𝓝 (∫ _s in (if sgn = 1 then Ioo a b else Ioo (-b) (-a)),
        ∫ qp : SmallParameterStandardMap.RadianTorus, fourier2 mn qp ∂SmallParameterStandardMap.radianArea)) := by
  set I_ab : Set ℝ := if sgn = 1 then Ioo a b else Ioo (-b) (-a)
  rcases mn with ⟨m, l⟩
  have hinner : ∀ n (s : ℝ),
      (∫ x in Ico (0 : ℝ) 1, fourier2 (m, l) (shearedQP (P n) s x)) =
      if m + l = 0 then Complex.exp (-(Complex.I * (l : ℂ) * (2 * Real.pi * (P n s : ℂ)))) else 0 := fun n s => by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    set sh : ℝ := if s < 0 then (1 / 2 : ℝ) else 0
    have hcongr : ∀ x : ℝ,
        fourier2 (m, l) (shearedQP (P n) s x) =
        Complex.exp (Complex.I * ((m + l : ℤ) : ℂ) * (2 * Real.pi * (sh : ℂ)) -
          Complex.I * (l : ℂ) * (2 * Real.pi * (P n s : ℂ))) *
        Complex.exp (Complex.I * ((m + l : ℤ) : ℂ) * (2 * Real.pi * (x : ℂ))) := fun x => by
      dsimp [shearedQP, sh]
      rw [← QuotientAddGroup.mk_sub, fourier2_mk, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hcongr, intervalIntegral.integral_const_mul, integral_cexp_two_pi_int_eq]
    split_ifs with hml <;> simp [hml]
  simp_rw [hinner, integral_fourier2_radianArea]
  by_cases hml : m + l = 0
  · by_cases hl : l = 0
    · have hm : m = 0 := by omega
      simp [hl, hm]
    · have hne00 : (m, l) ≠ (0, 0) := fun h => hl (congrArg Prod.snd h)
      simp only [hml, ↓reduceIte, hne00, integral_zero]
      rw [Metric.tendsto_atTop]; intro ε' hε'
      have hexp_lim : Tendsto (fun n => M_del * Real.exp (-c_exp / hs n)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun h : ℝ => c_exp / h) (𝓝[>] 0) atTop :=
          Tendsto.const_mul_atTop hc_exp tendsto_inv_nhdsGT_zero
        have hhs_gt : Tendsto hs atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhs_zero (Eventually.of_forall hhs_pos)
        have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).comp hhs_gt).const_mul M_del
        rw [mul_zero] at h1
        exact h1.congr fun n => by simp [Function.comp_apply, neg_div]
      have hl_pos : (0 : ℝ) < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
      have herr_ev : ∀ᶠ n in atTop,
          (b - a) * (2 * Real.pi * |(l : ℝ)| * (M_del * Real.exp (-c_exp / hs n))) < ε' / 2 ∧
          (a + b) * hs n / (2 * Real.pi * |(l : ℝ)|) < ε' / 2 := by
        have h1 := (hexp_lim.const_mul ((b - a) * (2 * Real.pi * |(l : ℝ)|))).eventually
          (Iio_mem_nhds (by rw [mul_zero]; exact half_pos hε'))
        have h2 := ((hhs_zero.const_mul (a + b)).div_const (2 * Real.pi * |(l : ℝ)|)).eventually
          (Iio_mem_nhds (by rw [mul_zero, zero_div]; exact half_pos hε'))
        filter_upwards [h1, h2] with n hn1 hn2; exact ⟨by simpa [mul_assoc] using hn1, hn2⟩
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hP_asymp.and herr_ev)
      refine ⟨N₀, fun n hn => ?_⟩
      obtain ⟨hPn, herr1, herr2⟩ := hN₀ n hn
      rw [dist_zero_right]
      set c_n : ℝ := if sgn = 1 then c_pos n else c_neg n
      set lam : ℝ := 2 * Real.pi * (l : ℝ) / hs n
      have hlam_ne : lam ≠ 0 := div_ne_zero (mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.mpr hl)) (hhs_pos n).ne'
      set phase0 : ℂ := Complex.exp (-(Complex.I * (l : ℂ) * (2 * Real.pi *
        ((c_n - (hs n)⁻¹ * Real.log (hs n) : ℝ) : ℂ))))
      have hph_norm : ‖phase0‖ = 1 := by rw [Complex.norm_exp]; simp
      let g_main : ℝ → ℂ := fun s => phase0 * Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log |s| : ℂ)))
      let g_act : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (l : ℂ) * (2 * Real.pi * (P n s : ℂ))))
      have hvol_I : volume.real I_ab = b - a := by
        rw [Measure.real_def]; dsimp [I_ab]
        split_ifs
        · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
        · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
      have hI_fin : volume I_ab < ⊤ := by dsimp [I_ab]; split_ifs <;> exact measure_Ioo_lt_top
      have hpt_err : ∀ s ∈ I_ab, ‖g_act s - g_main s‖ ≤
          2 * Real.pi * |(l : ℝ)| * (M_del * Real.exp (-c_exp / hs n)) := fun s hs_in => by
        have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
        have hs_ne : s ≠ 0 := by
          dsimp [I_ab] at hs_in; rcases hsgn with rfl | rfl
          · simp only [↓reduceIte, mem_Ioo] at hs_in; linarith
          · simp only [hneg1, ↓reduceIte, mem_Ioo] at hs_in; linarith
        have hs_ltC : |s| < C := by
          dsimp [I_ab] at hs_in; rcases hsgn with rfl | rfl
          · simp only [↓reduceIte, mem_Ioo] at hs_in; rw [abs_lt]; constructor <;> linarith
          · simp only [hneg1, ↓reduceIte, mem_Ioo] at hs_in; rw [abs_lt]; constructor <;> linarith
        have hc_eq : (if 0 < s then c_pos n else c_neg n) = c_n := by
          dsimp [I_ab, c_n] at hs_in ⊢; rcases hsgn with rfl | rfl
          · simp only [↓reduceIte, mem_Ioo] at hs_in ⊢
            simp only [lt_trans ha hs_in.1, ↓reduceIte]
          · simp only [hneg1, ↓reduceIte, mem_Ioo] at hs_in ⊢
            simp only [show ¬(0 < s) by linarith, ↓reduceIte]
        have hP_s := hPn s hs_ne hs_ltC
        rw [hc_eq, abs_div, abs_of_pos (hhs_pos n), Real.log_div (abs_pos.mpr hs_ne).ne' (hhs_pos n).ne'] at hP_s
        have hmain_eq : g_main s = Complex.exp (Complex.I *
            ((-(2 * Real.pi * (l : ℝ) * (c_n + (hs n)⁻¹ * (Real.log |s| - Real.log (hs n)))) : ℝ) : ℂ)) := by
          dsimp [g_main, phase0, lam]; rw [← Complex.exp_add]; congr 1
          have hh_ne : (hs n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hhs_pos n).ne'
          push_cast; field_simp [hh_ne]; ring
        have hact_eq : g_act s = Complex.exp (Complex.I * ((-(2 * Real.pi * (l : ℝ) * P n s) : ℝ) : ℂ)) := by
          dsimp [g_act]; congr 1; push_cast; ring
        rw [hact_eq, hmain_eq]
        refine (norm_cexp_I_sub_le _ _).trans ?_
        have hdiff : -(2 * Real.pi * (l : ℝ) * P n s) -
            -(2 * Real.pi * (l : ℝ) * (c_n + (hs n)⁻¹ * (Real.log |s| - Real.log (hs n)))) =
            -(2 * Real.pi * (l : ℝ)) * (P n s - (c_n + (hs n)⁻¹ * (Real.log |s| - Real.log (hs n)))) := by ring
        rw [hdiff, abs_mul, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
        exact mul_le_mul_of_nonneg_left hP_s (by positivity)
      have hint_act : IntegrableOn g_act I_ab volume := by
        refine IntegrableOn.of_bound hI_fin ?_ 1 (Eventually.of_forall fun s => ?_)
        · exact (Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp (hP_meas n)))).neg)).aestronglyMeasurable
        · dsimp [g_act]; rw [Complex.norm_exp]; simp
      have hint_main : IntegrableOn g_main I_ab volume := by
        refine IntegrableOn.of_bound hI_fin ?_ 1 (Eventually.of_forall fun s => ?_)
        · exact (measurable_const.mul (Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (Real.measurable_log.comp continuous_abs.measurable))).neg))).aestronglyMeasurable
        · dsimp [g_main]; rw [norm_mul, hph_norm, one_mul, Complex.norm_exp]; simp
      have hdiff_int : ‖(∫ s in I_ab, g_act s) - (∫ s in I_ab, g_main s)‖ ≤
          (b - a) * (2 * Real.pi * |(l : ℝ)| * (M_del * Real.exp (-c_exp / hs n))) := by
        rw [← integral_sub hint_act hint_main]
        have h1 := norm_setIntegral_le_of_norm_le_const (hs := hI_fin) (f := fun s => g_act s - g_main s)
          (C := 2 * Real.pi * |(l : ℝ)| * (M_del * Real.exp (-c_exp / hs n))) (fun s hs => hpt_err s hs)
        rwa [hvol_I, mul_comm] at h1
      have hmain_int : ‖∫ s in I_ab, g_main s‖ ≤ (a + b) * hs n / (2 * Real.pi * |(l : ℝ)|) := by
        dsimp [g_main]; rw [integral_const_mul, norm_mul, hph_norm, one_mul]
        have hlam_abs : |lam| = 2 * Real.pi * |(l : ℝ)| / hs n := by
          dsimp [lam]; rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos (hhs_pos n)]
        have hrhs : (a + b) / |lam| = (a + b) * hs n / (2 * Real.pi * |(l : ℝ)|) := by
          rw [hlam_abs, div_div_eq_mul_div]
        rw [← hrhs]
        rcases hsgn with rfl | rfl
        · dsimp [I_ab]; simp only [↓reduceIte]
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
          have hcongr : ∀ s ∈ uIcc a b,
              Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log |s| : ℂ))) =
              Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))) := fun s hs_in => by
            rw [uIcc_of_le hab.le] at hs_in; rw [abs_of_pos (lt_of_lt_of_le ha hs_in.1)]
          rw [intervalIntegral.integral_congr hcongr]
          exact norm_integral_cexp_neg_mul_log_pos_le ha hab.le hlam_ne
        · dsimp [I_ab]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          have hneg := intervalIntegral.integral_comp_neg (a := -b) (b := -a)
            (f := fun s : ℝ => Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log |s| : ℂ))))
          simp only [neg_neg, abs_neg] at hneg
          rw [hneg]
          have hcongr : ∀ s ∈ uIcc a b,
              Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log |s| : ℂ))) =
              Complex.exp (-(Complex.I * (lam : ℂ) * (Real.log s : ℂ))) := fun s hs_in => by
            rw [uIcc_of_le hab.le] at hs_in; rw [abs_of_pos (lt_of_lt_of_le ha hs_in.1)]
          rw [intervalIntegral.integral_congr hcongr]
          exact norm_integral_cexp_neg_mul_log_pos_le ha hab.le hlam_ne
      have htri := norm_add_le ((∫ s in I_ab, g_act s) - (∫ s in I_ab, g_main s)) (∫ s in I_ab, g_main s)
      rw [sub_add_cancel] at htri
      exact (htri.trans (add_le_add hdiff_int hmain_int)).trans_lt (by linarith)
  · have hne00 : (m, l) ≠ (0, 0) := fun h => by rcases h with ⟨rfl, rfl⟩; simp at hml
    simp [hml, hne00]

private lemma partition_Ioo_ae_eq {u v : ℝ} (huv : u < v) (N1 : ℕ) (hN1 : 0 < N1) :
    let step : ℝ := (v - u) / (N1 : ℝ)
    let subI (j : Fin N1) : Set ℝ := Ioo (u + (j.val : ℝ) * step) (u + ((j.val + 1 : ℕ) : ℝ) * step)
    Pairwise (Function.onFun Disjoint subI) ∧ (∀ j : Fin N1, subI j ⊆ Ioo u v) ∧
      (⋃ j : Fin N1, subI j) =ᵐ[volume] Ioo u v := by
  intro step subI
  have hlen : 0 < v - u := sub_pos.mpr huv
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr hN1
  have hstep_pos : 0 < step := div_pos hlen hN1_pos
  have hsub : ∀ j : Fin N1, subI j ⊆ Ioo u v := fun j s hs => by
    have h0 : 0 ≤ (j.val : ℝ) * step := by positivity
    have h1 : ((j.val + 1 : ℕ) : ℝ) * step ≤ v - u := by
      calc ((j.val + 1 : ℕ) : ℝ) * step ≤ (N1 : ℝ) * step :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)) hstep_pos.le
        _ = v - u := mul_div_cancel₀ _ hN1_pos.ne'
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨?_, hsub, ?_⟩
  · intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro s hs1 hs2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : ((j₁.val + 1 : ℕ) : ℝ) * step ≤ (j₂.val : ℝ) * step :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hstep_pos.le
      linarith [hs1.2, hs2.1]
    · have hle : ((j₂.val + 1 : ℕ) : ℝ) * step ≤ (j₁.val : ℝ) * step :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hstep_pos.le
      linarith [hs2.2, hs1.1]
  · have hU_sub : (⋃ j : Fin N1, subI j) ⊆ Ioo u v := iUnion_subset hsub
    have hdiff_sub : Ioo u v \ (⋃ j : Fin N1, subI j) ⊆
        (fun k : ℕ => u + (k : ℝ) * step) '' (Icc 0 N1 : Set ℕ) := by
      intro s ⟨hsI, hsnot⟩
      by_contra hnot_pt
      let t : ℝ := (s - u) / step
      have ht0 : 0 < t := div_pos (sub_pos.mpr hsI.1) hstep_pos
      have htN : t < (N1 : ℝ) := by
        dsimp [t]; rw [div_lt_iff₀ hstep_pos]
        have : (N1 : ℝ) * step = v - u := mul_div_cancel₀ _ hN1_pos.ne'
        linarith [hsI.2]
      let j₀ : ℕ := Nat.floor t
      have hj₀_lt : j₀ < N1 := (Nat.floor_lt ht0.le).mpr htN
      have hge : u + (j₀ : ℝ) * step ≤ s := by
        have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le ht0.le) hstep_pos.le
        rw [div_mul_cancel₀ _ hstep_pos.ne'] at h2; linarith
      have hlt : s < u + ((j₀ + 1 : ℕ) : ℝ) * step := by
        have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hstep_pos
        rw [div_mul_cancel₀ _ hstep_pos.ne'] at h2; push_cast; linarith
      have hgt : u + (j₀ : ℝ) * step < s :=
        lt_of_le_of_ne hge fun heq => hnot_pt ⟨j₀, ⟨Nat.zero_le _, Nat.le_of_lt hj₀_lt⟩, heq⟩
      exact hsnot (mem_iUnion.mpr ⟨⟨j₀, hj₀_lt⟩, hgt, hlt⟩)
    have hdiff_null : volume (Ioo u v \ (⋃ j : Fin N1, subI j)) = 0 :=
      measure_mono_null hdiff_sub ((Set.to_countable _).image _ |>.measure_zero volume)
    exact
      (ae_eq_set.mpr ⟨hdiff_null, by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]⟩).symm

lemma oscillatory_interval_tendsto {a b C M_del c_exp : ℝ}
    (ha : 0 < a) (hab : a < b) (hbC : b ≤ C) (hMdel : 0 ≤ M_del) (hc_exp : 0 < c_exp)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {hs : ℕ → ℝ} (hhs_pos : ∀ n, 0 < hs n) (hhs_zero : Tendsto hs atTop (𝓝 0))
    {P : ℕ → ℝ → ℝ} {c_pos c_neg : ℕ → ℝ}
    (hP_meas : ∀ n, Measurable (P n))
    (hP_asymp : ∀ᶠ n in atTop, ∀ s : ℝ, s ≠ 0 → |s| < C →
      |P n s - ((if 0 < s then c_pos n else c_neg n) + (hs n)⁻¹ * Real.log |s / hs n|)| ≤
        M_del * Real.exp (-c_exp / hs n))
    (f : ℝ × SmallParameterStandardMap.RadianTorus → ℝ) (hf_cont : Continuous f) :
    Tendsto
      (fun n => ∫ s in (if sgn = 1 then Ioo a b else Ioo (-b) (-a)),
        ∫ x in Ico (0 : ℝ) 1, f (s, shearedQP (P n) s x))
      atTop
      (𝓝 (∫ s in (if sgn = 1 then Ioo a b else Ioo (-b) (-a)),
        ∫ qp : SmallParameterStandardMap.RadianTorus, f (s, qp) ∂SmallParameterStandardMap.radianArea)) := by
  have hfin_area := isFiniteMeasure_radianArea
  set u : ℝ := if sgn = 1 then a else -b
  set v : ℝ := if sgn = 1 then b else -a
  have hI_eq : (if sgn = 1 then Ioo a b else Ioo (-b) (-a)) = Ioo u v := by
    dsimp [u, v]; split_ifs <;> rfl
  rw [hI_eq]
  have huv : u < v := by dsimp [u, v]; split_ifs <;> linarith
  have hlen_eq : v - u = b - a := by dsimp [u, v]; split_ifs <;> ring
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hK_comp : IsCompact (Icc u v ×ˢ (univ : Set SmallParameterStandardMap.RadianTorus)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B_f, hBf_bd⟩ := hK_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  set B_f0 : ℝ := max 0 B_f
  have hBf : ∀ s ∈ Icc u v, ∀ qp : SmallParameterStandardMap.RadianTorus, |f (s, qp)| ≤ B_f0 := fun s hs qp => by
    have h1 : |f (s, qp)| ≤ B_f := by simpa [Real.norm_eq_abs] using hBf_bd (s, qp) ⟨hs, mem_univ qp⟩
    exact h1.trans (le_max_right _ _)
  rw [Metric.tendsto_atTop]; intro ε hε
  set η : ℝ := ε / (6 * (b - a))
  have hη : 0 < η := by dsimp [η]; positivity
  have huc := hK_comp.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ρ)
  set N1 : ℕ := N + 1
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by positivity
  set step : ℝ := (v - u) / (N1 : ℝ)
  have hstep_eq : step = (b - a) / (N1 : ℝ) := by dsimp [step]; rw [hlen_eq]
  have hstep_lt : step < ρ := by
    rw [hstep_eq, div_lt_iff₀ hN1_pos]
    have h1 : (b - a) / ρ < (N1 : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    rw [div_lt_iff₀ hρ_pos] at h1; linarith
  let s_pt (k : ℕ) : ℝ := u + (k : ℝ) * step
  let subI (j : Fin N1) : Set ℝ := Ioo (s_pt j.val) (s_pt (j.val + 1))
  obtain ⟨hdisj, hsub_I, hae_union⟩ := partition_Ioo_ae_eq huv N1 (Nat.succ_pos N)
  have hvol_j : ∀ j : Fin N1, volume.real (subI j) = step := fun j => by
    rw [Measure.real_def]; dsimp [subI, s_pt]
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by push_cast; linarith [div_pos hlen hN1_pos, hstep_eq])]
    push_cast; ring
  have hvol_Ico01 : volume.real (Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, Real.volume_Ico]; norm_num
  have hIco_fin : volume (Ico (0 : ℝ) 1) < ⊤ := measure_Ico_lt_top
  have hsub_fin : ∀ j : Fin N1, volume (subI j) < ⊤ := fun _ => measure_Ioo_lt_top
  have hIuv_fin : volume (Ioo u v) < ⊤ := measure_Ioo_lt_top
  have happrox : ∀ j : Fin N1, ∃ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ),
      ∀ qp : SmallParameterStandardMap.RadianTorus,
        ‖((f (s_pt j.val, qp) : ℝ) : ℂ) - ∑ mn ∈ S, c mn * fourier2 mn qp‖ < η := fun j =>
    exists_trigPoly2_approx ⟨fun qp => (f (s_pt j.val, qp) : ℂ),
      Complex.continuous_ofReal.comp (hf_cont.comp (continuous_const.prodMk continuous_id))⟩ hη
  choose S_j c_j happrox_j using happrox
  -- Convergence of trig-poly approximation on each subinterval `subI j`
  have hpoly_j : ∀ j : Fin N1,
      Tendsto
        (fun n => ∫ s in subI j, ∫ x in Ico (0 : ℝ) 1,
          (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)
        atTop
        (𝓝 (∫ _s in subI j,
          ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea)) := by
    intro j
    have hs_lt : s_pt j.val < s_pt (j.val + 1) := by
      dsimp [s_pt]; push_cast; linarith [div_pos hlen hN1_pos, hstep_eq]
    have hsub_t : ∀ mn ∈ S_j j,
        Tendsto
          (fun n => c_j j mn * ∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, fourier2 mn (shearedQP (P n) s x))
          atTop
          (𝓝 (c_j j mn * ∫ _s in subI j, ∫ qp : SmallParameterStandardMap.RadianTorus, fourier2 mn qp ∂SmallParameterStandardMap.radianArea)) := fun mn _ => by
      refine Tendsto.const_mul (c_j j mn) ?_
      have hj_lo : u ≤ s_pt j.val := by
        dsimp [s_pt]
        have hstep_nn : 0 ≤ step := by rw [hstep_eq]; positivity
        have : 0 ≤ (j.val : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_nn
        linarith
      have hj_hi : s_pt (j.val + 1) ≤ v := by
        dsimp [s_pt]
        have hle : ((j.val + 1 : ℕ) : ℝ) * step ≤ (N1 : ℝ) * step :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)) (by rw [hstep_eq]; positivity)
        have hNstep : (N1 : ℝ) * step = v - u := mul_div_cancel₀ _ hN1_pos.ne'
        linarith
      rcases hsgn with rfl | rfl
      · dsimp [u, v] at hj_lo hj_hi; simp only [↓reduceIte] at hj_lo hj_hi
        simpa only [↓reduceIte] using
          oscillatory_character_interval_tendsto (lt_of_lt_of_le ha hj_lo) hs_lt (hj_hi.trans hbC) hMdel hc_exp
            1 (Or.inl rfl) hhs_pos hhs_zero hP_meas hP_asymp mn
      · dsimp [u, v] at hj_lo hj_hi; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hj_lo hj_hi
        simpa only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_neg] using
          oscillatory_character_interval_tendsto (by linarith) (neg_lt_neg hs_lt) (by linarith) hMdel hc_exp
            (-1) (Or.inr rfl) hhs_pos hhs_zero hP_meas hP_asymp mn
    have hre_t := (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum (S_j j) hsub_t)
    have hint_c : ∀ n (mn : ℤ × ℤ), IntegrableOn (fun s => ∫ x in Ico (0 : ℝ) 1, fourier2 mn (shearedQP (P n) s x))
        (subI j) volume := fun n mn => by
      have hm : Measurable (fun s => ∫ x in Ico (0 : ℝ) 1, fourier2 mn (shearedQP (P n) s x)) :=
        ((fourier2 mn).continuous.measurable.comp (measurable_shearedQP (hP_meas n))).stronglyMeasurable.integral_prod_right'.measurable
      refine IntegrableOn.of_bound (hsub_fin j) hm.aestronglyMeasurable 1 (Eventually.of_forall fun s => ?_)
      have hle := norm_setIntegral_le_of_norm_le_const (hs := hIco_fin)
        (f := fun x => fourier2 mn (shearedQP (P n) s x)) (C := 1) (fun x _ => (norm_fourier2 mn _).le)
      simpa [hvol_Ico01] using hle
    have hrhs_eq : (∑ mn ∈ S_j j, c_j j mn * ∫ _s in subI j,
          ∫ qp : SmallParameterStandardMap.RadianTorus, fourier2 mn qp ∂SmallParameterStandardMap.radianArea).re =
        ∫ _s in subI j,
          ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea := by
      have h1 : ∀ mn, Integrable (fun qp : SmallParameterStandardMap.RadianTorus => c_j j mn * fourier2 mn qp) SmallParameterStandardMap.radianArea := fun mn =>
        (continuous_const.mul (fourier2 mn).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hinner_eq : (∑ mn ∈ S_j j, c_j j mn * ∫ qp : SmallParameterStandardMap.RadianTorus, fourier2 mn qp ∂SmallParameterStandardMap.radianArea).re =
          ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea := by
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ (fun mn _ => h1 mn), ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (integrable_finsetSum _ (fun mn _ => h1 mn))]
        rfl
      simp only [setIntegral_const, Complex.real_smul, smul_eq_mul]
      have hpull : (∑ mn ∈ S_j j, c_j j mn * ((volume.real (subI j) : ℂ) *
            ∫ qp : SmallParameterStandardMap.RadianTorus, fourier2 mn qp ∂SmallParameterStandardMap.radianArea)) =
          (volume.real (subI j) : ℂ) *
          (∑ mn ∈ S_j j, c_j j mn * ∫ qp : SmallParameterStandardMap.RadianTorus, fourier2 mn qp ∂SmallParameterStandardMap.radianArea) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mn _ => by ring
      rw [hpull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinner_eq]
    rw [← hrhs_eq]
    refine hre_t.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    have hsum_int : ∀ s : ℝ, (∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) =
        (∑ mn ∈ S_j j, c_j j mn * ∫ x in Ico (0 : ℝ) 1, fourier2 mn (shearedQP (P n) s x)).re := fun s => by
      have hi_x : ∀ mn, IntegrableOn (fun x => c_j j mn * fourier2 mn (shearedQP (P n) s x)) (Ico (0 : ℝ) 1) volume := fun mn =>
        IntegrableOn.of_bound hIco_fin
          (continuous_const.mul ((fourier2 mn).continuous.comp (continuous_shearedQP_right (P n) s))).aestronglyMeasurable
          ‖c_j j mn‖ (Eventually.of_forall fun x => by rw [norm_mul, norm_fourier2, mul_one])
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun mn _ => hi_x mn), ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (integrable_finsetSum _ (fun mn _ => hi_x mn))]
      rfl
    simp_rw [hsum_int]
    change _ = ∫ s in subI j, Complex.reCLM (∑ mn ∈ S_j j, c_j j mn * ∫ x in Ico (0 : ℝ) 1, fourier2 mn (shearedQP (P n) s x))
    rw [Complex.reCLM.integral_comp_comm
      (integrable_finsetSum _ fun mn _ => (hint_c n mn).const_mul (c_j j mn)),
      integral_finsetSum _ fun mn _ => (hint_c n mn).const_mul (c_j j mn)]
    simp_rw [integral_const_mul]; rfl
  have hsum_poly := tendsto_finsetSum Finset.univ (fun j _ => hpoly_j j)
  rw [Metric.tendsto_atTop] at hsum_poly
  obtain ⟨N₀, hN₀⟩ := hsum_poly (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  have hpt_close : ∀ (j : Fin N1) (s : ℝ), s ∈ subI j → ∀ qp : SmallParameterStandardMap.RadianTorus,
      |f (s, qp) - (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re| ≤ 2 * η := fun j s hs qp => by
    have hs_in_J : s ∈ Icc u v := Ioo_subset_Icc_self (hsub_I j hs)
    have hsj_in_J : s_pt j.val ∈ Icc u v := by
      have h0 : 0 ≤ (j.val : ℝ) * step := by rw [hstep_eq]; positivity
      have h1 : (j.val : ℝ) * step ≤ v - u := by
        calc (j.val : ℝ) * step ≤ (N1 : ℝ) * step :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt j.isLt)) (by rw [hstep_eq]; positivity)
          _ = v - u := mul_div_cancel₀ _ hN1_pos.ne'
      exact ⟨by dsimp [s_pt]; linarith, by dsimp [s_pt]; linarith⟩
    have hdist : dist (s, qp) (s_pt j.val, qp) < ρ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      have hdiff_s : s_pt (j.val + 1) - s_pt j.val = step := by dsimp [s_pt]; push_cast; ring
      linarith [hs.2]
    have h1 : |f (s, qp) - f (s_pt j.val, qp)| < η := by
      simpa [Real.dist_eq] using hρ (s, qp) ⟨hs_in_J, mem_univ qp⟩ (s_pt j.val, qp) ⟨hsj_in_J, mem_univ qp⟩ hdist
    have h2 : |f (s_pt j.val, qp) - (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re| < η := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm _).trans_lt (happrox_j j qp)
    have htri := abs_add_le (f (s, qp) - f (s_pt j.val, qp)) (f (s_pt j.val, qp) - (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re)
    rw [sub_add_sub_cancel] at htri; linarith
  let G_lhs (s : ℝ) : ℝ := ∫ x in Ico (0 : ℝ) 1, f (s, shearedQP (P n) s x)
  let G_rhs (s : ℝ) : ℝ := ∫ qp : SmallParameterStandardMap.RadianTorus, f (s, qp) ∂SmallParameterStandardMap.radianArea
  have hG_lhs_int : IntegrableOn G_lhs (Ioo u v) volume := by
    have hm : Measurable G_lhs :=
      (hf_cont.measurable.comp (measurable_fst.prodMk (measurable_shearedQP (hP_meas n)))).stronglyMeasurable.integral_prod_right'.measurable
    refine IntegrableOn.of_bound hIuv_fin hm.aestronglyMeasurable B_f0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hle := norm_setIntegral_le_of_norm_le_const (hs := hIco_fin)
      (f := fun x => f (s, shearedQP (P n) s x)) (C := B_f0) (fun x _ => by simpa [Real.norm_eq_abs] using hBf s (Ioo_subset_Icc_self hs) _)
    simpa [G_lhs, hvol_Ico01] using hle
  have hG_rhs_int : IntegrableOn G_rhs (Ioo u v) volume := by
    have hm : Measurable G_rhs := hf_cont.measurable.stronglyMeasurable.integral_prod_right'.measurable
    refine IntegrableOn.of_bound hIuv_fin hm.aestronglyMeasurable B_f0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hle := norm_integral_le_of_norm_le_const (μ := SmallParameterStandardMap.radianArea)
      (f := fun qp => f (s, qp)) (C := B_f0) (Eventually.of_forall fun qp => by simpa [Real.norm_eq_abs] using hBf s (Ioo_subset_Icc_self hs) qp)
    simpa [G_rhs, Measure.real_def, radianArea_univ] using hle
  have hsplit_lhs : (∫ s in Ioo u v, G_lhs s) = ∑ j : Fin N1, ∫ s in subI j, G_lhs s := by
    rw [← setIntegral_congr_set hae_union,
      integral_iUnion (fun _ => measurableSet_Ioo) hdisj (hG_lhs_int.mono_set (iUnion_subset hsub_I)),
      tsum_fintype]
  have hsplit_rhs : (∫ s in Ioo u v, G_rhs s) = ∑ j : Fin N1, ∫ s in subI j, G_rhs s := by
    rw [← setIntegral_congr_set hae_union,
      integral_iUnion (fun _ => measurableSet_Ioo) hdisj (hG_rhs_int.mono_set (iUnion_subset hsub_I)),
      tsum_fintype]
  have hdiff_lhs : |∑ j : Fin N1, (∫ s in subI j, G_lhs s) -
      ∑ j : Fin N1, (∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)| ≤
      2 * η * (b - a) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin N1, |(∫ s in subI j, G_lhs s) -
        (∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)| ≤
        2 * η * step := fun j => by
      have hint_p : IntegrableOn (fun s => ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)
          (subI j) volume := by
        set M : ℝ := ∑ mn ∈ S_j j, ‖c_j j mn‖
        have hM : ∀ qp, |(∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re| ≤ M := fun qp =>
          (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun mn _ => by
            rw [norm_mul, norm_fourier2, mul_one]))
        have hc : Continuous (fun qp : SmallParameterStandardMap.RadianTorus => (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re) :=
          Complex.continuous_re.comp (continuous_finsetSum _ fun mn _ => continuous_const.mul (fourier2 mn).continuous)
        have hm : Measurable (fun s => ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) :=
          (hc.measurable.comp (measurable_shearedQP (hP_meas n))).stronglyMeasurable.integral_prod_right'.measurable
        refine IntegrableOn.of_bound (hsub_fin j) hm.aestronglyMeasurable M (Eventually.of_forall fun s => ?_)
        have hle := norm_setIntegral_le_of_norm_le_const (hs := hIco_fin)
          (f := fun x => (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) (C := M)
          (fun x _ => by simpa [Real.norm_eq_abs] using hM _)
        simpa [hvol_Ico01] using hle
      rw [← integral_sub (hG_lhs_int.mono_set (hsub_I j)) hint_p]
      have h1 := norm_setIntegral_le_of_norm_le_const (hs := hsub_fin j) (s := subI j)
        (f := fun s => G_lhs s - ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)
        (C := 2 * η) (fun s hs => by
          dsimp [G_lhs]
          have hc1 : Continuous (fun x : ℝ => f (s, shearedQP (P n) s x)) :=
            hf_cont.comp (continuous_const.prodMk (continuous_shearedQP_right (P n) s))
          have hc2 : Continuous (fun x : ℝ => (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) :=
            (Complex.continuous_re.comp (continuous_finsetSum _ fun mn _ => continuous_const.mul (fourier2 mn).continuous)).comp
              (continuous_shearedQP_right (P n) s)
          rw [← integral_sub (hc1.integrableOn_Icc.mono_set Ico_subset_Icc_self) (hc2.integrableOn_Icc.mono_set Ico_subset_Icc_self)]
          have hle := norm_setIntegral_le_of_norm_le_const (hs := hIco_fin)
            (f := fun x => f (s, shearedQP (P n) s x) - (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)
            (C := 2 * η) (fun x _ => by simpa [Real.norm_eq_abs] using hpt_close j s hs (shearedQP (P n) s x))
          simpa [hvol_Ico01] using hle)
      rw [Real.norm_eq_abs, hvol_j j] at h1; exact h1
    calc ∑ j : Fin N1, |(∫ s in subI j, G_lhs s) - _|
        ≤ ∑ _j : Fin N1, (2 * η * step) := Finset.sum_le_sum fun j _ => hterm j
      _ = (N1 : ℝ) * (2 * η * step) := by simp
      _ = 2 * η * (b - a) := by rw [hstep_eq]; field_simp [hN1_pos.ne']
  have hdiff_rhs : |∑ j : Fin N1, (∫ s in subI j, G_rhs s) -
      ∑ j : Fin N1, (∫ _s in subI j, ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea)| ≤
      2 * η * (b - a) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin N1, |(∫ s in subI j, G_rhs s) -
        (∫ _s in subI j, ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea)| ≤
        2 * η * step := fun j => by
      rw [← integral_sub (hG_rhs_int.mono_set (hsub_I j)) (integrableOn_const (hs := (hsub_fin j).ne))]
      have h1 := norm_setIntegral_le_of_norm_le_const (hs := hsub_fin j) (s := subI j)
        (f := fun s => G_rhs s - ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea)
        (C := 2 * η) (fun s hs => by
          dsimp [G_rhs]
          have hi1 : Integrable (fun qp => f (s, qp)) SmallParameterStandardMap.radianArea :=
            (hf_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun qp => (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re) SmallParameterStandardMap.radianArea :=
            (Complex.continuous_re.comp (continuous_finsetSum _ fun mn _ => continuous_const.mul (fourier2 mn).continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hi1 hi2]
          have hle := norm_integral_le_of_norm_le_const (μ := SmallParameterStandardMap.radianArea)
            (f := fun qp => f (s, qp) - (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re) (C := 2 * η)
            (Eventually.of_forall fun qp => by simpa [Real.norm_eq_abs] using hpt_close j s hs qp)
          simpa [Measure.real_def, radianArea_univ] using hle)
      rw [Real.norm_eq_abs, hvol_j j] at h1; exact h1
    calc ∑ j : Fin N1, |(∫ s in subI j, G_rhs s) - _|
        ≤ ∑ _j : Fin N1, (2 * η * step) := Finset.sum_le_sum fun j _ => hterm j
      _ = (N1 : ℝ) * (2 * η * step) := by simp
      _ = 2 * η * (b - a) := by rw [hstep_eq]; field_simp [hN1_pos.ne']
  have hmid : |∑ j : Fin N1, (∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) -
      ∑ j : Fin N1, (∫ _s in subI j, ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea)| <
      ε / 3 := by
    simpa [Real.dist_eq, subI] using hN₀ n hn
  have h2η : 2 * η * (b - a) = ε / 3 := by dsimp [η]; field_simp [hlen.ne']; ring
  change dist (∫ s in Ioo u v, G_lhs s) (∫ s in Ioo u v, G_rhs s) < ε
  rw [hsplit_lhs, hsplit_rhs, Real.dist_eq]
  rw [abs_sub_comm (∑ j : Fin N1, ∫ s in subI j, G_rhs s)] at hdiff_rhs
  have ht1 := abs_add_le
    ((∑ j : Fin N1, ∫ s in subI j, G_lhs s) - ∑ j : Fin N1, ∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re)
    ((∑ j : Fin N1, ∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) - ∑ j : Fin N1, ∫ s in subI j, G_rhs s)
  have ht2 := abs_add_le
    ((∑ j : Fin N1, ∫ s in subI j, ∫ x in Ico (0 : ℝ) 1, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn (shearedQP (P n) s x)).re) -
      ∑ j : Fin N1, ∫ _s in subI j, ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea)
    ((∑ j : Fin N1, ∫ _s in subI j, ∫ qp : SmallParameterStandardMap.RadianTorus, (∑ mn ∈ S_j j, c_j j mn * fourier2 mn qp).re ∂SmallParameterStandardMap.radianArea) -
      ∑ j : Fin N1, ∫ s in subI j, G_rhs s)
  rw [sub_add_sub_cancel] at ht1 ht2
  linarith

lemma oscillatory_rectangle_tendsto {C δ M_del c_exp : ℝ}
    (hδ0 : 0 < δ) (hδC : δ < C) (hMdel : 0 ≤ M_del) (hc_exp : 0 < c_exp)
    {hs : ℕ → ℝ} (hhs_pos : ∀ n, 0 < hs n) (hhs_zero : Tendsto hs atTop (𝓝 0))
    {P : ℕ → ℝ → ℝ} {c_pos c_neg : ℕ → ℝ}
    (hP_meas : ∀ n, Measurable (P n))
    (hP_asymp : ∀ᶠ n in atTop, ∀ s : ℝ, s ≠ 0 → |s| < C →
      |P n s - ((if 0 < s then c_pos n else c_neg n) + (hs n)⁻¹ * Real.log |s / hs n|)| ≤
        M_del * Real.exp (-c_exp / hs n))
    (f : ℝ × SmallParameterStandardMap.RadianTorus → ℝ) (hf_cont : Continuous f) :
    Tendsto
      (fun n => ∫ s in (Ioo (-C) (-δ) ∪ Ioo δ C),
        ∫ x in Ico (0 : ℝ) 1, f (s, shearedQP (P n) s x))
      atTop
      (𝓝 (∫ s in (Ioo (-C) (-δ) ∪ Ioo δ C),
        ∫ qp : SmallParameterStandardMap.RadianTorus, f (s, qp) ∂SmallParameterStandardMap.radianArea)) := by
  have hfin_area := isFiniteMeasure_radianArea
  have hpos := oscillatory_interval_tendsto hδ0 hδC le_rfl hMdel hc_exp 1 (Or.inl rfl)
    hhs_pos hhs_zero hP_meas hP_asymp f hf_cont
  have hneg := oscillatory_interval_tendsto hδ0 hδC le_rfl hMdel hc_exp (-1) (Or.inr rfl)
    hhs_pos hhs_zero hP_meas hP_asymp f hf_cont
  simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hpos hneg
  have hdisj : Disjoint (Ioo (-C) (-δ)) (Ioo δ C) := Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1]
  have hK : IsCompact (Icc (-C) C ×ˢ (univ : Set SmallParameterStandardMap.RadianTorus)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨B_f, hBf⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
  set B_f0 : ℝ := max 0 B_f
  have hvol_Ico01 : volume.real (Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, Real.volume_Ico]; norm_num
  have hrhs_int : ∀ a b : ℝ, -C ≤ a → b ≤ C →
      IntegrableOn (fun s => ∫ qp : SmallParameterStandardMap.RadianTorus, f (s, qp) ∂SmallParameterStandardMap.radianArea) (Ioo a b) volume := fun a b ha hb => by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      hf_cont.measurable.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable B_f0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsC : s ∈ Icc (-C) C := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hle := norm_integral_le_of_norm_le_const (μ := SmallParameterStandardMap.radianArea)
      (f := fun qp => f (s, qp)) (C := B_f0) (Eventually.of_forall fun qp =>
        (hBf (s, qp) ⟨hsC, mem_univ qp⟩).trans (le_max_right _ _))
    simpa [Measure.real_def, radianArea_univ] using hle
  have hlhs_int : ∀ n (a b : ℝ), -C ≤ a → b ≤ C →
      IntegrableOn (fun s => ∫ x in Ico (0 : ℝ) 1, f (s, shearedQP (P n) s x)) (Ioo a b) volume := fun n a b ha hb => by
    have hm : Measurable (fun s => ∫ x in Ico (0 : ℝ) 1, f (s, shearedQP (P n) s x)) :=
      (hf_cont.measurable.comp (measurable_fst.prodMk (measurable_shearedQP (hP_meas n)))).stronglyMeasurable.integral_prod_right'.measurable
    refine IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable B_f0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsC : s ∈ Icc (-C) C := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hle := norm_setIntegral_le_of_norm_le_const (hs := (measure_Ico_lt_top : volume (Ico (0 : ℝ) 1) < ⊤))
      (f := fun x => f (s, shearedQP (P n) s x)) (C := B_f0) (fun x _ =>
        (hBf (s, shearedQP (P n) s x) ⟨hsC, mem_univ _⟩).trans (le_max_right _ _))
    simpa [hvol_Ico01] using hle
  have hsum := hneg.add hpos
  rw [← setIntegral_union hdisj measurableSet_Ioo
    (hrhs_int (-C) (-δ) le_rfl (by linarith)) (hrhs_int δ C (by linarith) le_rfl)] at hsum
  refine hsum.congr fun n => ?_
  exact (setIntegral_union hdisj measurableSet_Ioo
    (hlhs_int n (-C) (-δ) le_rfl (by linarith)) (hlhs_int n δ C (by linarith) le_rfl)).symm

end SmallParameterStandardMap.ReturnGeom.R02
