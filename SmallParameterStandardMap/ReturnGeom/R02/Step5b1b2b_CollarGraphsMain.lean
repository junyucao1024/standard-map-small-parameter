module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1b1b_CollarPosGraphs
public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1b2a_CollarNegGraphs

@[expose] public section

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Full collar KAM invariant boundary graphs theorem (`R02` Sec 6, L257–262):
for every sufficiently large fixed `C ≥ C₀`, eventually as `k ↓ 0` there exist four `C¹` 1-periodic
real boundary graphs `γ_pos i`, `γ_neg i` (`i ∈ Bool`) in the upper/lower collars `w = ±C (h⁻¹ + O(1))`,
invariant under `sectionLiftStep` (with sheet exchange on the negative collar) and having strictly
increasing (`deriv ≥ 1 / 2`) `kickMap`- and `sectionLiftStep`-phase images. -/
theorem collar_kam_invariant_graphs {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k) :
    ∃ C₀ : ℝ, 8 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := h_mult k
      ∃ γ_pos γ_neg : Bool → ℝ → ℝ, ∀ i : Bool,
        let W := kickMap pack ρ₂_s loc K (sheetSign i) (b k)
        let R := sectionLiftStep pack ρ₂_s loc K (b k) i
        Differentiable ℝ (γ_pos i) ∧ Continuous (deriv (γ_pos i)) ∧ (∀ x : ℝ, γ_pos i (x + 1) = γ_pos i x) ∧
        (∀ x : ℝ, |γ_pos i x - C / h| ≤ 3 * C ∧ |deriv (γ_pos i) x| ≤ C / 8) ∧
        (∀ x : ℝ, 0 < (W ((x : ℂ), (γ_pos i x : ℂ))).2.re) ∧
        (∀ x : ℝ, (R ((x : ℂ), (γ_pos i x : ℂ))).2.re = γ_pos i ((R ((x : ℂ), (γ_pos i x : ℂ))).1.re)) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_pos i t : ℂ))).1.re) x) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_pos i t : ℂ))).1.re) x) ∧
        Differentiable ℝ (γ_neg i) ∧ Continuous (deriv (γ_neg i)) ∧ (∀ x : ℝ, γ_neg i (x + 1) = γ_neg i x) ∧
        (∀ x : ℝ, |γ_neg i x - (-(C / h))| ≤ 3 * C ∧ |deriv (γ_neg i) x| ≤ C / 8) ∧
        (∀ x : ℝ, (W ((x : ℂ), (γ_neg i x : ℂ))).2.re < 0) ∧
        (∀ x : ℝ, (R ((x : ℂ), (γ_neg i x : ℂ))).2.re = γ_neg (!i) ((R ((x : ℂ), (γ_neg i x : ℂ))).1.re)) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_neg i t : ℂ))).1.re) x) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_neg i t : ℂ))).1.re) x) := by
  obtain ⟨ε₁, C_g1, hε1, hCg1_pos, hkam1⟩ := kam_invariant_graph (m₀ := 1) (r₀ := 1 / 8) (R_z := 1 / 2)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε₂, C_g2, hε2, hCg2_pos, hkam2⟩ := kam_invariant_graph (m₀ := 2) (r₀ := 1 / 8) (R_z := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, D_star, hc_star, hD_star, hslope_bds⟩ := hsplit.bounds
  set D_max : ℝ := D_star + 1
  have hDmax : 0 < D_max := by dsimp [D_max]; linarith
  set ε_t : ℝ := min (min ε₁ ε₂) (min (1 / 128) (1 / (32 * max C_g1 C_g2)))
  have hεt : 0 < ε_t := lt_min (lt_min hε1 hε2) (lt_min (by norm_num) (by positivity))
  have hεt1 : ε_t ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεt2 : ε_t ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεt_le : ε_t ≤ 1 / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hCg1 : C_g1 * ε_t ≤ 1 / 32 := by
    have h1 : ε_t ≤ 1 / (32 * max C_g1 C_g2) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : C_g1 ≤ max C_g1 C_g2 := le_max_left _ _
    have hpos : 0 < max C_g1 C_g2 := lt_of_lt_of_le hCg1_pos h2
    calc C_g1 * ε_t ≤ max C_g1 C_g2 * (1 / (32 * max C_g1 C_g2)) := mul_le_mul h2 h1 hεt.le hpos.le
      _ = 1 / 32 := by field_simp [hpos.ne']
  have hCg2 : C_g2 * ε_t ≤ 1 / 32 := by
    have h1 : ε_t ≤ 1 / (32 * max C_g1 C_g2) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : C_g2 ≤ max C_g1 C_g2 := le_max_right _ _
    have hpos : 0 < max C_g1 C_g2 := lt_of_lt_of_le hCg2_pos h2
    calc C_g2 * ε_t ≤ max C_g1 C_g2 * (1 / (32 * max C_g1 C_g2)) := mul_le_mul h2 h1 hεt.le hpos.le
      _ = 1 / 32 := by field_simp [hpos.ne']
  set C₀ : ℝ := max 8 (32 * (D_max + 2) * Real.exp (2 * Real.pi * 5) / ε_t)
  refine ⟨C₀, le_max_left _ _, fun C hC_ge => ?_⟩
  have hC4 : 4 ≤ C := (by norm_num : (4 : ℝ) ≤ 8).trans ((le_max_left _ _).trans hC_ge)
  have hC0 : 0 < C := by linarith
  have hC_kick : 32 * (D_max + 2) * Real.exp (2 * Real.pi * 5) / C ≤ ε_t := by
    have h1 : 32 * (D_max + 2) * Real.exp (2 * Real.pi * 5) / ε_t ≤ C := (le_max_right _ _).trans hC_ge
    rw [div_le_iff₀ hC0]; have := (div_le_iff₀ hεt).mp h1; linarith
  have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower (L := 5) (by norm_num) (B_s := 2 * C)
    (by positivity) (min (ε_t / 32) 1) (lt_min (by positivity) zero_lt_one)
  obtain ⟨M_del, hMdel, hdel⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 4 * C) (by positivity)
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k); change 0 < 2 * Real.pi * k; positivity
  have hh_lim : Tendsto (fun k => Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Splitting.R01.tendsto_hSaddle_zero.comp hKt
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 64 ∧
      2 * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * 64 +
        4 * M_del * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) *
          Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) * 8 ≤ ε_t / 16 := by
    have h1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ min (1 / 64) (ε_t / (16 * (128 + 32 * M_del + 1))) :=
      hh_lim.eventually (Iic_mem_nhds (lt_min (by norm_num) (by positivity)))
    filter_upwards [h1, hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds pack.hK₀)), self_mem_nhdsWithin] with k hk hKle (hk0 : 0 < k)
    have hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K k) := (pack.hSaddle_bds (by unfold SmallParameterStandardMap.K; positivity) hKle).1
    have hexp_le1 : Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, hρ_pos]) hh0.le)
    have hk2 := hk.trans (min_le_right _ _)
    have hk2' : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * (16 * (128 + 32 * M_del + 1)) ≤ ε_t :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (128 + 32 * M_del + 1))).mp hk2
    refine ⟨hk.trans (min_le_left _ _), ?_⟩
    have hmul : 4 * M_del * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) *
        Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) * 8 ≤
        32 * M_del * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) := by
      have := mul_le_mul_of_nonneg_left hexp_le1 (by positivity : 0 ≤ 32 * M_del * Splitting.R01.hSaddle (SmallParameterStandardMap.K k))
      linarith [show 4 * M_del * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) *
        Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) * 8 =
        32 * M_del * Splitting.R01.hSaddle (SmallParameterStandardMap.K k) *
        Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) by ring]
    linarith
  filter_upwards [hkick, hdel, hh_sm, hslope_bds] with k hkick_k hdel_k hhm_k hsb_k
  obtain ⟨hK0, hKK', hhm, _, hb0, hL_strip, hkick_i⟩ := hkick_k
  obtain ⟨_, _, _, _, hdel_sec, _, hdel_der⟩ := hdel_k
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have hd : CollarStepData pack ρ₂_s loc K (b k) C D_max M_del ε_t :=
    { hK0 := hK0, hKK' := hKK', hh14 := hhm_k.1, hb0 := hb0, hC := hC4, hDmax := hDmax, hMdel := hMdel,
      hεt := hεt, hεt_le := hεt_le, hL_strip := by linarith, hC_kick := hC_kick, hh_del := hhm_k.2,
      hW_sym := fun i => (hkick_i i).1,
      hW_asymp := fun i p hp1 hp2 => by
        have hw := (hkick_i i).2 p hp1 hp2
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1.trans_le (min_le_left _ _), ?_⟩
        set α := normSlope (if i then d_plus else d_minus) b k
        have hα_bd : |α| ≤ D_max := by
          cases i
          · dsimp [α, D_max]; linarith [(le_max_right _ _).trans hsb_k.2]
          · dsimp [α, D_max]; linarith [(le_max_left _ _).trans hsb_k.2]
        have hsin : ‖Complex.sin (2 * (Real.pi : ℂ) * p.1)‖ ≤ Real.exp (2 * Real.pi * 5) :=
          (norm_cos_sin_two_pi_le hp1).2
        have htri := norm_add_le ((kickMap pack ρ₂_s loc K (sheetSign i) (b k) p).2 -
          (p.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))) ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))
        rw [show (kickMap pack ρ₂_s loc K (sheetSign i) (b k) p).2 -
          (p.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1)) +
          (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1) =
          (kickMap pack ρ₂_s loc K (sheetSign i) (b k) p).2 - p.2 by ring] at htri
        have hmul : ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1)‖ ≤ D_max * Real.exp (2 * Real.pi * 5) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul hα_bd hsin (norm_nonneg _) hDmax.le
        have hexp_ge1 : 1 ≤ Real.exp (2 * Real.pi * 5) := Real.one_le_exp (by positivity)
        have hδ1 : ‖(kickMap pack ρ₂_s loc K (sheetSign i) (b k) p).2 -
          (p.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))‖ ≤ 1 := hw.2.2.2.2.le.trans (min_le_right _ _)
        linarith,
      hP_ball := fun i σ hσ w hw => by
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hCh0 : 0 < C / h := div_pos hC0 hh0
        have hw₀_abs : |σ * C / h| = C / h := by rw [abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos hC0, abs_of_pos hh0]
        have hw₀_ne : σ * C / h ≠ 0 := by rcases hσ with rfl | rfl; exact (div_pos (by linarith) hh0).ne'; exact (div_neg_of_neg_of_pos (by linarith) hh0).ne
        have hhw₀ : |h * (σ * C / h)| ≤ 2 * C := by
          rw [abs_mul, abs_of_pos hh0, hw₀_abs, mul_div_cancel₀ _ hh0.ne']; linarith
        have hdist : ‖w - ((σ * C / h : ℝ) : ℂ)‖ < (C / h) / 4 := by
          rw [mem_ball, dist_eq_norm] at hw
          change ‖w - ((σ * C / h : ℝ) : ℂ)‖ < |σ * C / h| / 4 at hw
          rwa [hw₀_abs] at hw
        have hre : 0 < σ * w.re := by
          have h1 := (Complex.abs_re_le_norm _).trans_lt hdist
          rw [Complex.sub_re, Complex.ofReal_re] at h1
          rcases hσ with rfl | rfl
          · simp only [one_mul] at h1 ⊢; linarith [(abs_lt.mp h1).1]
          · simp only [neg_one_mul, neg_div] at h1 ⊢; linarith [(abs_lt.mp h1).2]
        have him : |w.im| < σ * w.re := by
          have h1 := (Complex.abs_re_le_norm _).trans_lt hdist
          have h2 := (Complex.abs_im_le_norm _).trans_lt hdist
          rw [Complex.sub_re, Complex.ofReal_re] at h1; rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
          rcases hσ with rfl | rfl
          · simp only [one_mul] at h1 ⊢; linarith [(abs_lt.mp h1).1]
          · simp only [neg_one_mul, neg_div] at h1 ⊢; linarith [(abs_lt.mp h1).2]
        have hhw : ‖(h : ℂ) * w‖ ≤ 4 * C := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
          have htri := norm_add_le (w - ((σ * C / h : ℝ) : ℂ)) ((σ * C / h : ℝ) : ℂ)
          rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, hw₀_abs] at htri
          have h1 : ‖w‖ ≤ 2 * (C / h) := by linarith
          exact (mul_le_mul_of_nonneg_left h1 hh0.le).trans (by rw [← mul_assoc, mul_comm h 2, mul_assoc, mul_div_cancel₀ _ hh0.ne']; linarith)
        have hsec := hdel_sec i σ hσ w hre him hhw
        exact ⟨hsec.2.1, hdel_der i (σ * C / h) hw₀_ne (by linarith) w hw, hsec.1⟩ }
  obtain ⟨γ_posT, hT⟩ := collar_pos_graph_pointwise hρ_pos hρ_lt hd hεt1 hCg1 hkam1 true
  obtain ⟨γ_posF, hF⟩ := collar_pos_graph_pointwise hρ_pos hρ_lt hd hεt1 hCg1 hkam1 false
  obtain ⟨γ_neg, hN⟩ := collar_neg_graphs_pointwise hρ_pos hρ_lt hd hεt2 hCg2 hkam2
  refine ⟨fun i => if i then γ_posT else γ_posF, γ_neg, fun i => ?_⟩
  dsimp only; rw [hhm]
  cases i
  · exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2,
      (hN false).1, (hN false).2.1, (hN false).2.2.1, (hN false).2.2.2.1, (hN false).2.2.2.2.1,
      (hN false).2.2.2.2.2.1, (hN false).2.2.2.2.2.2.1, (hN false).2.2.2.2.2.2.2⟩
  · exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2,
      (hN true).1, (hN true).2.1, (hN true).2.2.1, (hN true).2.2.2.1, (hN true).2.2.2.2.1,
      (hN true).2.2.2.2.2.1, (hN true).2.2.2.2.2.2.1, (hN true).2.2.2.2.2.2.2⟩

end SmallParameterStandardMap.ReturnGeom.R02
