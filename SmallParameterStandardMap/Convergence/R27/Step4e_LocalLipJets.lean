module

public import SmallParameterStandardMap.Convergence.R27.Step4d_SecantLimits

@[expose] public section

/-!
# R27 Step 4e (`R25` Part 2a Local Lipschitz Jets & Support Trimming)

Combines `Step4c_TightSubseq` and `Step4d_SecantLimits` with `C₁.rigidity_test` to prove:
1. `local_lipschitz_jet_on_piece`: a.e. local Lipschitz jet control on any cutoff-chart piece.
2. `ae_prod_swap_poly_id` & `ae_exists_localLipAt_on_piece`: fiberwise a.e. `LocalLipAt` over `P_H`.
3. `supportTrimJet`: countable rational-ball conditional support trimming (`R25` Proof L128),
   upgrading a.e. Lipschitz jet control on a piece to **everywhere** Lipschitz jet control on the
   support-trimmed piece with zero conditional mass loss.
-/

namespace SmallParameterStandardMap.R27.Step4

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset Polynomial
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

/-! ## 1. Fiberwise local Lipschitz jet theorem on a dyadic cutoff piece (`R25` L101–127) -/

/-- On a fixed `h`-fiber `(ν₁, ν₂)`, almost every `r ∈ S_piece` satisfies the local Lipschitz jet
bound at some integer scale `n + 1` against `ν₁`-almost every `r' ∈ S_piece`. -/
theorem local_lipschitz_jet_on_piece
    {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R a₂ b₂ : ℝ} {q k : ℕ}
    (ν₁ : Measure (ℝ × α₁)) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure (ℝ × α₂)) [IsProbabilityMeasure ν₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    (ha₂_lo : -R ≤ a₂) (hab₂ : a₂ < b₂) (hb₂_hi : b₂ ≤ R)
    {p₁ : ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₂ : Measurable p₂)
    (hν₂_unif : ν₂.map Prod.fst = unifIooMeasure a₂ b₂)
    {M_l : ℕ → ℕ} {S_piece : Set (ℝ × α₁)}
    (hpiece : ∀ r ∈ S_piece,
      r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Icc (-R) R ∧ C₁.chartIdx r.2 = k ∧
      ∀ l : ℕ, ν₂ { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1))
    (hae_id : ∀ᵐ r ∂ν₁, ∀ᵐ b ∂ν₂,
      C₁.F_val r.2 b.1 + (polyOfCoeffs (p₁ r)).eval b.1 =
        C₂.F_val b.2 r.1 + (polyOfCoeffs (p₂ b)).eval r.1) :
    ∀ᵐ r ∂ν₁, r ∈ S_piece → ∃ n : ℕ,
      ν₁ { r' ∈ S_piece |
        ‖C₁.jet r'.2 - C₁.jet r.2‖ < 1 / ((n : ℝ) + 1) ∧
        ((n : ℝ) + 1) * |r'.1 - r.1| < ‖C₁.jet r'.2 - C₁.jet r.2‖ } = 0 := by
  have hR_pos : 0 < R := by linarith
  set r_k := C₁.r_chart k
  have hrk : 0 < r_k := C₁.r_chart_pos k
  have hIoo_sub : Ioo a₂ b₂ ⊆ Ioo (-R - r_k / 2) (R + r_k / 2) :=
    fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  have hIoo_sub_k : Ioo a₂ b₂ ⊆ Ioo (-R - r_k) (R + r_k) :=
    fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  filter_upwards [hae_id] with r hr_id hr_mem
  by_contra hnot_ex
  have hfreq : ∀ n : ℕ, ∃ r' ∈ S_piece,
      (‖C₁.jet r'.2 - C₁.jet r.2‖ < 1 / ((n : ℝ) + 1) ∧
        ((n : ℝ) + 1) * |r'.1 - r.1| < ‖C₁.jet r'.2 - C₁.jet r.2‖) ∧
      (∀ᵐ b ∂ν₂, C₁.F_val r'.2 b.1 + (polyOfCoeffs (p₁ r')).eval b.1 =
        C₂.F_val b.2 r'.1 + (polyOfCoeffs (p₂ b)).eval r'.1) := fun n => by
    have hn_ne : ν₁ { r' ∈ S_piece |
        ‖C₁.jet r'.2 - C₁.jet r.2‖ < 1 / ((n : ℝ) + 1) ∧
        ((n : ℝ) + 1) * |r'.1 - r.1| < ‖C₁.jet r'.2 - C₁.jet r.2‖ } ≠ 0 := fun h0 =>
      hnot_ex ⟨n, h0⟩
    have hnot_ae : ¬ ∀ᵐ r' ∂ν₁, r' ∉ { r' ∈ S_piece |
        ‖C₁.jet r'.2 - C₁.jet r.2‖ < 1 / ((n : ℝ) + 1) ∧
        ((n : ℝ) + 1) * |r'.1 - r.1| < ‖C₁.jet r'.2 - C₁.jet r.2‖ } := fun hae =>
      hn_ne (measure_mono_null (fun _ hx => show ¬ _ ∉ _ from fun hnx => hnx hx) (ae_iff.mp hae))
    push Not at hnot_ae
    obtain ⟨r', ⟨hr'_S, hr'_lt1, hr'_lt2⟩, hr'_id⟩ := (hnot_ae.and_eventually hae_id).exists
    exact ⟨r', hr'_S, ⟨hr'_lt1, hr'_lt2⟩, hr'_id⟩
  choose r_seq hr_seq_S hr_seq_ineq hr_seq_id using hfreq
  have hr_prop := hpiece r hr_mem
  obtain ⟨hu₀, hs₀_Icc, hk₀, hcut₀⟩ := hpiece r hr_mem
  have hseq_prop := fun n => hpiece (r_seq n) (hr_seq_S n)
  let ρ : ℕ → ℝ := fun n => ‖C₁.jet (r_seq n).2 - C₁.jet r.2‖
  have hρ_pos : ∀ n, 0 < ρ n := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (abs_nonneg _)) (hr_seq_ineq n).2
  obtain ⟨ψ, v_star, Ψ, c_star, hψ_mono, hρ_tend, hv_norm, hv_tend,
      hΨ_holo, hΨ_bd, hunif_Ψ, hunif_d1Ψ, hunif_d2Ψ, hc_tend, hsub_vol⟩ :=
    extract_tight_subseq_on_piece ν₂ C₁ C₂ ha₂_lo hab₂ hb₂_hi hp₂ hν₂_unif hr_prop hseq_prop
      hr_id hr_seq_id (fun n => (hr_seq_ineq n).1) (fun n => (hr_seq_ineq n).2)
  rcases deriv_Φ_sec_formulas hR_pos C₁ hu₀ hk₀ (u_seq := fun n => (r_seq n).2) (ρ := ρ)
      (fun n => ⟨(hseq_prop n).1, (hseq_prop n).2.2.1⟩) with ⟨hd1_sec, hd2_sec⟩
  have hunif_d1_raw : TendstoUniformlyOn
      (fun m w => ((ρ (ψ m) : ℂ))⁻¹ • (deriv (C₁.Φ_C (r_seq (ψ m)).2) w - deriv (C₁.Φ_C r.2) w))
      (deriv Ψ) atTop (complexBox R (r_k / 3)) :=
    hunif_d1Ψ.congr (Eventually.of_forall fun m w hw =>
      hd1_sec (ψ m) w (complexBox_subset_openComplexBox (by linarith) hw))
  let a_star : ℝ := v_star 0 / C₁.k_scale r.2
  have hk_ne : C₁.k_scale r.2 ≠ 0 := (C₁.k_scale_pos r.2 hu₀).ne'
  have ha_tend_all : Tendsto
      (fun m => (C₁.k_scale (r_seq (ψ m)).2 - C₁.k_scale r.2) / (C₁.k_scale r.2 * ρ (ψ m)))
      atTop (𝓝 a_star) := by
    refine (((tendsto_pi_nhds.mp hv_tend) 0).div_const (C₁.k_scale r.2)).congr fun m => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).1, (C₁.jet_eq _ hu₀).1]
    dsimp only [ρ]
    rw [inv_mul_eq_div, div_div, mul_comm (C₁.k_scale r.2)]
  -- Analyticity of `V` and `N` on `Ioo a₂ b₂`
  have hdΨ_holo : DifferentiableOn ℂ (deriv Ψ) (openComplexBox R (r_k / 2)) :=
    (hΨ_holo.analyticOnNhd (isOpen_openComplexBox R _)).deriv.differentiableOn
  have hΦ₀_holo : DifferentiableOn ℂ (C₁.Φ_C r.2) (openComplexBox R r_k) := by
    simpa [r_k, hk₀] using C₁.Φ_holo r.2 hu₀
  have hdΦ₀_holo : DifferentiableOn ℂ (deriv (C₁.Φ_C r.2)) (openComplexBox R r_k) :=
    (hΦ₀_holo.analyticOnNhd (isOpen_openComplexBox R _)).deriv.differentiableOn
  have hΨ_re_an : ∀ j : Fin 5, AnalyticOnNhd ℝ (fun t : ℝ => (Ψ (t : ℂ) j).re) (Ioo a₂ b₂) :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box (half_pos hrk)
      (differentiableOn_pi.mp hΨ_holo j)).1.mono hIoo_sub
  have hdΨ_re_an : ∀ j : Fin 5,
      AnalyticOnNhd ℝ (fun t : ℝ => (deriv Ψ (t : ℂ) j).re) (Ioo a₂ b₂) :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box (half_pos hrk)
      (differentiableOn_pi.mp hdΨ_holo j)).1.mono hIoo_sub
  have hΦ₀_re_an : ∀ j : Fin 5,
      AnalyticOnNhd ℝ (fun t : ℝ => (C₁.Φ_C r.2 (t : ℂ) j).re) (Ioo a₂ b₂) :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box hrk
      (differentiableOn_pi.mp hΦ₀_holo j)).1.mono hIoo_sub_k
  have hdΦ₀_re_an : ∀ j : Fin 5,
      AnalyticOnNhd ℝ (fun t : ℝ => (deriv (C₁.Φ_C r.2) (t : ℂ) j).re) (Ioo a₂ b₂) :=
    fun j => (analyticOnNhd_re_of_differentiableOn_box hrk
      (differentiableOn_pi.mp hdΦ₀_holo j)).1.mono hIoo_sub_k
  have hV_an : AnalyticOnNhd ℝ (fun t : ℝ => ((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re)) (Ioo a₂ b₂) :=
    analyticOnNhd_prodMk (hΨ_re_an 0) (hΨ_re_an 1)
  have hN_an : ∀ i j : Fin 2,
      AnalyticOnNhd ℝ (fun t => limitFrameMat C₁ r.2 Ψ c_star t i j) (Ioo a₂ b₂) := by
    have hD0_an := analyticOnNhd_prodMk (hΦ₀_re_an 2) (hΦ₀_re_an 3)
    have hY0_an := analyticOnNhd_prodMk (hdΦ₀_re_an 0) (hdΦ₀_re_an 1)
    have hH_an : AnalyticOnNhd ℝ
        (fun t : ℝ => - (polyOfCoeffs c_star).eval t - (Ψ (t : ℂ) 4).re) (Ioo a₂ b₂) :=
      fun t ht => ((analyticOnNhd_polyOfCoeffs c_star (Ioo a₂ b₂) t ht).neg).sub (hΨ_re_an 4 t ht)
    have hvD_an : AnalyticOnNhd ℝ
        (fun t : ℝ => ((Ψ (t : ℂ) 2).re, (Ψ (t : ℂ) 3).re) +
          (- (polyOfCoeffs c_star).eval t - (Ψ (t : ℂ) 4).re) •
            ((deriv (C₁.Φ_C r.2) (t : ℂ) 0).re, (deriv (C₁.Φ_C r.2) (t : ℂ) 1).re))
        (Ioo a₂ b₂) := by
      refine (analyticOnNhd_prodMk (fun t ht => (hΨ_re_an 2 t ht).add
          ((hH_an t ht).mul (hdΦ₀_re_an 0 t ht)))
        (fun t ht => (hΨ_re_an 3 t ht).add ((hH_an t ht).mul (hdΦ₀_re_an 1 t ht)))).congr
        isOpen_Ioo fun t _ => by ext <;> simp [smul_eq_mul]
    exact analyticOnNhd_matrixOfFrameR hD0_an hY0_an hvD_an
      (analyticOnNhd_prodMk (hdΨ_re_an 0) (hdΨ_re_an 1))
      fun t ht => C₁.frame_det_ne r.2 hu₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Measurability & convergence in Lebesgue volume of `f₁` and `f₂`
  let f₁ : ℝ → ℝ := fun t => if t ∈ Ioo a₂ b₂ then
    det2R (C₁.E_vec r.2 t) (matAppR (limitFrameMat C₁ r.2 Ψ c_star t) (C₁.E_vec r.2 t)) else 0
  let f₂ : ℝ → ℝ := fun t => if t ∈ Ioo a₂ b₂ then
    C₁.W_form r.2 t (((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re), a_star) else 0
  have hite_meas : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioo a₂ b₂) →
      Measurable (fun t => if t ∈ Ioo a₂ b₂ then g t else 0) := fun hg => by
    convert measurable_ite_of_continuousOn_open isOpen_Ioo hg using 1
    ext t; by_cases h : t ∈ Ioo a₂ b₂ <;> simp [h]
  have hf₁_meas : Measurable f₁ := by
    have hE0 : Measurable (fun t : ℝ => C₁.E_vec r.2 t) :=
      C₁.measurable_E_vec.comp (measurable_const.prodMk measurable_id)
    have hNij : ∀ i j : Fin 2,
        Measurable (fun t : ℝ => if t ∈ Ioo a₂ b₂ then limitFrameMat C₁ r.2 Ψ c_star t i j else 0) :=
      fun i j => hite_meas (hN_an i j).continuousOn
    have hf₁_eq : f₁ = fun t =>
        (C₁.E_vec r.2 t).1 *
          ((if t ∈ Ioo a₂ b₂ then limitFrameMat C₁ r.2 Ψ c_star t 1 0 else 0) * (C₁.E_vec r.2 t).1 +
            (if t ∈ Ioo a₂ b₂ then limitFrameMat C₁ r.2 Ψ c_star t 1 1 else 0) * (C₁.E_vec r.2 t).2) -
        (C₁.E_vec r.2 t).2 *
          ((if t ∈ Ioo a₂ b₂ then limitFrameMat C₁ r.2 Ψ c_star t 0 0 else 0) * (C₁.E_vec r.2 t).1 +
            (if t ∈ Ioo a₂ b₂ then limitFrameMat C₁ r.2 Ψ c_star t 0 1 else 0) * (C₁.E_vec r.2 t).2) := by
      ext t; by_cases ht : t ∈ Ioo a₂ b₂ <;> simp only [f₁, ht, ↓reduceIte, det2R, matAppR]; ring
    rw [hf₁_eq]
    exact (hE0.fst.mul (((hNij 1 0).mul hE0.fst).add ((hNij 1 1).mul hE0.snd))).sub
      (hE0.snd.mul (((hNij 0 0).mul hE0.fst).add ((hNij 0 1).mul hE0.snd)))
  have hf₂_meas : Measurable f₂ := by
    have hV_cut : Measurable (fun t : ℝ =>
        (if t ∈ Ioo a₂ b₂ then (Ψ (t : ℂ) 0).re else 0,
          if t ∈ Ioo a₂ b₂ then (Ψ (t : ℂ) 1).re else 0)) :=
      (hite_meas (hΨ_re_an 0).continuousOn).prodMk (hite_meas (hΨ_re_an 1).continuousOn)
    have ha_cut : Measurable (fun t : ℝ => if t ∈ Ioo a₂ b₂ then a_star else 0) :=
      hite_meas continuousOn_const
    have hf₂_eq : f₂ = fun t => C₁.W_form r.2 t
        ((if t ∈ Ioo a₂ b₂ then (Ψ (t : ℂ) 0).re else 0,
          if t ∈ Ioo a₂ b₂ then (Ψ (t : ℂ) 1).re else 0),
        if t ∈ Ioo a₂ b₂ then a_star else 0) := by
      ext t; by_cases ht : t ∈ Ioo a₂ b₂
      · simp only [f₂, ht, ↓reduceIte]
      · simp only [f₂, ht, ↓reduceIte]
        exact (C₁.W_form r.2 t).map_zero.symm
    rw [hf₂_eq]
    exact C₁.measurable_W_form_comp measurable_const measurable_id hV_cut ha_cut
  have hclose₁ := secant_det_close_to_frame_mat C₁ ha₂_lo hab₂ hb₂_hi hu₀ hk₀ hψ_mono
    (u_seq := fun m => (r_seq (ψ m)).2)
    (fun m => ⟨(hseq_prop (ψ m)).1, (hseq_prop (ψ m)).2.2.1⟩)
    (fun m => hρ_pos (ψ m)) hρ_tend hc_tend hΨ_bd hunif_Ψ hunif_d1_raw
    fun ε hε => by
      obtain ⟨_, C_lip, hC_nn, _, hvol⟩ := hsub_vol ε hε
      exact ⟨C_lip, hC_nn, hvol⟩
  have hclose₂ := secant_det_close_to_W_form ν₂ C₁ C₂ ha₂_lo hab₂ hb₂_hi hν₂_unif hu₀ hk₀ hcut₀
    (r_sub := fun m => r_seq (ψ m))
    (fun m => ⟨(hseq_prop (ψ m)).1, (hseq_prop (ψ m)).2.2.1, (hseq_prop (ψ m)).2.2.2⟩)
    (fun m => hρ_pos (ψ m)) hρ_tend hunif_Ψ ha_tend_all hf₂_meas
    (fun t ht => by simp only [f₂, ht, ↓reduceIte])
  have hnull_neq : volume { t ∈ Ioo a₂ b₂ | f₁ t ≠ f₂ t } = 0 :=
    ae_eq_on_Ioo_of_close_in_volume hclose₁ hclose₂
  -- Apply `C₁.rigidity_test` on `S_rig ⊆ Ioo a₂ b₂`
  let S_rig : Set ℝ := { t ∈ Ioo a₂ b₂ | (r.2, t) ∈ C₁.GoodEval ∧ f₁ t = f₂ t }
  have hS_meas : MeasurableSet S_rig :=
    measurableSet_Ioo.inter (((measurable_const.prodMk measurable_id) C₁.meas_goodEval).inter
      (measurableSet_eq_fun hf₁_meas hf₂_meas))
  have hS_vol : 0 < volume S_rig := by
    have hdiff_null : volume (Ioo a₂ b₂ \ S_rig) = 0 := by
      have hsub_d : Ioo a₂ b₂ \ S_rig ⊆
          { t : ℝ | t ∈ Icc (-R) R ∧ (r.2, t) ∉ C₁.GoodEval } ∪
          { t ∈ Ioo a₂ b₂ | f₁ t ≠ f₂ t } := fun t ⟨ht_Ioo, hnot_S⟩ => by
        by_cases he : (r.2, t) ∈ C₁.GoodEval
        · exact Or.inr ⟨ht_Ioo, fun hfeq => hnot_S ⟨ht_Ioo, he, hfeq⟩⟩
        · exact Or.inl ⟨⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩, he⟩
      have hge_null : volume { t : ℝ | t ∈ Icc (-R) R ∧ (r.2, t) ∉ C₁.GoodEval } = 0 := by
        refine measure_mono_null (fun t ht => ?_) (ae_iff.mp (C₁.ae_goodEval r.2 hu₀))
        exact fun h => ht.2 (h ht.1)
      exact measure_mono_null hsub_d (measure_union_null hge_null hnull_neq)
    have hIoo_pos : 0 < volume (Ioo a₂ b₂) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab₂)
    have hle : volume (Ioo a₂ b₂) ≤ volume S_rig := by
      calc volume (Ioo a₂ b₂)
          ≤ volume (S_rig ∪ (Ioo a₂ b₂ \ S_rig)) :=
            measure_mono fun t ht => if hs : t ∈ S_rig then Or.inl hs else Or.inr ⟨ht, hs⟩
        _ ≤ volume S_rig + volume (Ioo a₂ b₂ \ S_rig) := measure_union_le _ _
        _ = volume S_rig := by rw [hdiff_null, add_zero]
    exact lt_of_lt_of_le hIoo_pos hle
  rcases C₁.rigidity_test hu₀ hab₂ (by rw [hk₀]; exact hIoo_sub) hS_meas (fun _ h => h.1)
      (fun _ h => h.2.1) hS_vol
      (fun t => ((Ψ (t : ℂ) 0).re, (Ψ (t : ℂ) 1).re)) (limitFrameMat C₁ r.2 Ψ c_star) a_star
      hV_an hN_an (fun t ht => by
        have hfeq := ht.2.2
        simp only [f₁, f₂, ht.1, ↓reduceIte] at hfeq
        rw [C₁.E_vec_eq hu₀ ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩] at hfeq
        exact hfeq.symm) with ⟨hV_zero, ha_zero⟩
  have hjet0 := jet_zero_of_holo_limit_zero hR_pos hrk hab₂ hIoo_sub hΨ_holo hV_zero
  -- Compare `v_star` with the 2nd-order holomorphic jet at `0`
  have h0_Icc : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have h0_K2 : (0 : ℂ) ∈ complexBox R (r_k / 2) := by
    simpa using ofReal_mem_complexBox (half_pos hrk).le h0_Icc
  have h0_K3 : (0 : ℂ) ∈ complexBox R (r_k / 3) := by
    simpa using ofReal_mem_complexBox (r := r_k / 3) (by positivity) h0_Icc
  have ht0 := hunif_Ψ.tendsto_at h0_K2
  have ht1 := hunif_d1_raw.tendsto_at h0_K3
  have ht2 : Tendsto
      (fun m => ((ρ (ψ m) : ℂ))⁻¹ •
        (deriv (deriv (C₁.Φ_C (r_seq (ψ m)).2)) 0 - deriv (deriv (C₁.Φ_C r.2)) 0))
      atTop (𝓝 (deriv (deriv Ψ) 0)) :=
    (hunif_d2Ψ.tendsto_at h0_K3).congr fun m => hd2_sec (ψ m)
  have hv_coord : ∀ i : Fin 7, v_star i = 0 := by
    have hv_lim : ∀ (i : Fin 7) {c : ℂ} {F : ℕ → ℂ},
        Tendsto F atTop (𝓝 c) →
        (∀ m, (F m).re = (ρ (ψ m))⁻¹ * (C₁.jet (r_seq (ψ m)).2 i - C₁.jet r.2 i)) →
        c.re = 0 → v_star i = 0 := by
      intro i c F hF hFeq hc0
      refine (tendsto_nhds_unique ((tendsto_pi_nhds.mp hv_tend) i)
        (((Complex.reCLM.continuous.tendsto c).comp hF).congr'
          (Eventually.of_forall fun m => ?_))).trans hc0
      simp only [Function.comp_def, Complex.reCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact hFeq m
    have hv0 : v_star 0 = 0 := by
      have : v_star 0 = a_star * C₁.k_scale r.2 := by
        dsimp [a_star]; exact (div_mul_cancel₀ _ hk_ne).symm
      rw [this, ha_zero, zero_mul]
    have hv1 : v_star 1 = 0 := hv_lim 1 ((tendsto_pi_nhds.mp ht0) 0)
      (fun m => by
        rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).2.1, (C₁.jet_eq _ hu₀).2.1]; dsimp [ρ]; simp)
      (hjet0 0).1
    have hv2 : v_star 2 = 0 := hv_lim 2 ((tendsto_pi_nhds.mp ht0) 1)
      (fun m => by
        rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).2.2.1, (C₁.jet_eq _ hu₀).2.2.1]; dsimp [ρ]; simp)
      (hjet0 1).1
    have hv3 : v_star 3 = 0 := hv_lim 3 ((tendsto_pi_nhds.mp ht1) 0)
      (fun m => by
        rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).2.2.2.1, (C₁.jet_eq _ hu₀).2.2.2.1]; simp)
      (hjet0 0).2.1
    have hv4 : v_star 4 = 0 := hv_lim 4 ((tendsto_pi_nhds.mp ht1) 1)
      (fun m => by
        rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).2.2.2.2.1, (C₁.jet_eq _ hu₀).2.2.2.2.1]; simp)
      (hjet0 1).2.1
    have hv5 : v_star 5 = 0 := hv_lim 5 ((tendsto_pi_nhds.mp ht2) 0)
      (fun m => by
        rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).2.2.2.2.2.1, (C₁.jet_eq _ hu₀).2.2.2.2.2.1]; simp)
      (hjet0 0).2.2
    have hv6 : v_star 6 = 0 := hv_lim 6 ((tendsto_pi_nhds.mp ht2) 1)
      (fun m => by
        rw [(C₁.jet_eq _ (hseq_prop (ψ m)).1).2.2.2.2.2.2, (C₁.jet_eq _ hu₀).2.2.2.2.2.2]; simp)
      (hjet0 1).2.2
    intro i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
    · exact hv6
  have hv_eq_zero : v_star = 0 := funext hv_coord
  rw [hv_eq_zero, norm_zero] at hv_norm
  exact zero_ne_one hv_norm

/-! ## 2. Fubini section splitting and fiberwise `LocalLipAt` over `P_H` -/

/-- Splits a product-measure polynomial value identity on `(κ₁ h).prod (κ₂ h)` into both iterated
almost-everywhere statements (`∀ᵐ r, ∀ᵐ b` and `∀ᵐ b, ∀ᵐ r`). -/
lemma ae_prod_swap_poly_id
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q : ℕ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {p₁ : H → ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : H → ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₁ : ∀ h, Measurable (p₁ h)) (hp₂ : ∀ h, Measurable (p₂ h)) {h : H}
    (hprod : ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)),
      C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
        C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1) :
    (∀ᵐ r ∂(κ₁ h), ∀ᵐ b ∂(κ₂ h),
      C₁.F_val r.2 b.1 + (polyOfCoeffs (p₁ h r)).eval b.1 =
        C₂.F_val b.2 r.1 + (polyOfCoeffs (p₂ h b)).eval r.1) ∧
    (∀ᵐ b ∂(κ₂ h), ∀ᵐ r ∂(κ₁ h),
      C₁.F_val r.2 b.1 + (polyOfCoeffs (p₁ h r)).eval b.1 =
        C₂.F_val b.2 r.1 + (polyOfCoeffs (p₂ h b)).eval r.1) := by
  let IdSet : Set ((ℝ × α₁) × (ℝ × α₂)) :=
    { rb | C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
      C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1 }
  have hId_meas : MeasurableSet IdSet := by
    have hL : Measurable (fun rb : (ℝ × α₁) × (ℝ × α₂) =>
        C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1) :=
      (C₁.measurable_F_val.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).add
        (measurable_eval_polyOfCoeffs ((hp₁ h).comp measurable_fst)
          (measurable_fst.comp measurable_snd))
    have hR : Measurable (fun rb : (ℝ × α₁) × (ℝ × α₂) =>
        C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1) :=
      (C₂.measurable_F_val.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))).add
        (measurable_eval_polyOfCoeffs ((hp₂ h).comp measurable_snd)
          (measurable_fst.comp measurable_fst))
    exact measurableSet_eq_fun hL hR
  have hnull : ((κ₁ h).prod (κ₂ h)) IdSetᶜ = 0 := ae_iff.mp hprod
  refine ⟨?_, ?_⟩
  · have h1 := hnull
    rw [Measure.prod_apply hId_meas.compl,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hId_meas.compl)] at h1
    change ∀ᵐ r ∂(κ₁ h), (κ₂ h) (Prod.mk r ⁻¹' IdSetᶜ) = 0 at h1
    filter_upwards [h1] with r hr; exact ae_iff.mpr hr
  · have h2 := hnull
    rw [Measure.prod_apply_symm hId_meas.compl,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hId_meas.compl)] at h2
    change ∀ᵐ b ∂(κ₂ h), (κ₁ h) ((fun r => (r, b)) ⁻¹' IdSetᶜ) = 0 at h2
    filter_upwards [h2] with b hb; exact ae_iff.mpr hb

/-- Applies `local_lipschitz_jet_on_piece` fiberwise over `P_H` to obtain `LocalLipAt` scales on
any dyadic cutoff-chart piece `P_piece`. -/
theorem ae_exists_localLipAt_on_piece
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} {q k : ℕ}
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂)
    {a₂ b₂ : H → ℝ}
    {p₁ : H → ℝ × α₁ → Fin (q + 1) → ℝ} {p₂ : H → ℝ × α₂ → Fin (q + 1) → ℝ}
    (hp₁ : ∀ h, Measurable (p₁ h)) (hp₂ : ∀ h, Measurable (p₂ h))
    (hiv₂ : ∀ᵐ h ∂P_H, -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h))
    (hid : ∀ᵐ h ∂P_H, ∀ᵐ rb ∂((κ₁ h).prod (κ₂ h)),
      C₁.F_val rb.1.2 rb.2.1 + (polyOfCoeffs (p₁ h rb.1)).eval rb.2.1 =
        C₂.F_val rb.2.2 rb.1.1 + (polyOfCoeffs (p₂ h rb.2)).eval rb.1.1)
    {M_l : ℕ → ℕ} {P_piece : Set (H × (ℝ × α₁))}
    (hpiece : ∀ h r, (h, r) ∈ P_piece →
      r.2 ∈ C₁.GoodMark ∧ r.1 ∈ Icc (-R) R ∧ C₁.chartIdx r.2 = k ∧
      ∀ l : ℕ, κ₂ h { b | (r, b) ∉ GoodPairCut C₁ C₂ (M_l l) } ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1)) :
    ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), (h, r) ∈ P_piece →
      ∃ n : ℕ, (h, r) ∈ LocalLipAt κ₁ C₁ P_piece n := by
  filter_upwards [hiv₂, hid] with h ⟨ha₂_lo, hab₂, hb₂_hi, hκ₂_unif⟩ hid_h
  have hae_rb := (ae_prod_swap_poly_id κ₁ κ₂ C₁ C₂ hp₁ hp₂ hid_h).1
  filter_upwards [local_lipschitz_jet_on_piece (κ₁ h) (κ₂ h) C₁ C₂ ha₂_lo hab₂ hb₂_hi (hp₂ h)
    hκ₂_unif (S_piece := { r | (h, r) ∈ P_piece }) (fun r hr => hpiece h r hr) hae_rb] with r hr hmem
  obtain ⟨n, hn⟩ := hr hmem
  exact ⟨n, hmem, hn⟩

/-! ## 3. Countable rational-ball conditional support trimming (`R25` Proof L128) -/

/-- Rational open box of radius `1 / (k_r + 1)` in `(position, jet)` space `ℝ × (Fin 7 → ℝ)`. -/
def ratJetBall {α₁ : Type*} [MeasurableSpace α₁] {R : ℝ}
    (C₁ : R25ChartSystem R α₁) (q_s : ℚ) (q_v : Fin 7 → ℚ) (k_r : ℕ) : Set (ℝ × α₁) :=
  { r | |r.1 - (q_s : ℝ)| < 1 / ((k_r : ℝ) + 1) ∧
    ‖C₁.jet r.2 - (fun i => (q_v i : ℝ))‖ < 1 / ((k_r : ℝ) + 1) }

lemma measurableSet_ratJetBall {α₁ : Type*} [MeasurableSpace α₁] {R : ℝ}
    (C₁ : R25ChartSystem R α₁) (q_s : ℚ) (q_v : Fin 7 → ℚ) (k_r : ℕ) :
    MeasurableSet (ratJetBall C₁ q_s q_v k_r) :=
  (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub measurable_const))
    measurable_const).inter
  (measurableSet_lt (continuous_norm.measurable.comp
    ((C₁.meas_jet.comp measurable_snd).sub measurable_const)) measurable_const)

/-- Trims `Raw : Set (H × (ℝ × α₁))` to points `(h, r)` in the conditional `(position, jet)`
support of `(κ₁ h)` restricted to `Raw_h`, tested over all countable rational balls. -/
def supportTrimJet {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) (C₁ : R25ChartSystem R α₁)
    (Raw : Set (H × (ℝ × α₁))) : Set (H × (ℝ × α₁)) :=
  { hr | hr ∈ Raw ∧ ∀ (q_s : ℚ) (q_v : Fin 7 → ℚ) (k_r : ℕ),
    hr.2 ∈ ratJetBall C₁ q_s q_v k_r →
    0 < κ₁ hr.1 { r' | (hr.1, r') ∈ Raw ∧ r' ∈ ratJetBall C₁ q_s q_v k_r } }

lemma supportTrimJet_subset {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) (C₁ : R25ChartSystem R α₁) (Raw : Set (H × (ℝ × α₁))) :
    supportTrimJet κ₁ C₁ Raw ⊆ Raw := fun _ h => h.1

lemma measurableSet_supportTrimJet {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁] (C₁ : R25ChartSystem R α₁)
    {Raw : Set (H × (ℝ × α₁))} (hRaw : MeasurableSet Raw) :
    MeasurableSet (supportTrimJet κ₁ C₁ Raw) := by
  let Idx := ℚ × (Fin 7 → ℚ) × ℕ
  have heq : supportTrimJet κ₁ C₁ Raw = Raw ∩ ⋂ idx : Idx,
      ((Prod.snd ⁻¹' ratJetBall C₁ idx.1 idx.2.1 idx.2.2)ᶜ ∪
        { hr : H × (ℝ × α₁) |
          0 < κ₁ hr.1 (Prod.mk hr.1 ⁻¹'
            (Raw ∩ (Set.univ ×ˢ ratJetBall C₁ idx.1 idx.2.1 idx.2.2))) }) := by
    ext ⟨h, r⟩
    have hset_eq : ∀ q_s q_v k_r,
        Prod.mk h ⁻¹' (Raw ∩ Set.univ ×ˢ ratJetBall C₁ q_s q_v k_r) =
          { r' | (h, r') ∈ Raw ∧ r' ∈ ratJetBall C₁ q_s q_v k_r } :=
      fun _ _ _ => by ext; simp
    simp only [supportTrimJet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_preimage]
    refine and_congr_right fun _ =>
      ⟨fun hall ⟨q_s, q_v, k_r⟩ => ?_, fun hall q_s q_v k_r hr_ball => ?_⟩
    · by_cases hb : r ∈ ratJetBall C₁ q_s q_v k_r
      · refine Or.inr ?_; change 0 < κ₁ h _; rw [hset_eq]; exact hall q_s q_v k_r hb
      · exact Or.inl hb
    · rcases hall (q_s, q_v, k_r) with hnb | hpos
      · exact False.elim (hnb hr_ball)
      · change 0 < κ₁ h _ at hpos; rwa [hset_eq] at hpos
  rw [heq]
  refine hRaw.inter (MeasurableSet.iInter fun idx => ?_)
  have hB := measurableSet_ratJetBall C₁ idx.1 idx.2.1 idx.2.2
  have hE : MeasurableSet (Raw ∩ (Set.univ ×ˢ ratJetBall C₁ idx.1 idx.2.1 idx.2.2)) :=
    hRaw.inter (MeasurableSet.univ.prod hB)
  exact (measurable_snd hB).compl.union
    (measurableSet_lt measurable_const ((Kernel.measurable_kernel_prodMk_left hE).comp measurable_fst))

/-- Conditional support trimming discards zero `(κ₁ h)`-measure on every fiber `h : H`. -/
lemma measure_diff_supportTrimJet_eq_zero
    {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) (C₁ : R25ChartSystem R α₁)
    (Raw : Set (H × (ℝ × α₁))) (h : H) :
    κ₁ h { r | (h, r) ∈ Raw ∧ (h, r) ∉ supportTrimJet κ₁ C₁ Raw } = 0 := by
  let Idx := ℚ × (Fin 7 → ℚ) × ℕ
  let Cell : Idx → Set (ℝ × α₁) := fun idx =>
    { r' | (h, r') ∈ Raw ∧ r' ∈ ratJetBall C₁ idx.1 idx.2.1 idx.2.2 }
  have hcov : { r | (h, r) ∈ Raw ∧ (h, r) ∉ supportTrimJet κ₁ C₁ Raw } ⊆
      ⋃ (idx : Idx) (_ : κ₁ h (Cell idx) = 0), Cell idx := by
    intro r ⟨hr_raw, hr_not⟩
    have hnot_all : ¬ ∀ (q_s : ℚ) (q_v : Fin 7 → ℚ) (k_r : ℕ),
        r ∈ ratJetBall C₁ q_s q_v k_r → 0 < κ₁ h (Cell (q_s, q_v, k_r)) :=
      fun hall => hr_not ⟨hr_raw, hall⟩
    push Not at hnot_all
    rcases hnot_all with ⟨q_s, q_v, k_r, hr_ball, hle0⟩
    exact Set.mem_iUnion.mpr ⟨(q_s, q_v, k_r),
      Set.mem_iUnion.mpr ⟨nonpos_iff_eq_zero.mp hle0, hr_raw, hr_ball⟩⟩
  exact measure_mono_null hcov
    (measure_iUnion_null fun idx => measure_iUnion_null fun h0 => h0)

/-- If every `(h, r) ∈ Raw` satisfies the Lipschitz jet bound with constant `K ≥ 0` against
`(κ₁ h)`-a.e. `r'` in `Raw`, then on `supportTrimJet κ₁ C₁ Raw` the Lipschitz jet bound holds
**everywhere** (for all pairs `(h, r), (h, r') ∈ supportTrimJet κ₁ C₁ Raw`). -/
theorem lipschitz_on_supportTrimJet
    {H α₁ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] {R K : ℝ}
    (κ₁ : Kernel H (ℝ × α₁)) (C₁ : R25ChartSystem R α₁)
    {Raw : Set (H × (ℝ × α₁))} (hK : 0 ≤ K)
    (hae_lip : ∀ h r, (h, r) ∈ Raw →
      κ₁ h { r' | (h, r') ∈ Raw ∧ K * |r'.1 - r.1| < ‖C₁.jet r'.2 - C₁.jet r.2‖ } = 0)
    {h : H} {r r' : ℝ × α₁}
    (hr : (h, r) ∈ supportTrimJet κ₁ C₁ Raw)
    (hr' : (h, r') ∈ supportTrimJet κ₁ C₁ Raw) :
    ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤ K * |r'.1 - r.1| := by
  by_contra hnot_le
  have hlt : K * |r'.1 - r.1| < ‖C₁.jet r'.2 - C₁.jet r.2‖ := lt_of_not_ge hnot_le
  let gap : ℝ := ‖C₁.jet r'.2 - C₁.jet r.2‖ - K * |r'.1 - r.1|
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  let δ : ℝ := gap / (2 * (K + 1))
  have h2K1_pos : 0 < 2 * (K + 1) := by linarith
  have hδ_pos : 0 < δ := div_pos hgap_pos h2K1_pos
  obtain ⟨k_r, hkr⟩ := exists_nat_gt (1 / δ)
  let rad : ℝ := 1 / ((k_r : ℝ) + 1)
  have hrad_pos : 0 < rad := by dsimp [rad]; positivity
  have hrad_lt : rad < δ := by
    dsimp [rad]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / δ < (k_r : ℝ) + 1 := lt_trans hkr (by linarith)
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  obtain ⟨q_s, hqs_lo, hqs_hi⟩ := exists_rat_btwn (by linarith : r'.1 - rad < r'.1)
  have hqs_abs : |r'.1 - (q_s : ℝ)| < rad := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hex_qv : ∀ i : Fin 7, ∃ q : ℚ, |C₁.jet r'.2 i - (q : ℝ)| < rad := fun i => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (by linarith : C₁.jet r'.2 i - rad < C₁.jet r'.2 i)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q_v hqv using hex_qv
  have hqv_norm : ‖C₁.jet r'.2 - (fun i => (q_v i : ℝ))‖ < rad :=
    (pi_norm_lt_iff hrad_pos).mpr fun i => by simpa [Real.norm_eq_abs] using hqv i
  have hr'_ball : r' ∈ ratJetBall C₁ q_s q_v k_r := ⟨hqs_abs, hqv_norm⟩
  have hpos_mass : 0 < κ₁ h { r'' | (h, r'') ∈ Raw ∧ r'' ∈ ratJetBall C₁ q_s q_v k_r } :=
    hr'.2 q_s q_v k_r hr'_ball
  have hsub_viol : { r'' | (h, r'') ∈ Raw ∧ r'' ∈ ratJetBall C₁ q_s q_v k_r } ⊆
      { r'' | (h, r'') ∈ Raw ∧ K * |r''.1 - r.1| < ‖C₁.jet r''.2 - C₁.jet r.2‖ } := by
    intro r'' ⟨hr''_raw, hqs'', hqv''⟩
    refine ⟨hr''_raw, ?_⟩
    have hs_diff : |r''.1 - r'.1| < 2 * δ := by
      calc |r''.1 - r'.1|
          = |(r''.1 - (q_s : ℝ)) - (r'.1 - (q_s : ℝ))| := by ring_nf
        _ ≤ |r''.1 - (q_s : ℝ)| + |r'.1 - (q_s : ℝ)| := abs_sub _ _
        _ < rad + rad := add_lt_add hqs'' hqs_abs
        _ < δ + δ := add_lt_add hrad_lt hrad_lt
        _ = 2 * δ := by ring
    have hv_diff : ‖C₁.jet r''.2 - C₁.jet r'.2‖ < 2 * δ := by
      calc ‖C₁.jet r''.2 - C₁.jet r'.2‖
          = ‖(C₁.jet r''.2 - (fun i => (q_v i : ℝ))) -
              (C₁.jet r'.2 - (fun i => (q_v i : ℝ)))‖ := by congr 1; ext i; simp
        _ ≤ ‖C₁.jet r''.2 - (fun i => (q_v i : ℝ))‖ +
              ‖C₁.jet r'.2 - (fun i => (q_v i : ℝ))‖ := norm_sub_le _ _
        _ < rad + rad := add_lt_add hqv'' hqv_norm
        _ < δ + δ := add_lt_add hrad_lt hrad_lt
        _ = 2 * δ := by ring
    have hs_tri : K * |r''.1 - r.1| ≤ K * |r'.1 - r.1| + K * (2 * δ) := by
      have h1 : |r''.1 - r.1| ≤ |r'.1 - r.1| + |r''.1 - r'.1| := by
        calc |r''.1 - r.1| = |(r'.1 - r.1) + (r''.1 - r'.1)| := by ring_nf
          _ ≤ |r'.1 - r.1| + |r''.1 - r'.1| := abs_add_le _ _
      calc K * |r''.1 - r.1|
          ≤ K * (|r'.1 - r.1| + |r''.1 - r'.1|) := mul_le_mul_of_nonneg_left h1 hK
        _ ≤ K * (|r'.1 - r.1| + 2 * δ) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hs_diff.le) hK
        _ = K * |r'.1 - r.1| + K * (2 * δ) := by ring
    have hv_tri : ‖C₁.jet r'.2 - C₁.jet r.2‖ ≤
        ‖C₁.jet r''.2 - C₁.jet r.2‖ + ‖C₁.jet r''.2 - C₁.jet r'.2‖ := by
      calc ‖C₁.jet r'.2 - C₁.jet r.2‖
          = ‖(C₁.jet r''.2 - C₁.jet r.2) - (C₁.jet r''.2 - C₁.jet r'.2)‖ := by
              congr 1; ext i; simp
        _ ≤ ‖C₁.jet r''.2 - C₁.jet r.2‖ + ‖C₁.jet r''.2 - C₁.jet r'.2‖ := norm_sub_le _ _
    have hgap_eq : (K + 1) * (2 * δ) = gap := by
      dsimp [δ]; have : 2 * (K + 1) ≠ 0 := h2K1_pos.ne'; field_simp
    linarith
  have hzero := measure_mono_null hsub_viol (hae_lip h r hr.1)
  exact lt_irrefl 0 (hpos_mass.trans_eq hzero)

end SmallParameterStandardMap.R27.Step4
