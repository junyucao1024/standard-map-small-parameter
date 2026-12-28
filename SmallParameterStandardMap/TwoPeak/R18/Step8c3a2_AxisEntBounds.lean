module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c3a1_AxisAvg

@[expose] public section

/-!
# `R18` Step 8c3a2: Monotone Tail, Tag-Excess & Peak Entropy Bills (`R14` L66–103)

Proves the key entropy deficiency estimates of `R14` (`213be80ddf508f7d`, L66–103):
1. `axisEnt_monotone_tail_le`: `g₂ ≤ g₁` and `n₁ ≤ n₂` imply
   `axisEnt lam n₁ g₁ - axisEnt lam n₂ g₂ ≤ ∫ (g₁ - g₂) ∂lam`.
2. `axisEnt_tag_excess_le`: tag-sum bill
   `∑_{θ ∈ Θ} (axisEnt lam c (g θ) - axisEnt lam a (g θ)) ≤ (axisEnt lam c f - axisEnt lam a f) + M (1 + log N_D + log (F / M))`.
3. `axisEnt_lowerPeak_sum_le`: lower-peak (`Q`) sum bound `≤ m_D log N_D + m_D log D + C / (e D)`.
4. `axisEnt_mod2000_envelope_le`: mod-2000 decreasing-envelope telescoping bound
   `≤ 2000 * ((8 C / D) (1 + log D) + C / (e D))`.
5. `axisEnt_higherPeak_sum_le`: complete higher-peak (`P`) tag + depth sum bound
   `≤ 2000 * ((8 C / D) (1 + log D) + C / (e D)) + M_tot (1 + log N_D) + 8 C / (e D)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **Monotone tail increment (`R14` L88–91)**:
for `0 ≤ g₂ ≤ g₁ ≤ 1` and `n₁ ≤ n₂`, `axisEnt λ n₁ g₁ - axisEnt λ n₂ g₂ ≤ ∫ g₁ dλ - ∫ g₂ dλ`. -/
lemma axisEnt_monotone_tail_le {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁0 : ∀ p, 0 ≤ g₁ p) (hg₁1 : ∀ p, g₁ p ≤ 1)
    (hg₂0 : ∀ p, 0 ≤ g₂ p) (hg₂1 : ∀ p, g₂ p ≤ 1)
    (hle : ∀ p, g₂ p ≤ g₁ p) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    axisEnt lam n₁ g₁ - axisEnt lam n₂ g₂ ≤ ∫ p, g₁ p ∂lam - ∫ p, g₂ p ∂lam := by
  intro lam
  have hmono := axisEnt_mono (Y_lo := Y_lo) (Y_hi := Y_hi) (W_lo := W_lo) (W_hi := W_hi) hc hn hg₁ hg₁0 hg₁1
  have havg1_m := measurable_axisAvg (n := n₂) hg₁
  have havg2_m := measurable_axisAvg (n := n₂) hg₂
  have hint1 : Integrable (fun p => axisAvg n₂ g₁ p * Real.log (axisAvg n₂ g₁ p)) lam :=
    Integrable.of_bound (havg1_m.mul (Real.measurable_log.comp havg1_m)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (axisAvg_bounds hg₁ hg₁0 hg₁1 p).1 (axisAvg_bounds hg₁ hg₁0 hg₁1 p).2)
  have hint2 : Integrable (fun p => axisAvg n₂ g₂ p * Real.log (axisAvg n₂ g₂ p)) lam :=
    Integrable.of_bound (havg2_m.mul (Real.measurable_log.comp havg2_m)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (axisAvg_bounds hg₂ hg₂0 hg₂1 p).1 (axisAvg_bounds hg₂ hg₂0 hg₂1 p).2)
  have hiA1 : Integrable (axisAvg n₂ g₁) lam :=
    Integrable.of_bound havg1_m.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (axisAvg_bounds hg₁ hg₁0 hg₁1 p).1]; exact (axisAvg_bounds hg₁ hg₁0 hg₁1 p).2)
  have hiA2 : Integrable (axisAvg n₂ g₂) lam :=
    Integrable.of_bound havg2_m.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (axisAvg_bounds hg₂ hg₂0 hg₂1 p).1]; exact (axisAvg_bounds hg₂ hg₂0 hg₂1 p).2)
  have hdiff : axisEnt lam n₂ g₁ - axisEnt lam n₂ g₂ ≤ ∫ p, g₁ p ∂lam - ∫ p, g₂ p ∂lam := by
    unfold axisEnt
    rw [← integral_sub hint1 hint2, ← integral_axisAvg_eq hc n₂ hg₁ hg₁0 hg₁1,
      ← integral_axisAvg_eq hc n₂ hg₂ hg₂0 hg₂1, ← integral_sub hiA1 hiA2]
    exact integral_mono (hint1.sub hint2) (hiA1.sub hiA2) fun p =>
      monotone_slog_increment_le (axisAvg_bounds hg₂ hg₂0 hg₂1 p).1
        (axisAvg_mono hg₂ hg₁ hg₂0 hg₂1 hg₁0 hg₁1 hle p) (axisAvg_bounds hg₁ hg₁0 hg₁1 p).2
  linarith

/-- **Tag-excess bill (`R14` L93–98)**:
for tag densities `g θ ≥ 0` (`θ ∈ Θ`, `Θ.card ≤ N_D`) with `∑_{θ ∈ Θ} g θ ≤ f ≤ 1`,
`F = ∫ f dλ`, `M = ∑_{θ ∈ Θ} ∫ g θ dλ > 0`, and `a ≤ c`,
`∑_{θ ∈ Θ} (axisEnt λ c (g θ) - axisEnt λ a (g θ)) ≤ (axisEnt λ c f - axisEnt λ a f) + M (1 + log N_D + log (F / M))`. -/
lemma axisEnt_tag_excess_le {α : Type*} [DecidableEq α]
    {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    (Θ : Finset α) {N_D : ℕ} (hcard : Θ.card ≤ N_D) {a c : ℕ} (hac : a ≤ c)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p) (hf1 : ∀ p, f p ≤ 1)
    {g : α → ℝ × ℝ → ℝ} (hg : ∀ θ ∈ Θ, Measurable (g θ)) (hg0 : ∀ θ ∈ Θ, ∀ p, 0 ≤ g θ p)
    (hsum_le : ∀ p, ∑ θ ∈ Θ, g θ p ≤ f p)
    (hM_pos : 0 < ∑ θ ∈ Θ, ∫ p, g θ p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens)) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    let F := ∫ p, f p ∂lam
    let M := ∑ θ ∈ Θ, ∫ p, g θ p ∂lam
    ∑ θ ∈ Θ, (axisEnt lam c (g θ) - axisEnt lam a (g θ)) ≤
      (axisEnt lam c f - axisEnt lam a f) +
        M * (1 + Real.log (N_D : ℝ) + Real.log (F / M)) := by
  intro lam F M
  have hg1 : ∀ θ ∈ Θ, ∀ p, g θ p ≤ 1 := fun θ hθ p =>
    (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans ((hsum_le p).trans (hf1 p))
  let u : ℝ × ℝ → ℝ := fun p => f p - ∑ θ ∈ Θ, g θ p
  have hu_m : Measurable u := hf.sub (Finset.measurable_sum Θ hg)
  have hu0 : ∀ p, 0 ≤ u p := fun p => sub_nonneg.mpr (hsum_le p)
  have hu1 : ∀ p, u p ≤ 1 := fun p =>
    (sub_le_self (f p) (Finset.sum_nonneg fun θ hθ => hg0 θ hθ p)).trans (hf1 p)
  have havg_add : ∀ (n : ℕ) (p : ℝ × ℝ),
      axisAvg n u p + ∑ θ ∈ Θ, axisAvg n (g θ) p = axisAvg n f p := fun n p => by
    have _hF : IsFiniteMeasure (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
      ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
    have hint_g : ∀ θ ∈ Θ, Integrable (fun t => g θ (t, p.2)) (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
      fun θ hθ => Integrable.of_bound ((hg θ hθ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 θ hθ _)]; exact hg1 θ hθ _)
    have hint_u : Integrable (fun t => u (t, p.2)) (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
      Integrable.of_bound (hu_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hu0 _)]; exact hu1 _)
    unfold axisAvg
    rw [← Finset.mul_sum, ← mul_add, ← integral_finsetSum _ hint_g,
      ← integral_add hint_u (integrable_finsetSum _ hint_g)]
    congr 2; ext t; dsimp only [u]; ring
  have hc_le : axisEnt lam c u + ∑ θ ∈ Θ, axisEnt lam c (g θ) ≤ axisEnt lam c f := by
    have hint_E : ∀ {h : ℝ × ℝ → ℝ}, Measurable h → (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) →
        Integrable (fun p => axisAvg c h p * Real.log (axisAvg c h p)) lam := fun hh h0 h1 =>
      Integrable.of_bound ((measurable_axisAvg (n := c) hh).mul (Real.measurable_log.comp (measurable_axisAvg (n := c) hh))).aestronglyMeasurable 1
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (axisAvg_bounds (n := c) hh h0 h1 p).1 (axisAvg_bounds (n := c) hh h0 h1 p).2)
    unfold axisEnt
    rw [← integral_finsetSum _ fun θ hθ => hint_E (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ),
      ← integral_add (hint_E hu_m hu0 hu1) (integrable_finsetSum _ fun θ hθ => hint_E (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ))]
    refine integral_mono ((hint_E hu_m hu0 hu1).add (integrable_finsetSum _ fun θ hθ => hint_E (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ)))
      (hint_E hf hf0 hf1) fun p => ?_
    have hpt_le : ∀ {x S : ℝ}, 0 ≤ x → x ≤ S → x * Real.log x ≤ x * Real.log S := fun {x S} hx0 hxS => by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hxS) hx0
    have hS := havg_add c p
    have hu_leS : axisAvg c u p ≤ axisAvg c f p := by
      have hnn : 0 ≤ ∑ θ ∈ Θ, axisAvg c (g θ) p :=
        Finset.sum_nonneg fun θ hθ => (axisAvg_bounds (n := c) (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ) p).1
      linarith
    have hg_leS : ∀ θ ∈ Θ, axisAvg c (g θ) p ≤ axisAvg c f p := fun θ hθ => by
      have h1 : axisAvg c (g θ) p ≤ ∑ θ' ∈ Θ, axisAvg c (g θ') p :=
        Finset.single_le_sum (f := fun θ' => axisAvg c (g θ') p)
          (fun θ' hθ' => (axisAvg_bounds (n := c) (hg θ' hθ') (hg0 θ' hθ') (hg1 θ' hθ') p).1) hθ
      have h2 := (axisAvg_bounds (n := c) hu_m hu0 hu1 p).1
      linarith
    calc axisAvg c u p * Real.log (axisAvg c u p) + ∑ θ ∈ Θ, axisAvg c (g θ) p * Real.log (axisAvg c (g θ) p)
        ≤ axisAvg c u p * Real.log (axisAvg c f p) + ∑ θ ∈ Θ, axisAvg c (g θ) p * Real.log (axisAvg c f p) :=
          add_le_add (hpt_le (axisAvg_bounds (n := c) hu_m hu0 hu1 p).1 hu_leS)
            (Finset.sum_le_sum fun θ hθ => hpt_le (axisAvg_bounds (n := c) (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ) p).1 (hg_leS θ hθ))
      _ = (axisAvg c u p + ∑ θ ∈ Θ, axisAvg c (g θ) p) * Real.log (axisAvg c f p) := by rw [← Finset.sum_mul, add_mul]
      _ = axisAvg c f p * Real.log (axisAvg c f p) := by rw [hS]
  have hF_ge_M : M ≤ F := by
    have hint_g : ∀ θ ∈ Θ, Integrable (g θ) lam := fun θ hθ =>
      Integrable.of_bound (hg θ hθ).aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 θ hθ p)]; exact hg1 θ hθ p)
    have hint_f : Integrable f lam :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 p)]; exact hf1 p)
    dsimp only [M, F]; rw [← integral_finsetSum _ hint_g]
    exact integral_mono (integrable_finsetSum _ hint_g) hint_f hsum_le
  have hF_pos : 0 < F := lt_of_lt_of_le hM_pos hF_ge_M
  have hlogsum : ∀ {h : ℝ × ℝ → ℝ} (hh : Measurable h) (hh0 : ∀ p, 0 ≤ h p) (hh1 : ∀ p, h p ≤ 1)
      (_hle : ∀ p, h p ≤ f p),
      ∫ p, axisAvg a h p * Real.log (axisAvg a f p) ∂lam - axisEnt lam a h ≤
        (∫ p, h p ∂lam) * Real.log (F / ∫ p, h p ∂lam) := fun {h} hh hh0 hh1 hle => by
    set H := ∫ p, h p ∂lam
    have hH_nn : 0 ≤ H := integral_nonneg hh0
    have hH_eq : ∫ p, axisAvg a h p ∂lam = H := integral_axisAvg_eq hc a hh hh0 hh1
    have hF_eq : ∫ p, axisAvg a f p ∂lam = F := integral_axisAvg_eq hc a hf hf0 hf1
    have hAh_le_Af : ∀ p, axisAvg a h p ≤ axisAvg a f p := axisAvg_mono hh hf hh0 hh1 hf0 hf1 hle
    have hint_Eh : Integrable (fun p => axisAvg a h p * Real.log (axisAvg a h p)) lam :=
      Integrable.of_bound ((measurable_axisAvg (n := a) hh).mul (Real.measurable_log.comp (measurable_axisAvg (n := a) hh))).aestronglyMeasurable 1
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (axisAvg_bounds (n := a) hh hh0 hh1 p).1 (axisAvg_bounds (n := a) hh hh0 hh1 p).2)
    have hint_hlogf : Integrable (fun p => axisAvg a h p * Real.log (axisAvg a f p)) lam := by
      refine Integrable.of_bound ((measurable_axisAvg (n := a) hh).mul (Real.measurable_log.comp (measurable_axisAvg (n := a) hf))).aestronglyMeasurable 1
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      rcases eq_or_lt_of_le (axisAvg_bounds (n := a) hh hh0 hh1 p).1 with h0 | hpos
      · rw [← h0]; simp
      · have hfpos : 0 < axisAvg a f p := lt_of_lt_of_le hpos (hAh_le_Af p)
        have hnp : Real.log (axisAvg a f p) ≤ 0 := Real.log_nonpos hfpos.le (axisAvg_bounds (n := a) hf hf0 hf1 p).2
        have hle_log : Real.log (axisAvg a h p) ≤ Real.log (axisAvg a f p) := Real.log_le_log hpos (hAh_le_Af p)
        have h1 : axisAvg a h p * Real.log (axisAvg a h p) ≤ axisAvg a h p * Real.log (axisAvg a f p) :=
          mul_le_mul_of_nonneg_left hle_log hpos.le
        have h2 : axisAvg a h p * Real.log (axisAvg a f p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hnp
        have h3 := mul_log_abs_le_one (axisAvg_bounds (n := a) hh hh0 hh1 p).1 (axisAvg_bounds (n := a) hh hh0 hh1 p).2
        rw [abs_le] at h3 ⊢; constructor <;> linarith
    rcases eq_or_lt_of_le hH_nn with hH0 | hH_pos
    · have hint_Ah : Integrable (axisAvg a h) lam :=
        Integrable.of_bound (measurable_axisAvg (n := a) hh).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (axisAvg_bounds (n := a) hh hh0 hh1 p).1]; exact (axisAvg_bounds (n := a) hh hh0 hh1 p).2)
      have hae0 : ∀ᵐ p ∂lam, axisAvg a h p = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun p => (axisAvg_bounds (n := a) hh hh0 hh1 p).1) hint_Ah).mp (hH_eq.trans hH0.symm)
      have h1 : ∫ p, axisAvg a h p * Real.log (axisAvg a f p) ∂lam = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun p hp => by dsimp only; rw [hp, zero_mul]), integral_zero]
      have h2 : axisEnt lam a h = 0 := by
        unfold axisEnt
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun p hp => by dsimp only; rw [hp, zero_mul]), integral_zero]
      rw [h1, h2, ← hH0]; simp
    · have hint_Ah : Integrable (axisAvg a h) lam :=
        Integrable.of_bound (measurable_axisAvg (n := a) hh).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (axisAvg_bounds (n := a) hh hh0 hh1 p).1]; exact (axisAvg_bounds (n := a) hh hh0 hh1 p).2)
      have hint_Af : Integrable (axisAvg a f) lam :=
        Integrable.of_bound (measurable_axisAvg (n := a) hf).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (axisAvg_bounds (n := a) hf hf0 hf1 p).1]; exact (axisAvg_bounds (n := a) hf hf0 hf1 p).2)
      have hpt : ∀ p, axisAvg a h p * Real.log (axisAvg a f p) - axisAvg a h p * Real.log (axisAvg a h p) -
          axisAvg a h p * Real.log (F / H) ≤ (H / F) * axisAvg a f p - axisAvg a h p := fun p => by
        rcases eq_or_lt_of_le (axisAvg_bounds (n := a) hh hh0 hh1 p).1 with h0 | hx_pos
        · rw [← h0]; simp; exact mul_nonneg (div_pos hH_pos hF_pos).le (axisAvg_bounds (n := a) hf hf0 hf1 p).1
        · have hf_pos : 0 < axisAvg a f p := lt_of_lt_of_le hx_pos (hAh_le_Af p)
          have harg_pos : 0 < (H / F) * axisAvg a f p / axisAvg a h p := by positivity
          have hlog := Real.log_le_sub_one_of_pos harg_pos
          have hlog_eq : Real.log ((H / F) * axisAvg a f p / axisAvg a h p) =
              Real.log (axisAvg a f p) - Real.log (axisAvg a h p) - Real.log (F / H) := by
            rw [Real.log_div (by positivity) hx_pos.ne', Real.log_mul (by positivity) hf_pos.ne',
              Real.log_div hH_pos.ne' hF_pos.ne', Real.log_div hF_pos.ne' hH_pos.ne']; ring
          rw [hlog_eq] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
          have hrew : axisAvg a h p * ((H / F) * axisAvg a f p / axisAvg a h p - 1) =
              (H / F) * axisAvg a f p - axisAvg a h p := by field_simp [hx_pos.ne']
          linarith
      have hint_sub : Integrable (fun p => axisAvg a h p * Real.log (axisAvg a f p) -
          axisAvg a h p * Real.log (axisAvg a h p)) lam := hint_hlogf.sub hint_Eh
      have hint_lhs : Integrable (fun p => axisAvg a h p * Real.log (axisAvg a f p) -
          axisAvg a h p * Real.log (axisAvg a h p) - axisAvg a h p * Real.log (F / H)) lam :=
        hint_sub.sub (hint_Ah.mul_const _)
      have hint_rhs : Integrable (fun p => (H / F) * axisAvg a f p - axisAvg a h p) lam :=
        (hint_Af.const_mul _).sub hint_Ah
      have hmono := integral_mono hint_lhs hint_rhs hpt
      rw [integral_sub hint_sub (hint_Ah.mul_const _),
        integral_sub hint_hlogf hint_Eh, integral_mul_const, hH_eq,
        integral_sub (hint_Af.const_mul _) hint_Ah, integral_const_mul, hF_eq, hH_eq,
        div_mul_cancel₀ _ hF_pos.ne', sub_self] at hmono
      unfold axisEnt; linarith
  have hu_int : ∫ p, u p ∂lam = F - M := by
    have hint_g : ∀ θ ∈ Θ, Integrable (g θ) lam := fun θ hθ =>
      Integrable.of_bound (hg θ hθ).aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 θ hθ p)]; exact hg1 θ hθ p)
    have hint_f : Integrable f lam :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 p)]; exact hf1 p)
    dsimp only [u, F, M]
    rw [integral_sub hint_f (integrable_finsetSum _ hint_g), integral_finsetSum _ hint_g]
  have hu_bill : (∫ p, u p ∂lam) * Real.log (F / ∫ p, u p ∂lam) ≤ M := by
    rw [hu_int]
    rcases eq_or_lt_of_le (sub_nonneg.mpr hF_ge_M) with h0 | hpos
    · rw [← h0, zero_mul]; exact hM_pos.le
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hF_pos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrew : (F - M) * (F / (F - M) - 1) = M := by field_simp [hpos.ne']; ring
      linarith
  have hΘ_bill : ∑ θ ∈ Θ, (∫ p, g θ p ∂lam) * Real.log (F / ∫ p, g θ p ∂lam) ≤
      M * (Real.log (N_D : ℝ) + Real.log (F / M)) := by
    have htc := tag_concavity_log_sum_bound Θ hcard hF_pos (fun θ => ∫ p, g θ p ∂lam)
      (fun θ hθ => integral_nonneg (hg0 θ hθ)) hM_pos
    have hΘ_ne : Θ.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hM_pos
    have hND_pos : (0 : ℝ) < (N_D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hΘ_ne.card_pos hcard)
    have hlog_split : Real.log (F * (N_D : ℝ) / M) = Real.log (N_D : ℝ) + Real.log (F / M) := by
      rw [mul_div_right_comm, Real.log_mul (div_pos hF_pos hM_pos).ne' hND_pos.ne']; ring
    dsimp only at htc; rwa [hlog_split] at htc
  have ha_split : axisEnt lam a f - (axisEnt lam a u + ∑ θ ∈ Θ, axisEnt lam a (g θ)) ≤
      M * (1 + Real.log (N_D : ℝ) + Real.log (F / M)) := by
    have hsum_hlogf : ∫ p, axisAvg a u p * Real.log (axisAvg a f p) ∂lam +
        ∑ θ ∈ Θ, ∫ p, axisAvg a (g θ) p * Real.log (axisAvg a f p) ∂lam = axisEnt lam a f := by
      have hint_one : ∀ {h : ℝ × ℝ → ℝ} (hh : Measurable h) (hh0 : ∀ p, 0 ≤ h p) (hh1 : ∀ p, h p ≤ 1)
          (_hle : ∀ p, h p ≤ f p), Integrable (fun p => axisAvg a h p * Real.log (axisAvg a f p)) lam := fun {h} hh hh0 hh1 hle => by
        refine Integrable.of_bound ((measurable_axisAvg (n := a) hh).mul (Real.measurable_log.comp (measurable_axisAvg (n := a) hf))).aestronglyMeasurable 1
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs]
        rcases eq_or_lt_of_le (axisAvg_bounds (n := a) hh hh0 hh1 p).1 with h0 | hpos
        · rw [← h0]; simp
        · have hfpos : 0 < axisAvg a f p := lt_of_lt_of_le hpos (axisAvg_mono hh hf hh0 hh1 hf0 hf1 hle p)
          have hnp : Real.log (axisAvg a f p) ≤ 0 := Real.log_nonpos hfpos.le (axisAvg_bounds (n := a) hf hf0 hf1 p).2
          have h1 : axisAvg a h p * Real.log (axisAvg a h p) ≤ axisAvg a h p * Real.log (axisAvg a f p) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hpos (axisAvg_mono hh hf hh0 hh1 hf0 hf1 hle p)) hpos.le
          have h2 : axisAvg a h p * Real.log (axisAvg a f p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hnp
          have h3 := mul_log_abs_le_one (axisAvg_bounds (n := a) hh hh0 hh1 p).1 (axisAvg_bounds (n := a) hh hh0 hh1 p).2
          rw [abs_le] at h3 ⊢; constructor <;> linarith
      have hiu := hint_one hu_m hu0 hu1 (fun p => sub_le_self (f p) (Finset.sum_nonneg fun θ hθ => hg0 θ hθ p))
      have hig : ∀ θ ∈ Θ, Integrable (fun p => axisAvg a (g θ) p * Real.log (axisAvg a f p)) lam := fun θ hθ =>
        hint_one (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ) (fun p => (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans (hsum_le p))
      rw [← integral_finsetSum _ hig, ← integral_add hiu (integrable_finsetSum _ hig)]
      unfold axisEnt; refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only; rw [← Finset.sum_mul, ← add_mul, havg_add a p]
    have h1 := hlogsum hu_m hu0 hu1 (fun p => sub_le_self (f p) (Finset.sum_nonneg fun θ hθ => hg0 θ hθ p))
    have h2 := Finset.sum_le_sum fun θ hθ =>
      hlogsum (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ) (fun p => (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans (hsum_le p))
    rw [Finset.sum_sub_distrib] at h2
    linarith
  have hu_mono := axisEnt_mono (Y_lo := Y_lo) (Y_hi := Y_hi) (W_lo := W_lo) (W_hi := W_hi) hc hac hu_m hu0 hu1
  rw [Finset.sum_sub_distrib]; linarith

/-- **Lower-peak (`Q`) tag-sum entropy bound (`R14` L66–71)**:
for tag densities `g θ` (`θ ∈ Θ`, `Θ.card ≤ N_D`, `0 ≤ g θ ≤ 1`) with total mass `m_D = ∑_θ ∫ g θ dλ > 0`,
`∑_{θ ∈ Θ} (axisEnt λ n₁ (g θ) - axisEnt λ n₀ (g θ)) ≤ m_D log N_D + m_D log D + C / (e D)`. -/
lemma axisEnt_lowerPeak_sum_le {α : Type*} [DecidableEq α]
    {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens C D : ℝ} (hc : 0 < c_dens) (hC : 0 < C) (hD : 0 < D)
    (hlamC : (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens univ).toReal ≤ C)
    (Θ : Finset α) {N_D : ℕ} (hcard : Θ.card ≤ N_D) (n₀ n₁ : α → ℕ)
    {g : α → ℝ × ℝ → ℝ} (hg : ∀ θ ∈ Θ, Measurable (g θ))
    (hg0 : ∀ θ ∈ Θ, ∀ p, 0 ≤ g θ p) (hg1 : ∀ θ ∈ Θ, ∀ p, g θ p ≤ 1)
    (hm_pos : 0 < ∑ θ ∈ Θ, ∫ p, g θ p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens)) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    let m_D := ∑ θ ∈ Θ, ∫ p, g θ p ∂lam
    ∑ θ ∈ Θ, (axisEnt lam (n₁ θ) (g θ) - axisEnt lam (n₀ θ) (g θ)) ≤
      m_D * Real.log (N_D : ℝ) + m_D * Real.log D + C / (Real.exp 1 * D) := by
  intro lam m_D
  have heach : ∀ θ ∈ Θ, axisEnt lam (n₁ θ) (g θ) - axisEnt lam (n₀ θ) (g θ) ≤
      (∫ p, g θ p ∂lam) * Real.log (C / ∫ p, g θ p ∂lam) := fun θ hθ => by
    have hbd0 := axisEnt_bounds hc hC hlamC (n₀ θ) (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ)
    have hbd1 := axisEnt_bounds hc hC hlamC (n₁ θ) (hg θ hθ) (hg0 θ hθ) (hg1 θ hθ)
    have hM_nn : 0 ≤ ∫ p, g θ p ∂lam := integral_nonneg (hg0 θ hθ)
    rcases eq_or_lt_of_le hM_nn with h0 | hpos
    · dsimp only at hbd0 hbd1; rw [← h0] at hbd0 hbd1 ⊢; simp at hbd0 hbd1 ⊢; linarith
    · have hlog_inv : Real.log (C / ∫ p, g θ p ∂lam) = -Real.log ((∫ p, g θ p ∂lam) / C) := by
        rw [← Real.log_inv, inv_div]
      dsimp only at hbd0 hbd1; rw [hlog_inv]; linarith
  have htc := tag_concavity_log_sum_bound Θ hcard hC (fun θ => ∫ p, g θ p ∂lam)
    (fun θ hθ => integral_nonneg (hg0 θ hθ)) hm_pos
  have hΘ_ne : Θ.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hm_pos
  have hND_pos : (0 : ℝ) < (N_D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hΘ_ne.card_pos hcard)
  have hsplit : Real.log (C * (N_D : ℝ) / m_D) = Real.log (N_D : ℝ) + Real.log (C / m_D) := by
    rw [mul_div_right_comm, Real.log_mul (div_pos hC hm_pos).ne' hND_pos.ne']; ring
  have hdyad := entropy_deficiency_dyadic_bound hC hD hm_pos
  dsimp only at htc; rw [hsplit] at htc
  have hsum := Finset.sum_le_sum heach
  linarith

/-- **Mod-2000 telescoping bound for a decreasing tail envelope `f_j` (`R14` L86–91)**. -/
lemma axisEnt_mod2000_envelope_le {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens C D : ℝ}
    (hc : 0 < c_dens) (hC : 1 ≤ C) (hD : 16 ≤ D)
    (hlamC : (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens univ).toReal ≤ C)
    (J : ℕ) (a c : ℕ → ℕ) (hac : ∀ j, a j ≤ c j) (hsep : ∀ j, c j ≤ a (j + 2000))
    {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ j, Measurable (f j))
    (hf0 : ∀ j p, 0 ≤ f j p) (hf1 : ∀ j p, f j p ≤ 1)
    (hf_anti : ∀ j p, f (j + 1) p ≤ f j p)
    (hF_sum : ∑ j ∈ Finset.Ico 8 J, ∫ p, f j p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) ≤ 8 * C / D) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    ∑ j ∈ Finset.Ico 8 J, (axisEnt lam (c j) (f j) - axisEnt lam (a j) (f j)) ≤
      2000 * ((8 * C / D) * (1 + Real.log D) + C / (Real.exp 1 * D)) := by
  intro lam
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hD_pos : 0 < D := by linarith
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hf_anti_le : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → ∀ p, f j₂ p ≤ f j₁ p := fun {j₁ j₂} hle p => by
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact (hf_anti _ p).trans ih
  have hchain : ∀ (j₀ m : ℕ),
      ∑ t ∈ Finset.range m, (axisEnt lam (c (j₀ + 2000 * t)) (f (j₀ + 2000 * t)) -
        axisEnt lam (a (j₀ + 2000 * t)) (f (j₀ + 2000 * t))) ≤
        (∫ p, f j₀ p ∂lam) * (1 + Real.log D) + C / (Real.exp 1 * D) := fun j₀ m => by
    cases m with
    | zero =>
      have hF0 : 0 ≤ ∫ p, f j₀ p ∂lam := integral_nonneg (hf0 j₀)
      simp; positivity
    | succ m' =>
      have htel : ∑ t ∈ Finset.range (m' + 1), (axisEnt lam (c (j₀ + 2000 * t)) (f (j₀ + 2000 * t)) -
            axisEnt lam (a (j₀ + 2000 * t)) (f (j₀ + 2000 * t))) =
          -axisEnt lam (a j₀) (f j₀) +
          (∑ t ∈ Finset.range m', (axisEnt lam (c (j₀ + 2000 * t)) (f (j₀ + 2000 * t)) -
            axisEnt lam (a (j₀ + 2000 * (t + 1))) (f (j₀ + 2000 * (t + 1))))) +
          axisEnt lam (c (j₀ + 2000 * m')) (f (j₀ + 2000 * m')) := by
        induction m' with
        | zero => simp; ring
        | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
      rw [htel]
      have htop : axisEnt lam (c (j₀ + 2000 * m')) (f (j₀ + 2000 * m')) ≤ 0 :=
        (axisEnt_bounds hc hC_pos hlamC _ (hf _) (hf0 _) (hf1 _)).2
      have hmid : ∑ t ∈ Finset.range m', (axisEnt lam (c (j₀ + 2000 * t)) (f (j₀ + 2000 * t)) -
            axisEnt lam (a (j₀ + 2000 * (t + 1))) (f (j₀ + 2000 * (t + 1)))) ≤
          ∫ p, f j₀ p ∂lam := by
        have hstep_t : ∀ t ∈ Finset.range m',
            axisEnt lam (c (j₀ + 2000 * t)) (f (j₀ + 2000 * t)) -
              axisEnt lam (a (j₀ + 2000 * (t + 1))) (f (j₀ + 2000 * (t + 1))) ≤
            ∫ p, f (j₀ + 2000 * t) p ∂lam - ∫ p, f (j₀ + 2000 * (t + 1)) p ∂lam := fun t _ => by
          have heq : j₀ + 2000 * (t + 1) = (j₀ + 2000 * t) + 2000 := by ring
          rw [heq]
          exact axisEnt_monotone_tail_le hc (hsep _) (hf _) (hf _) (hf0 _) (hf1 _) (hf0 _) (hf1 _)
            (hf_anti_le (by omega))
        calc ∑ t ∈ Finset.range m', _
            ≤ ∑ t ∈ Finset.range m', (∫ p, f (j₀ + 2000 * t) p ∂lam - ∫ p, f (j₀ + 2000 * (t + 1)) p ∂lam) :=
              Finset.sum_le_sum hstep_t
          _ = ∫ p, f j₀ p ∂lam - ∫ p, f (j₀ + 2000 * m') p ∂lam := by
              have := Finset.sum_range_sub' (fun t => ∫ p, f (j₀ + 2000 * t) p ∂lam) m'
              simpa using this
          _ ≤ ∫ p, f j₀ p ∂lam := sub_le_self _ (integral_nonneg (hf0 _))
      have hbot : -axisEnt lam (a j₀) (f j₀) ≤ (∫ p, f j₀ p ∂lam) * Real.log D + C / (Real.exp 1 * D) := by
        have hbd : (∫ p, f j₀ p ∂lam) * Real.log ((∫ p, f j₀ p ∂lam) / C) ≤ axisEnt lam (a j₀) (f j₀) :=
          (axisEnt_bounds hc hC_pos hlamC (a j₀) (hf j₀) (hf0 j₀) (hf1 j₀)).1
        have hF0_nn : 0 ≤ ∫ p, f j₀ p ∂lam := integral_nonneg (hf0 j₀)
        rcases eq_or_lt_of_le hF0_nn with h0 | hpos
        · rw [← h0] at hbd ⊢; simp at hbd ⊢
          have hnn : 0 ≤ C / (Real.exp 1 * D) := div_nonneg hC_pos.le (mul_nonneg (Real.exp_pos 1).le hD_pos.le)
          linarith
        · have hdyad := entropy_deficiency_dyadic_bound hC_pos hD_pos hpos
          have hlog_inv : Real.log (C / ∫ p, f j₀ p ∂lam) = -Real.log ((∫ p, f j₀ p ∂lam) / C) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog_inv] at hdyad; linarith
      linarith
  have hnn_term : ∀ j, 0 ≤ axisEnt lam (c j) (f j) - axisEnt lam (a j) (f j) := fun j =>
    sub_nonneg.mpr (axisEnt_mono hc (hac j) (hf j) (hf0 j) (hf1 j))
  by_cases hJ8 : J ≤ 8
  · have hemp : Finset.Ico 8 J = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hJ8
    let m_max := (J - 8) / 2000 + 1
    have hcover : Finset.Ico 8 J ⊆
        (Finset.range 2000).biUnion fun r => (Finset.range m_max).image fun t => (8 + r) + 2000 * t := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_biUnion]
      refine ⟨(j - 8) % 2000, Finset.mem_range.mpr (Nat.mod_lt (j - 8) (by norm_num)), ?_⟩
      rw [Finset.mem_image]
      refine ⟨(j - 8) / 2000, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : (j - 8) / 2000 ≤ (J - 8) / 2000 := Nat.div_le_div_right (by omega)
        dsimp only [m_max]; omega
      · have hdm := Nat.div_add_mod (j - 8) 2000
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.range 2000 : Set ℕ)
        (fun r => (Finset.range m_max).image fun t => (8 + r) + 2000 * t) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
      rcases Finset.mem_image.mp hx1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨t₂, _, heq⟩
      have hmod1 : ((8 + r₁) + 2000 * t₁ - 8) % 2000 = r₁ := by
        rw [show (8 + r₁) + 2000 * t₁ - 8 = r₁ + 2000 * t₁ by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁]
      have hmod2 : ((8 + r₂) + 2000 * t₂ - 8) % 2000 = r₂ := by
        rw [show (8 + r₂) + 2000 * t₂ - 8 = r₂ + 2000 * t₂ by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]
      rw [← hmod1, ← hmod2, heq]
    have hF_each_le : ∀ r ∈ Finset.range 2000, ∫ p, f (8 + r) p ∂lam ≤ 8 * C / D := fun r _ => by
      have hle8 : ∫ p, f (8 + r) p ∂lam ≤ ∫ p, f 8 p ∂lam := by
        have hint : ∀ k, Integrable (f k) lam := fun k =>
          Integrable.of_bound (hf k).aestronglyMeasurable 1 (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf0 k p)]; exact hf1 k p)
        exact integral_mono (hint _) (hint _) (hf_anti_le (by omega))
      exact hle8.trans ((Finset.single_le_sum (fun j _ => integral_nonneg (hf0 j))
        (Finset.mem_Ico.mpr ⟨le_rfl, hJ8⟩)).trans hF_sum)
    calc ∑ j ∈ Finset.Ico 8 J, (axisEnt lam (c j) (f j) - axisEnt lam (a j) (f j))
        ≤ ∑ r ∈ Finset.range 2000, ∑ t ∈ Finset.range m_max,
            (axisEnt lam (c ((8 + r) + 2000 * t)) (f ((8 + r) + 2000 * t)) -
              axisEnt lam (a ((8 + r) + 2000 * t)) (f ((8 + r) + 2000 * t))) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun j _ _ => hnn_term j).trans (le_of_eq ?_)
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_image (fun t₁ _ t₂ _ heq => by omega)]
      _ ≤ ∑ r ∈ Finset.range 2000, ((∫ p, f (8 + r) p ∂lam) * (1 + Real.log D) + C / (Real.exp 1 * D)) :=
          Finset.sum_le_sum fun r _ => hchain (8 + r) m_max
      _ ≤ ∑ _r ∈ Finset.range 2000, ((8 * C / D) * (1 + Real.log D) + C / (Real.exp 1 * D)) :=
          Finset.sum_le_sum fun r hr => add_le_add
            (mul_le_mul_of_nonneg_right (hF_each_le r hr) (by linarith)) le_rfl
      _ = 2000 * ((8 * C / D) * (1 + Real.log D) + C / (Real.exp 1 * D)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num

/-- **Higher-peak (`P`) complete finite-`J` tag + depth entropy bill (`R14` L73–103)**:
combines `axisEnt_tag_excess_le`, `axisEnt_mod2000_envelope_le`, and concavity of
`∑_j M_j log (F_j / M_j) ≤ 8 C / (e D)`. -/
theorem axisEnt_higherPeak_sum_le {α : Type*} [DecidableEq α]
    {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens C D : ℝ}
    (hc : 0 < c_dens) (hC : 1 ≤ C) (hD : 16 ≤ D)
    (hlamC : (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens univ).toReal ≤ C)
    (Θ : Finset α) {N_D : ℕ} (_hN_pos : 1 ≤ N_D) (hcard : Θ.card ≤ N_D)
    (J : ℕ) (a c : ℕ → ℕ) (hac : ∀ j, a j ≤ c j) (hsep : ∀ j, c j ≤ a (j + 2000))
    (n₀ n₁ : ℕ → α → ℕ) (hn_in : ∀ j θ, a j ≤ n₀ j θ ∧ n₀ j θ ≤ n₁ j θ ∧ n₁ j θ ≤ c j)
    {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ j, Measurable (f j))
    (hf0 : ∀ j p, 0 ≤ f j p) (hf1 : ∀ j p, f j p ≤ 1)
    (hf_anti : ∀ j p, f (j + 1) p ≤ f j p)
    (hF_sum : ∑ j ∈ Finset.Ico 8 J, ∫ p, f j p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) ≤ 8 * C / D)
    {g : ℕ → α → ℝ × ℝ → ℝ} (hg : ∀ j, ∀ θ ∈ Θ, Measurable (g j θ))
    (hg0 : ∀ j, ∀ θ ∈ Θ, ∀ p, 0 ≤ g j θ p)
    (hsum_le : ∀ j p, ∑ θ ∈ Θ, g j θ p ≤ f j p) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    let M_tot := ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, ∫ p, g j θ p ∂lam
    ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, (axisEnt lam (n₁ j θ) (g j θ) - axisEnt lam (n₀ j θ) (g j θ)) ≤
      2000 * ((8 * C / D) * (1 + Real.log D) + C / (Real.exp 1 * D)) +
        M_tot * (1 + Real.log (N_D : ℝ)) + 8 * C / (Real.exp 1 * D) := by
  intro lam M_tot
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hD_pos : 0 < D := by linarith
  let F : ℕ → ℝ := fun j => ∫ p, f j p ∂lam
  let M : ℕ → ℝ := fun j => ∑ θ ∈ Θ, ∫ p, g j θ p ∂lam
  have hg1 : ∀ j, ∀ θ ∈ Θ, ∀ p, g j θ p ≤ 1 := fun j θ hθ p =>
    (Finset.single_le_sum (fun θ' hθ' => hg0 j θ' hθ' p) hθ).trans ((hsum_le j p).trans (hf1 j p))
  have hM_nn : ∀ j, 0 ≤ M j := fun j => Finset.sum_nonneg fun θ hθ => integral_nonneg (hg0 j θ hθ)
  have hF_nn : ∀ j, 0 ≤ F j := fun j => integral_nonneg (hf0 j)
  have hj_bound : ∀ j ∈ Finset.Ico 8 J,
      ∑ θ ∈ Θ, (axisEnt lam (n₁ j θ) (g j θ) - axisEnt lam (n₀ j θ) (g j θ)) ≤
        (axisEnt lam (c j) (f j) - axisEnt lam (a j) (f j)) +
        M j * (1 + Real.log (N_D : ℝ)) + M j * Real.log (F j / M j) := fun j _ => by
    have henl : ∑ θ ∈ Θ, (axisEnt lam (n₁ j θ) (g j θ) - axisEnt lam (n₀ j θ) (g j θ)) ≤
        ∑ θ ∈ Θ, (axisEnt lam (c j) (g j θ) - axisEnt lam (a j) (g j θ)) :=
      Finset.sum_le_sum fun θ hθ => sub_le_sub
        (axisEnt_mono hc (hn_in j θ).2.2 (hg j θ hθ) (hg0 j θ hθ) (hg1 j θ hθ))
        (axisEnt_mono hc (hn_in j θ).1 (hg j θ hθ) (hg0 j θ hθ) (hg1 j θ hθ))
    rcases eq_or_lt_of_le (hM_nn j) with hM0 | hM_pos
    · have hall0 : ∀ θ ∈ Θ, ∫ p, g j θ p ∂lam = 0 := fun θ hθ =>
        le_antisymm (by
          have := Finset.single_le_sum (f := fun θ' => ∫ p, g j θ' p ∂lam)
            (fun θ' hθ' => integral_nonneg (hg0 j θ' hθ')) hθ
          linarith) (integral_nonneg (hg0 j θ hθ))
      have hE0 : ∀ θ ∈ Θ, axisEnt lam (c j) (g j θ) - axisEnt lam (a j) (g j θ) = 0 := fun θ hθ => by
        have hbd_c := axisEnt_bounds hc hC_pos hlamC (c j) (hg j θ hθ) (hg0 j θ hθ) (hg1 j θ hθ)
        have hbd_a := axisEnt_bounds hc hC_pos hlamC (a j) (hg j θ hθ) (hg0 j θ hθ) (hg1 j θ hθ)
        dsimp only at hbd_c hbd_a; rw [hall0 θ hθ] at hbd_c hbd_a; simp at hbd_c hbd_a; linarith
      have hsum0 : ∑ θ ∈ Θ, (axisEnt lam (c j) (g j θ) - axisEnt lam (a j) (g j θ)) = 0 :=
        Finset.sum_eq_zero hE0
      have hfe_nn : 0 ≤ axisEnt lam (c j) (f j) - axisEnt lam (a j) (f j) :=
        sub_nonneg.mpr (axisEnt_mono hc (hac j) (hf j) (hf0 j) (hf1 j))
      rw [← hM0, zero_mul, div_zero, Real.log_zero, mul_zero, add_zero, add_zero]; linarith
    · have htag := axisEnt_tag_excess_le hc Θ hcard (hac j) (hf j) (hf0 j) (hf1 j)
        (hg j) (hg0 j) (hsum_le j) hM_pos
      dsimp only at htag; linarith
  -- Concavity bound `∑_j M j log (F j / M j) ≤ 8 C / (e D)` (`R14` L100–102)
  have hconc : ∑ j ∈ Finset.Ico 8 J, M j * Real.log (F j / M j) ≤ 8 * C / (Real.exp 1 * D) := by
    have hpt : ∀ j ∈ Finset.Ico 8 J, M j * Real.log (F j / M j) ≤
        F j / Real.exp 1 := fun j _ => by
      rcases eq_or_lt_of_le (hM_nn j) with h0 | hMpos
      · rw [← h0, zero_mul]; exact div_nonneg (hF_nn j) (Real.exp_pos 1).le
      · have hFge : M j ≤ F j := by
          have hint_g : ∀ θ ∈ Θ, Integrable (g j θ) lam := fun θ hθ =>
            Integrable.of_bound (hg j θ hθ).aestronglyMeasurable 1 (ae_of_all _ fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg0 j θ hθ p)]; exact hg1 j θ hθ p)
          have hint_f : Integrable (f j) lam :=
            Integrable.of_bound (hf j).aestronglyMeasurable 1 (ae_of_all _ fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hf0 j p)]; exact hf1 j p)
          dsimp only [M, F]; rw [← integral_finsetSum _ hint_g]
          exact integral_mono (integrable_finsetSum _ hint_g) hint_f (hsum_le j)
        have hFpos : 0 < F j := lt_of_lt_of_le hMpos hFge
        have he : 0 < Real.exp 1 := Real.exp_pos 1
        have hlog := Real.log_le_sub_one_of_pos (div_pos hFpos (mul_pos he hMpos))
        have hlog_eq : Real.log (F j / (Real.exp 1 * M j)) = Real.log (F j / M j) - 1 := by
          rw [div_mul_eq_div_div, Real.log_div (div_pos hFpos he).ne' hMpos.ne',
            Real.log_div hFpos.ne' he.ne', Real.log_exp, Real.log_div hFpos.ne' hMpos.ne']; ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hMpos.le
        have hrew : M j * (F j / (Real.exp 1 * M j)) = F j / Real.exp 1 := by field_simp [hMpos.ne', he.ne']
        linarith
    calc ∑ j ∈ Finset.Ico 8 J, M j * Real.log (F j / M j)
        ≤ ∑ j ∈ Finset.Ico 8 J, F j / Real.exp 1 := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.Ico 8 J, F j) / Real.exp 1 := (Finset.sum_div _ _ _).symm
      _ ≤ (8 * C / D) / Real.exp 1 := div_le_div_of_nonneg_right hF_sum (Real.exp_pos 1).le
      _ = 8 * C / (Real.exp 1 * D) := by rw [div_div, mul_comm D]
  have hsum := Finset.sum_le_sum hj_bound
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have henv := axisEnt_mod2000_envelope_le hc hC hD hlamC J a c hac hsep hf hf0 hf1 hf_anti hF_sum
  dsimp only [M_tot, M] at hsum ⊢
  linarith

end

end SmallParameterStandardMap.TwoPeak.R18
