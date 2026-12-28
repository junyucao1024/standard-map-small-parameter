/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Step3b4a4a_ApproxUnstableFund
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-!
# R11 Stage 3b4a4b: Full `R_t`-Invariance of `F.μ` via `CrossingCodePE` Outer Regularity

This file closes Stage 3b4a by combining the bounded-window approximant `approxUnstableFund`
and single-side coupling `single_side_approx_of_bins` from `Step3b4a4a` with layer-cake TV
transport and Borel outer regularity on `CrossingCodePE × CrossingCodePE`.

Main result: `GraphDecomp.F_unstableShiftFund_inv`, proving that for every fixed `t : ℝ`,
1. `∀ᵐ p ∂F.μ, IsRegCode γ (unstableShiftRaw γ t p.1) ∧ IsRegCode γ (unstableShiftRaw γ t p.2)`,
2. `F.μ.map (fun p => (unstableShiftFund γ t p.1, unstableShiftFund γ t p.2)) = F.μ`.
-/

noncomputable section

open scoped ENNReal Topology
open MeasureTheory Set Filter

namespace SmallParameterStandardMap.Rigidity.R11

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F}

/-! ### 1. Layer-Cake TV Transport & `CrossingCodePE` Pair Projection -/

private lemma lintegral_map_le_of_tv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {P : α → α} (hPm : Measurable P) {η : ℝ}
    (htv : ∀ E : Set α, MeasurableSet E → (μ.map P) E ≤ μ E + ENNReal.ofReal η)
    {g : α → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (g (P x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ + ENNReal.ofReal η := by
  have h1 : ∫⁻ x, ENNReal.ofReal (g (P x)) ∂μ = ∫⁻ x, ENNReal.ofReal (g x) ∂(μ.map P) :=
    (lintegral_map (ENNReal.measurable_ofReal.comp hgm) hPm).symm
  rw [h1]
  have hlayer : ∀ (ν : Measure α), ∫⁻ x, ENNReal.ofReal (g x) ∂ν =
      ∫⁻ s in Ioc (0 : ℝ) 1, ν { x | s < g x } ∂volume := fun ν => by
    rw [lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hg0) hgm.aemeasurable]
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro h
        by_cases h1 : s ≤ 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    rw [hsplit, lintegral_union measurableSet_Ioi (disjoint_left.mpr fun s (hs1 : s ∈ Ioc (0 : ℝ) 1) (hs2 : s ∈ Ioi (1 : ℝ)) => not_lt_of_ge hs1.2 hs2)]
    have hzero : ∫⁻ s in Ioi (1 : ℝ), ν { x | s < g x } ∂volume = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi fun s hs => ?_
      change ν { x | s < g x } = 0
      have hempty : { x | s < g x } = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]
        change ¬ (s < g x); linarith [hg1 x, mem_Ioi.mp hs]
      rw [hempty, measure_empty]
    rw [hzero, add_zero]
  rw [hlayer (μ.map P), hlayer μ]
  calc ∫⁻ s in Ioc (0 : ℝ) 1, (μ.map P) { x | s < g x } ∂volume
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (μ { x | s < g x } + ENNReal.ofReal η) ∂volume :=
        setLIntegral_mono' measurableSet_Ioc fun s _ => htv _ (hgm measurableSet_Ioi)
    _ = (∫⁻ s in Ioc (0 : ℝ) 1, μ { x | s < g x } ∂volume) +
        (∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal η ∂volume) :=
        lintegral_add_right _ measurable_const
    _ = (∫⁻ s in Ioc (0 : ℝ) 1, μ { x | s < g x } ∂volume) + ENNReal.ofReal η := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

def pairPE (p : CrossingCode × CrossingCode) : CrossingCodePE × CrossingCodePE :=
  (projPE p.1, projPE p.2)

private lemma measurable_pairPE : Measurable pairPE :=
  (measurable_projPE.comp measurable_fst).prodMk (measurable_projPE.comp measurable_snd)

private lemma borelSpace_pairPE : BorelSpace (CrossingCodePE × CrossingCodePE) := by
  have : SecondCountableTopology RadianCircle := inferInstance
  have : BorelSpace RadianCircle := inferInstance
  have : BorelSpace RadianTorus := inferInstance
  have : BorelSpace (RadianTorus × (ℝ × ℝ)) := inferInstance
  have : BorelSpace CrossingCodePE := inferInstance
  infer_instance

/-! ### 2. Open-Set Pushforward Bound for `approxUnstableFund` -/

/-- Open-set pushforward bound for the bounded-window approximant `approxUnstableFund` on `UnstPair t M`. -/
lemma open_bound_approxUnstableFund (D : GraphDecomp C) (hγ : 0 ≤ γ)
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier)
    (t : ℝ) (M M' : ℕ) :
    ∃ M₀ : ℕ, ∀ (U : Set (CrossingCodePE × CrossingCodePE)), IsOpen U →
      ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map
        (fun q => pairPE (approxUnstableFund γ t M₀ q.1, approxUnstableFund γ t M₀ q.2))) U ≤
      (F.μ.map pairPE) U + F.μ (UnstPair γ L₁ L₂ t M')ᶜ := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have : BorelSpace (CrossingCodePE × CrossingCodePE) := borelSpace_pairPE
  obtain ⟨M_d1, hMd1_ge, hd1⟩ := schedule_entry_bound_3b4a4 hγ L₁
  obtain ⟨M_d2, hMd2_ge, hd2⟩ := schedule_entry_bound_3b4a4 hγ L₂
  have hM₀_ex : ∃ M₀ : ℕ,
      ((M' : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (M₀ : ℝ)) < ((M : ℝ) + 1)⁻¹ / 2 ∧
      ((M : ℝ) + 2) * (|L₁.multiplier| * ((M' : ℝ) + 1)) *
        Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (M₀ : ℝ)) < 1 ∧
      ((M : ℝ) + 2) * (|L₂.multiplier| * ((M' : ℝ) + 1)) *
        Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (M₀ : ℝ)) < 1 := by
    have hχ_pos : 0 < (999 / 1000 : ℝ) * expBin (-(M' : ℤ)) := by
      have := expBin_pos (-(M' : ℤ)); positivity
    have hlim : Tendsto (fun m : ℕ => Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (m : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => -((999 / 1000) * expBin (-(M' : ℤ))) * (m : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
      have h2 := Real.tendsto_exp_atBot.comp h1
      refine h2.congr fun m => by dsimp only [Function.comp_apply]; congr 1; ring
    have he1 := (by simpa only [mul_zero] using hlim.const_mul ((M' : ℝ) + 1) :
        Tendsto (fun m : ℕ => ((M' : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (m : ℝ))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ((M : ℝ) + 1)⁻¹ / 2))
    have he2 := (by simpa only [mul_zero] using hlim.const_mul (((M : ℝ) + 2) * (|L₁.multiplier| * ((M' : ℝ) + 1))) :
        Tendsto (fun m : ℕ => (((M : ℝ) + 2) * (|L₁.multiplier| * ((M' : ℝ) + 1))) *
          Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (m : ℝ))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have he3 := (by simpa only [mul_zero] using hlim.const_mul (((M : ℝ) + 2) * (|L₂.multiplier| * ((M' : ℝ) + 1))) :
        Tendsto (fun m : ℕ => (((M : ℝ) + 2) * (|L₂.multiplier| * ((M' : ℝ) + 1))) *
          Real.exp (-(999 / 1000) * expBin (-(M' : ℤ)) * (m : ℝ))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact (he1.and (he2.and he3)).exists
  obtain ⟨M₀, hM₀_pos, hM₀_neg1, hM₀_neg2⟩ := hM₀_ex
  refine ⟨M₀, fun U hU => ?_⟩
  let ψ : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
    fun q => (approxUnstableFund γ t M₀ q.1, approxUnstableFund γ t M₀ q.2)
  have hψm : Measurable ψ :=
    ((measurable_approxUnstableFund γ t M₀).comp measurable_fst).prodMk
      ((measurable_approxUnstableFund γ t M₀).comp measurable_snd)
  change ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) U ≤ _
  by_cases hUc : Uᶜ = ∅
  · have hU_univ : U = univ := by rw [← compl_empty, ← hUc, compl_compl]
    rw [hU_univ, Measure.map_apply (measurable_pairPE.comp hψm) MeasurableSet.univ,
      Measure.map_apply measurable_pairPE MeasurableSet.univ, preimage_univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans le_self_add
  have hUc_ne : Uᶜ.Nonempty := nonempty_iff_ne_empty.mpr hUc
  let f : ℕ → CrossingCodePE × CrossingCodePE → ℝ := fun m x =>
    min 1 (((m : ℝ) + 1) * Metric.infDist x Uᶜ)
  have hf_lip : ∀ m x y, |f m x - f m y| ≤ ((m : ℝ) + 1) * dist x y := fun m x y => by
    dsimp only [f]
    have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)
    have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Uᶜ)
    rw [dist_comm y x] at h2
    have hmn : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_right hb]
    refine (hmn _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  have hf_cont : ∀ m, Continuous (f m) := fun m =>
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
  have hf0 : ∀ m x, 0 ≤ f m x := fun m x => le_min (by norm_num) (mul_nonneg (by positivity) Metric.infDist_nonneg)
  have hf1 : ∀ m x, f m x ≤ 1 := fun m x => min_le_left _ _
  have hf_le_ind : ∀ m x, ENNReal.ofReal (f m x) ≤ U.indicator (fun _ => (1 : ℝ≥0∞)) x := fun m x => by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_one.mpr (hf1 m x)
    · rw [Set.indicator_of_notMem hx]
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
      simp [f, h0]
  have hf_iSup : ∀ x, (⨆ m : ℕ, ENNReal.ofReal (f m x)) = U.indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
    refine le_antisymm (iSup_le fun m => hf_le_ind m x) ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have hd_pos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (not_not.mpr hx)
      obtain ⟨m, hm⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
      have hge1 : 1 ≤ ((m : ℝ) + 1) * Metric.infDist x Uᶜ := by
        have h1 : (Metric.infDist x Uᶜ)⁻¹ ≤ (m : ℝ) + 1 := by linarith
        calc (1 : ℝ) = (Metric.infDist x Uᶜ)⁻¹ * Metric.infDist x Uᶜ := (inv_mul_cancel₀ hd_pos.ne').symm
          _ ≤ ((m : ℝ) + 1) * Metric.infDist x Uᶜ := mul_le_mul_of_nonneg_right h1 hd_pos.le
      have hfm : f m x = 1 := min_eq_left hge1
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (f m x) := by rw [hfm, ENNReal.ofReal_one]
        _ ≤ ⨆ n : ℕ, ENNReal.ofReal (f n x) := le_iSup (fun n => ENNReal.ofReal (f n x)) m
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hf_mono : Monotone (fun m x => ENNReal.ofReal (f m x)) := fun a b hab x =>
    ENNReal.ofReal_le_ofReal (min_le_min_left 1 (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right hab 1) Metric.infDist_nonneg))
  have hmeas_eq : ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) U =
      ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (f m x) ∂((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) := by
    have hm_of : ∀ m : ℕ, Measurable (fun x => ENNReal.ofReal (f m x)) := fun m =>
      ENNReal.measurable_ofReal.comp (hf_cont m).measurable
    rw [← lintegral_iSup hm_of hf_mono]
    simp_rw [hf_iSup]
    rw [lintegral_indicator hU.measurableSet, setLIntegral_const, one_mul]
  rw [hmeas_eq]
  refine iSup_le fun m => ?_
  have hle_ind : ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) ≤ (F.μ.map pairPE) U := by
    calc ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE)
        ≤ ∫⁻ x, U.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(F.μ.map pairPE) := lintegral_mono (hf_le_ind m)
      _ = (F.μ.map pairPE) U := by rw [lintegral_indicator hU.measurableSet, setLIntegral_const, one_mul]
  refine le_trans ?_ (add_le_add hle_ind le_rfl)
  refine ENNReal.le_of_forall_pos_le_add fun ε_nn hε_pos _ => ?_
  let ε_err : ℝ := (ε_nn : ℝ)
  have hε_err_pos : 0 < ε_err := NNReal.coe_pos.mpr hε_pos
  have hε_eq : (ε_nn : ℝ≥0∞) = ENNReal.ofReal ε_err := ENNReal.ofReal_coe_nnreal.symm
  rw [hε_eq]
  obtain ⟨M₁, hM₁_c⟩ := ((D.tendsto_F_initPair_compl_zero heq6).eventually
    (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ε_err / 10)))).exists
  obtain ⟨τ, hτ_pos, hτ_c⟩ := exists_marginSet_compl_le F (3 * M₀) (by positivity : (0 : ℝ) < ε_err / 10)
  let L_f : ℝ := (m : ℝ) + 1
  have hLf_pos : 0 < L_f := by dsimp [L_f]; positivity
  let σ : ℝ := min (ε_err / (10 * L_f)) (τ / 4)
  have hσ_pos : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ_le_τ : 2 * σ ≤ τ / 2 := by linarith [min_le_right (ε_err / (10 * L_f)) (τ / 4)]
  have hLf_σ : L_f * σ ≤ ε_err / 10 := by
    calc L_f * σ ≤ L_f * (ε_err / (10 * L_f)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hLf_pos.le
      _ = ε_err / 10 := by field_simp [hLf_pos.ne']
  obtain ⟨κ₁, hκ₁_pos, _, huc₁⟩ := exists_codeShift_pe_uc_radius L₁ M₀ ((M : ℝ) + 2) hσ_pos
  obtain ⟨κ₂, hκ₂_pos, _, huc₂⟩ := exists_codeShift_pe_uc_radius L₂ M₀ ((M : ℝ) + 2) hσ_pos
  let κ : ℝ := min (((M : ℝ) + 1)⁻¹ / 4) (min κ₁ κ₂)
  have hκ_pos : 0 < κ := lt_min (by positivity) (lt_min hκ₁_pos hκ₂_pos)
  have hκ_le_half : κ ≤ ((M : ℝ) + 1)⁻¹ / 4 := min_le_left _ _
  have hκ_le1 : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_le2 : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let K_b : ℝ := max ((M : ℝ) + 1) ((M₁ : ℝ) + 1)
  let K_init : ℝ := (M₁ : ℝ) + 1
  let K_δ1 : ℝ := |L₁.multiplier| * ((M₁ : ℝ) + 1)
  let K_δ2 : ℝ := |L₂.multiplier| * ((M₁ : ℝ) + 1)
  let C_T1 : ℝ := max 1 (2 * |L₁.multiplier| * K_b ^ 2)
  let C_T2 : ℝ := max 1 (2 * |L₂.multiplier| * K_b ^ 2)
  let C_err1 : ℝ := |L₁.multiplier| * K_b * (K_b + K_init * K_δ1)
  let C_err2 : ℝ := |L₂.multiplier| * K_b * (K_b + K_init * K_δ2)
  let C_1_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err1)
  let C_1_2 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err2)
  let χ_lo : ℝ := expBin (-(M₁ : ℤ))
  let χ_hi : ℝ := expBin (M₁ : ℤ)
  have hχlo_pos : 0 < χ_lo := expBin_pos _
  have hlim_j1 : Tendsto (fun j : ℕ => Real.exp (-(858 / 1000) * χ_lo * (j : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => -((858 / 1000) * χ_lo) * (j : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    exact (Real.tendsto_exp_atBot.comp h1).congr fun j => by dsimp only [Function.comp_apply]; congr 1; ring
  obtain ⟨j₁, hj₁_11, hj₁_12, hj₁_21, hj₁_22⟩ : ∃ j₁ : ℕ,
      (C_T1 * (L₁.scale * M_d1) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1_1 * Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2 ∧
      (C_T1 * (L₁.scale * M_d1) * (C_1_1 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) * Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2 ∧
      (C_T2 * (L₂.scale * M_d2) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1_2 * Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2 ∧
      (C_T2 * (L₂.scale * M_d2) * (C_1_2 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) * Real.exp (-(858 / 1000) * χ_lo * (j₁ : ℝ)) ≤ 1 / 2 := by
    have e1 := (by simpa only [mul_zero] using hlim_j1.const_mul ((C_T1 * (L₁.scale * M_d1) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1_1) :
        Tendsto (fun j : ℕ => ((C_T1 * (L₁.scale * M_d1) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1_1) *
          Real.exp (-(858 / 1000) * χ_lo * (j : ℝ))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have e2 := (by simpa only [mul_zero] using hlim_j1.const_mul (C_T1 * (L₁.scale * M_d1) * (C_1_1 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) :
        Tendsto (fun j : ℕ => (C_T1 * (L₁.scale * M_d1) * (C_1_1 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) *
          Real.exp (-(858 / 1000) * χ_lo * (j : ℝ))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have e3 := (by simpa only [mul_zero] using hlim_j1.const_mul ((C_T2 * (L₂.scale * M_d2) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1_2) :
        Tendsto (fun j : ℕ => ((C_T2 * (L₂.scale * M_d2) / (1 - Real.exp (-(719 / 1000) * χ_lo))) * C_1_2) *
          Real.exp (-(858 / 1000) * χ_lo * (j : ℝ))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have e4 := (by simpa only [mul_zero] using hlim_j1.const_mul (C_T2 * (L₂.scale * M_d2) * (C_1_2 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) :
        Tendsto (fun j : ℕ => (C_T2 * (L₂.scale * M_d2) * (C_1_2 + ((M : ℝ) + 1)) / (1 - Real.exp (-(858 / 1000) * χ_lo))) *
          Real.exp (-(858 / 1000) * χ_lo * (j : ℝ))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨j, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
    exact ⟨j, h1, h2, h3, h4⟩
  let L_step1 : ℝ := (4 + L₁.scale * M_d1) * (1 + ((M : ℝ) + 1))
  let L_step2 : ℝ := (4 + L₂.scale * M_d2) * (1 + ((M : ℝ) + 1))
  let C_nl1 : ℝ := C_T1 * (L₁.scale * M_d1) / (1 - Real.exp (-(719 / 1000) * χ_lo))
  let C_nl2 : ℝ := C_T2 * (L₂.scale * M_d2) / (1 - Real.exp (-(719 / 1000) * χ_lo))
  have hlim_J : Tendsto (fun J : ℕ => Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => -((717 / 1000) * χ_lo) * (J : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    exact (Real.tendsto_exp_atBot.comp h1).congr fun J => by dsimp only [Function.comp_apply]; congr 1; ring
  obtain ⟨J, hj₁J, hJ1, hJ2⟩ : ∃ J : ℕ, j₁ ≤ J ∧
      L_step1 ^ j₁ * (2 * C_T1) * ((C_nl1 * C_1_1 ^ 2 + ((M : ℝ) + 1)) * Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) < κ / 2 ∧
      L_step2 ^ j₁ * (2 * C_T2) * ((C_nl2 * C_1_2 ^ 2 + ((M : ℝ) + 1)) * Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) < κ / 2 := by
    have e0 := eventually_ge_atTop j₁
    have e1 := (by simpa only [mul_zero] using hlim_J.const_mul (L_step1 ^ j₁ * (2 * C_T1) * (C_nl1 * C_1_1 ^ 2 + ((M : ℝ) + 1))) :
        Tendsto (fun J : ℕ => (L_step1 ^ j₁ * (2 * C_T1) * (C_nl1 * C_1_1 ^ 2 + ((M : ℝ) + 1))) *
          Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < κ / 2))
    have e2 := (by simpa only [mul_zero] using hlim_J.const_mul (L_step2 ^ j₁ * (2 * C_T2) * (C_nl2 * C_1_2 ^ 2 + ((M : ℝ) + 1))) :
        Tendsto (fun J : ℕ => (L_step2 ^ j₁ * (2 * C_T2) * (C_nl2 * C_1_2 ^ 2 + ((M : ℝ) + 1))) *
          Real.exp (-(717 / 1000) * χ_lo * (J : ℝ))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < κ / 2))
    obtain ⟨J, h0, h1, h2⟩ := (e0.and (e1.and e2)).exists
    exact ⟨J, h0, by linarith, by linarith⟩
  let B_η1 : ℝ := L_step1 ^ j₁ * (2 * C_T1) * (2 * C_err1 * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) + 1
  let B_η2 : ℝ := L_step2 ^ j₁ * (2 * C_T2) * (2 * C_err2 * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) + 1
  have hB1_pos : 0 < B_η1 := by
    have : 0 < L₁.scale * M_d1 := mul_pos L₁.scale_pos (by linarith)
    dsimp [B_η1, L_step1, C_T1, C_err1, K_b, K_init, K_δ1]; positivity
  have hB2_pos : 0 < B_η2 := by
    have : 0 < L₂.scale * M_d2 := mul_pos L₂.scale_pos (by linarith)
    dsimp [B_η2, L_step2, C_T2, C_err2, K_b, K_init, K_δ2]; positivity
  let η : ℝ := min (min 1 (ε_err / 10)) (min (κ / (4 * B_η1)) (κ / (4 * B_η2)))
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_ε : η ≤ ε_err / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : L_step1 ^ j₁ * (2 * C_T1) * (2 * C_err1 * η * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) < κ / 2 := by
    have hle : η ≤ κ / (4 * B_η1) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : L_step1 ^ j₁ * (2 * C_T1) * (2 * C_err1 * η * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) =
        (B_η1 - 1) * η := by dsimp [B_η1]; ring
    rw [hmul]
    calc (B_η1 - 1) * η ≤ B_η1 * η := by nlinarith only [hη_pos]
      _ ≤ B_η1 * (κ / (4 * B_η1)) := mul_le_mul_of_nonneg_left hle hB1_pos.le
      _ = κ / 4 := by field_simp [hB1_pos.ne']
      _ < κ / 2 := by linarith only [hκ_pos]
  have hη2 : L_step2 ^ j₁ * (2 * C_T2) * (2 * C_err2 * η * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) < κ / 2 := by
    have hle : η ≤ κ / (4 * B_η2) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : L_step2 ^ j₁ * (2 * C_T2) * (2 * C_err2 * η * Real.exp ((2 / 1000) * χ_hi * (J : ℝ))) =
        (B_η2 - 1) * η := by dsimp [B_η2]; ring
    rw [hmul]
    calc (B_η2 - 1) * η ≤ B_η2 * η := by nlinarith only [hη_pos]
      _ ≤ B_η2 * (κ / (4 * B_η2)) := mul_le_mul_of_nonneg_left hle hB2_pos.le
      _ = κ / 4 := by field_simp [hB2_pos.ne']
      _ < κ / 2 := by linarith only [hκ_pos]
  obtain ⟨δ₀, hδ₀_pos, hP_ex⟩ := D.exists_perturbed_map_tv_eq7 heq6 t hη_pos hη_le1
  let δ_req : ℝ := min δ₀ (((M₁ : ℝ) + 1) * Real.exp ((1001 / 1000) * χ_hi * ((J : ℝ) + 1)))⁻¹
  have hδ_req_pos : 0 < δ_req := lt_min hδ₀_pos (by positivity)
  have hlim_exp : Tendsto (fun R : ℕ => Real.exp (-(R : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℕ => -(1 : ℝ) * (R : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    exact (Real.tendsto_exp_atBot.comp h1).congr fun R => by dsimp only [Function.comp_apply]; congr 1; ring
  obtain ⟨R_nat, hR_lt⟩ := (hlim_exp.eventually (Iio_mem_nhds hδ_req_pos)).exists
  let r_q : ℚ := (R_nat : ℚ)
  let r : ℝ := (r_q : ℝ)
  have hr_eq : Real.exp (-r) = Real.exp (-(R_nat : ℝ)) := by dsimp [r, r_q]; simp
  obtain ⟨P, Ω_good, hPm, hΩm, hPtv, hΩc, hΩgood⟩ :=
    hP_ex (Real.exp (-r)) (Real.exp_pos _) (hr_eq.symm ▸ hR_lt.trans_le (min_le_left _ _))
  have hr_small : Real.exp (-r) < (((M₁ : ℝ) + 1) * Real.exp ((1001 / 1000) * χ_hi * ((J : ℝ) + 1)))⁻¹ :=
    hr_eq.symm ▸ hR_lt.trans_le (min_le_right _ _)
  let Φ : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
    fun p => (codeToFund γ (codeHeightShift r p.1), codeToFund γ (codeHeightShift r p.2))
  have hΦm : Measurable Φ :=
    ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (measurable_const.prodMk measurable_fst))).prodMk
      ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (measurable_const.prodMk measurable_snd)))
  have hΦ_inv : F.μ.map Φ = F.μ := F.height_inv r_q
  let G_M : Set (CrossingCode × CrossingCode) := UnstPair γ L₁ L₂ t M
  let G_M' : Set (CrossingCode × CrossingCode) := UnstPair γ L₁ L₂ t M'
  let M_set : Set (CrossingCode × CrossingCode) := MarginSet γ (3 * M₀) τ
  have hGM_m : MeasurableSet G_M := measurableSet_unstPair γ L₁ L₂ t M
  have hGM'_m : MeasurableSet G_M' := measurableSet_unstPair γ L₁ L₂ t M'
  have hMm : MeasurableSet M_set := measurableSet_marginSet γ (3 * M₀) τ
  let E_good : Set (CrossingCode × CrossingCode) :=
    Ω_good ∩ D.InitPair M₁ ∩ (Φ ⁻¹' G_M) ∩ ((Φ ∘ P) ⁻¹' G_M') ∩ ((Φ ∘ P) ⁻¹' M_set)
  have hEg_m : MeasurableSet E_good :=
    (((hΩm.inter (D.measurableSet_initPair M₁)).inter (hΦm hGM_m)).inter ((hΦm.comp hPm) hGM'_m)).inter
      ((hΦm.comp hPm) hMm)
  have hpt_good : ∀ p ∈ E_good,
      ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ≤
      ENNReal.ofReal (f m (pairPE (Φ (P p)))) + ENNReal.ofReal (ε_err / 10) := by
    rintro p ⟨⟨⟨⟨hpΩ, hpInit⟩, hpGM⟩, hp'GM'⟩, hp'Mar⟩
    obtain ⟨n_p, u_p, z₁, z'₁, z₂, z'₂, W, W', hp_ev, _, hu_eq, hW_eq,
      hp1_i, hp'1_i, hz₁, hz'₁, hW_i, hW'_i, hz₂, hz'₂, hW_lbl, hW'_lbl,
      hW_reg, hW'_reg, _, _, hp2_eq, hp'2_eq, heq7_z1, heq7_E1, heq7_z2, heq7_E2⟩ := hΩgood p hpΩ
    simp only [InitPair, mem_iUnion, Finset.mem_Icc] at hpInit
    obtain ⟨k₁, hk₁_m, k₂, hk₂_m, hp1_init, hp2_init⟩ := hpInit
    simp only [mem_preimage, G_M, UnstPair, mem_iUnion, Finset.mem_Icc] at hpGM
    obtain ⟨k'₁, _, k'₂, _, hq1_unst, hq2_unst⟩ := hpGM
    simp only [mem_preimage, Function.comp_apply, G_M', UnstPair, mem_iUnion, Finset.mem_Icc] at hp'GM'
    obtain ⟨k''₁, hk''₁_m, k''₂, hk''₂_m, hq'1_unst, hq'2_unst⟩ := hp'GM'
    simp only [mem_preimage, Function.comp_apply, M_set, MarginSet, mem_iInter] at hp'Mar
    have hp'1_reg_lbl : labelCodeOf (P p).1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
        IsRegCode γ (P p).1 := by
      have hreg_cf : IsRegCode γ (codeToFund γ (codeHeightShift r (P p).1)) := hq'1_unst.2.1
      have hlbl_cf : labelCodeOf (codeToFund γ (codeHeightShift r (P p).1)) =
          (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := hq'1_unst.1
      have hne_sent : codeToFund γ (codeHeightShift r (P p).1) ≠ sentinelCode := by
        intro hsent; rw [hsent] at hreg_cf
        simp [IsRegCode, IsRegCodeAt, sentinelCode] at hreg_cf
      have hex_u : ∃! j : ℤ, codeShift γ j (codeHeightShift r (P p).1) ∈ fundDomCode γ := by
        by_contra hno
        have : codeToFund γ (codeHeightShift r (P p).1) = sentinelCode := by unfold codeToFund; simp [hno]
        exact hne_sent this
      have hcf_eq : codeToFund γ (codeHeightShift r (P p).1) =
          codeShift γ (Classical.choose hex_u.exists) (codeHeightShift r (P p).1) := by
        unfold codeToFund; simp only [hex_u, ↓reduceDIte]
      rw [hcf_eq] at hreg_cf hlbl_cf
      obtain ⟨X1, _, hX1L, hX1_enc, hX1_reg⟩ := crossing_of_isRegCode_label_2b L₁ hlbl_cf hreg_cf
      rcases X1 with ⟨L_x1, pt1, E1, Y1, br1⟩
      dsimp only at hX1L hX1_enc hX1_reg
      subst L_x1
      let X1' : LabeledCrossing γ := ⟨L₁, pt1, E1, Y1, br1⟩
      have hsh_lbl : labelCodeOf (codeHeightShift r (P p).1) =
          (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := by
        have h1 : ∀ m : ℕ, labelCodeOf ((codeShiftFwd γ)^[m] (codeHeightShift r (P p).1)) =
            labelCodeOf (codeHeightShift r (P p).1) := fun m => by
          induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
        have h2 : ∀ m : ℕ, labelCodeOf ((codeShiftBwd γ)^[m] (codeHeightShift r (P p).1)) =
            labelCodeOf (codeHeightShift r (P p).1) := fun m => by
          induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
        cases hk : Classical.choose hex_u.exists with
        | ofNat m => rw [hk] at hlbl_cf; exact (h1 m).symm.trans hlbl_cf
        | negSucc m => rw [hk] at hlbl_cf; exact (h2 (m + 1)).symm.trans hlbl_cf
      have hidx_p'1 : (codeHeightShift r (P p).1).2.2.2.1 < (codeSchedule γ (codeHeightShift r (P p).1).1).period := by
        have hb : (codeHeightShift r (P p).1).1 = L₁.schedule.isAlternating := congrArg Prod.fst hsh_lbl
        rw [hb, codeSchedule_eq_of_valid L₁.valid_schedule]
        change (P p).1.2.2.2.1 < L₁.schedule.period
        rw [hp'1_i]; exact (D.P n_p).i₁.isLt
      have hback : codeHeightShift r (P p).1 = (X1'.shiftDate (-(Classical.choose hex_u.exists))).encode := by
        rw [← codeShift_encode]
        rw [hX1_enc, ← codeShift_add_of_idx_lt _ hidx_p'1 (-(Classical.choose hex_u.exists)) (Classical.choose hex_u.exists),
          neg_add_cancel]; rfl
      have hreg_p'1_r : IsRegCode γ (codeHeightShift r (P p).1) := by
        rw [hback]; exact isRegCode_of_regular _ (isScheduleRegular_shiftDate (X := X1') hX1_reg _)
      have hinv_h : codeHeightShift (-r) (codeHeightShift r (P p).1) = (P p).1 := by
        rcases (P p).1 with ⟨b, A, a, i, pt, E, Y⟩
        simp only [codeHeightShift, smul_smul, ← Real.exp_add, neg_neg, add_neg_cancel, neg_add_cancel,
          Real.exp_zero, one_smul]
      have hres := isRegCode_codeHeightShift_3b4a4 L₁ hsh_lbl hreg_p'1_r (-r)
      rw [hinv_h] at hres
      exact ⟨hres.2, hres.1⟩
    have hd1_res : dist (projPE (approxUnstableFund γ t M₀ (Φ p).1)) (projPE (Φ (P p)).1) < σ :=
      single_side_approx_of_bins L₁ hMd1_ge hd1 hτ_pos hσ_pos hσ_le_τ hη_pos.le hη_le1 hj₁J hκ_le_half
        (Finset.mem_Icc.mpr hk₁_m) (Finset.mem_Icc.mpr hk''₁_m) hp1_init hq1_unst hq'1_unst rfl rfl
        hp'1_reg_lbl.1 hp'1_reg_lbl.2 (hp1_i.trans hp'1_i.symm) hz₁ hz'₁ heq7_z1 heq7_E1
        (fun j hj => (hp'Mar j hj).1)
        (fun j hj u₁ u₂ hl1 hl2 hi1 hi2 hR1 hR2 hd => huc₁ j hj u₁ u₂ hl1 hl2 hi1 hi2 hR1 hR2 (hd.trans_le hκ_le1))
        hM₀_pos hM₀_neg1 hr_small hj₁_11 hj₁_12 hJ1 hη1
    have hs2_eq : D.side2Act p = codeHeightShift u_p W := by
      rw [D.side2Act_eq_of_mem_pieceEvent hp_ev, hu_eq, hW_eq]
    rw [hs2_eq] at hp2_init
    obtain ⟨hreg_c2, hlbl_c2⟩ := isRegCode_codeHeightShift_3b4a4 L₂ hW_lbl hW_reg u_p
    obtain ⟨hreg_c'2, hlbl_c'2⟩ := isRegCode_codeHeightShift_3b4a4 L₂ hW'_lbl hW'_reg u_p
    have hq2_eq : (Φ p).2 = codeToFund γ (codeHeightShift r (codeHeightShift u_p W)) := by
      dsimp only [Φ]; rw [hp2_eq]
      exact codeToFund_codeHeightShift_codeToFund_3b4a4 L₂ hlbl_c2 hreg_c2 r
    have hq'2_eq : (Φ (P p)).2 = codeToFund γ (codeHeightShift r (codeHeightShift u_p W')) := by
      dsimp only [Φ]; rw [hp'2_eq]
      exact codeToFund_codeHeightShift_codeToFund_3b4a4 L₂ hlbl_c'2 hreg_c'2 r
    have hd2_res : dist (projPE (approxUnstableFund γ t M₀ (Φ p).2)) (projPE (Φ (P p)).2) < σ :=
      single_side_approx_of_bins L₂ hMd2_ge hd2 hτ_pos hσ_pos hσ_le_τ hη_pos.le hη_le1 hj₁J hκ_le_half
        (Finset.mem_Icc.mpr hk₂_m) (Finset.mem_Icc.mpr hk''₂_m) hp2_init hq2_unst hq'2_unst hq2_eq hq'2_eq
        hlbl_c'2 hreg_c'2 (hW_i.trans hW'_i.symm) hz₂ hz'₂ heq7_z2 heq7_E2
        (fun j hj => (hp'Mar j hj).2)
        (fun j hj u₁ u₂ hl1 hl2 hi1 hi2 hR1 hR2 hd => huc₂ j hj u₁ u₂ hl1 hl2 hi1 hi2 hR1 hR2 (hd.trans_le hκ_le2))
        hM₀_pos hM₀_neg2 hr_small hj₁_21 hj₁_22 hJ2 hη2
    have hdist_pair : dist (pairPE (ψ (Φ p))) (pairPE (Φ (P p))) < σ := by
      dsimp only [pairPE, ψ]; rw [Prod.dist_eq]; exact max_lt hd1_res hd2_res
    have hfl := hf_lip m (pairPE (ψ (Φ p))) (pairPE (Φ (P p)))
    have hle_real : f m (pairPE (ψ (Φ p))) ≤ f m (pairPE (Φ (P p))) + ε_err / 10 := by
      have : f m (pairPE (ψ (Φ p))) - f m (pairPE (Φ (P p))) ≤ L_f * σ :=
        (le_abs_self _).trans (hfl.trans (mul_le_mul_of_nonneg_left hdist_pair.le hLf_pos.le))
      linarith
    rw [← ENNReal.ofReal_add (hf0 m _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hbad_meas : F.μ ((Φ ⁻¹' G_M) \ E_good) ≤ F.μ G_M'ᶜ + ENNReal.ofReal (5 * (ε_err / 10)) := by
    have hsub : (Φ ⁻¹' G_M) \ E_good ⊆
        Ω_goodᶜ ∪ (D.InitPair M₁)ᶜ ∪ ((Φ ∘ P) ⁻¹' G_M'ᶜ) ∪ ((Φ ∘ P) ⁻¹' M_setᶜ) := by
      intro p ⟨hpG, hpnot⟩
      by_cases h1 : p ∈ Ω_good
      · by_cases h2 : p ∈ D.InitPair M₁
        · by_cases h3 : Φ (P p) ∈ G_M'
          · by_cases h4 : Φ (P p) ∈ M_set
            · exact absurd ⟨⟨⟨⟨h1, h2⟩, hpG⟩, h3⟩, h4⟩ hpnot
            · exact Or.inr h4
          · exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inl (Or.inl h1))
    have hm1 : F.μ Ω_goodᶜ ≤ ENNReal.ofReal (ε_err / 10) := hΩc.trans (ENNReal.ofReal_le_ofReal hη_le_ε)
    have hm2 : F.μ (D.InitPair M₁)ᶜ ≤ ENNReal.ofReal (ε_err / 10) := hM₁_c
    have hm3 : F.μ ((Φ ∘ P) ⁻¹' G_M'ᶜ) ≤ F.μ G_M'ᶜ + ENNReal.ofReal (ε_err / 10) := by
      change F.μ (P ⁻¹' (Φ ⁻¹' G_M'ᶜ)) ≤ _
      rw [← Measure.map_apply hPm (hΦm hGM'_m.compl)]
      calc (F.μ.map P) (Φ ⁻¹' G_M'ᶜ) ≤ F.μ (Φ ⁻¹' G_M'ᶜ) + ENNReal.ofReal η := (hPtv _ (hΦm hGM'_m.compl)).1
        _ = (F.μ.map Φ) G_M'ᶜ + ENNReal.ofReal η := by rw [Measure.map_apply hΦm hGM'_m.compl]
        _ ≤ F.μ G_M'ᶜ + ENNReal.ofReal (ε_err / 10) := by rw [hΦ_inv]; exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη_le_ε)
    have hm4 : F.μ ((Φ ∘ P) ⁻¹' M_setᶜ) ≤ ENNReal.ofReal (ε_err / 10) + ENNReal.ofReal (ε_err / 10) := by
      change F.μ (P ⁻¹' (Φ ⁻¹' M_setᶜ)) ≤ _
      rw [← Measure.map_apply hPm (hΦm hMm.compl)]
      calc (F.μ.map P) (Φ ⁻¹' M_setᶜ) ≤ F.μ (Φ ⁻¹' M_setᶜ) + ENNReal.ofReal η := (hPtv _ (hΦm hMm.compl)).1
        _ = (F.μ.map Φ) M_setᶜ + ENNReal.ofReal η := by rw [Measure.map_apply hΦm hMm.compl]
        _ ≤ ENNReal.ofReal (ε_err / 10) + ENNReal.ofReal (ε_err / 10) := by
            rw [hΦ_inv]; exact add_le_add hτ_c (ENNReal.ofReal_le_ofReal hη_le_ε)
    have hsum5 : ENNReal.ofReal (ε_err / 10) + ENNReal.ofReal (ε_err / 10) +
        (F.μ G_M'ᶜ + ENNReal.ofReal (ε_err / 10)) +
        (ENNReal.ofReal (ε_err / 10) + ENNReal.ofReal (ε_err / 10)) =
        F.μ G_M'ᶜ + ENNReal.ofReal (5 * (ε_err / 10)) := by
      have h5 : (5 : ℝ) * (ε_err / 10) = ε_err / 10 + ε_err / 10 + ε_err / 10 + ε_err / 10 + ε_err / 10 := by ring
      rw [h5, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      abel
    calc F.μ ((Φ ⁻¹' G_M) \ E_good)
        ≤ F.μ (Ω_goodᶜ ∪ (D.InitPair M₁)ᶜ ∪ ((Φ ∘ P) ⁻¹' G_M'ᶜ) ∪ ((Φ ∘ P) ⁻¹' M_setᶜ)) := measure_mono hsub
      _ ≤ F.μ Ω_goodᶜ + F.μ (D.InitPair M₁)ᶜ + F.μ ((Φ ∘ P) ⁻¹' G_M'ᶜ) + F.μ ((Φ ∘ P) ⁻¹' M_setᶜ) := by
          exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
      _ ≤ ENNReal.ofReal (ε_err / 10) + ENNReal.ofReal (ε_err / 10) +
          (F.μ G_M'ᶜ + ENNReal.ofReal (ε_err / 10)) +
          (ENNReal.ofReal (ε_err / 10) + ENNReal.ofReal (ε_err / 10)) :=
          add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4
      _ = F.μ G_M'ᶜ + ENNReal.ofReal (5 * (ε_err / 10)) := hsum5
  have hfm_of : Measurable (fun x => ENNReal.ofReal (f m x)) :=
    ENNReal.measurable_ofReal.comp (hf_cont m).measurable
  have hLHS : ∫⁻ x, ENNReal.ofReal (f m x) ∂((F.μ.restrict G_M).map (pairPE ∘ ψ)) =
      ∫⁻ p in Φ ⁻¹' G_M, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ := by
    have hcomp1 : Measurable (fun q => ENNReal.ofReal (f m (pairPE (ψ q)))) :=
      hfm_of.comp (measurable_pairPE.comp hψm)
    rw [lintegral_map hfm_of (measurable_pairPE.comp hψm)]
    change ∫⁻ q in G_M, ENNReal.ofReal (f m (pairPE (ψ q))) ∂F.μ = _
    conv_lhs => rw [← hΦ_inv]
    exact setLIntegral_map hGM_m hcomp1 hΦm
  have hEg_sub : E_good ⊆ Φ ⁻¹' G_M := fun _ h => h.1.1.2
  have hsplit : Φ ⁻¹' G_M = E_good ∪ ((Φ ⁻¹' G_M) \ E_good) := (Set.union_sdiff_cancel hEg_sub).symm
  have hdisj : Disjoint E_good ((Φ ⁻¹' G_M) \ E_good) := disjoint_sdiff_self_right
  have hRHS_tv : ∫⁻ p, ENNReal.ofReal (f m (pairPE (Φ (P p)))) ∂F.μ ≤
      ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + ENNReal.ofReal (ε_err / 10) := by
    have hg_m : Measurable (fun p => f m (pairPE (Φ p))) :=
      ((hf_cont m).measurable.comp measurable_pairPE).comp hΦm
    have h1 := lintegral_map_le_of_tv hPm (fun E hE => (hPtv E hE).1) hg_m (fun x => hf0 m _) (fun x => hf1 m _)
    have h2 : ∫⁻ p, ENNReal.ofReal (f m (pairPE (Φ p))) ∂F.μ =
        ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) := by
      have hcomp2 : Measurable (fun q => ENNReal.ofReal (f m (pairPE q))) :=
        hfm_of.comp measurable_pairPE
      rw [lintegral_map hfm_of measurable_pairPE]
      conv_rhs => rw [← hΦ_inv]
      exact (lintegral_map hcomp2 hΦm).symm
    rw [h2] at h1
    exact h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη_le_ε))
  rw [hLHS, hsplit, lintegral_union ((hΦm hGM_m).diff hEg_m) hdisj]
  have hpart1 : ∫⁻ p in E_good, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ ≤
      ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + ENNReal.ofReal (2 * (ε_err / 10)) := by
    calc ∫⁻ p in E_good, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ
        ≤ ∫⁻ p in E_good, (ENNReal.ofReal (f m (pairPE (Φ (P p)))) + ENNReal.ofReal (ε_err / 10)) ∂F.μ :=
          setLIntegral_mono' hEg_m hpt_good
      _ = (∫⁻ p in E_good, ENNReal.ofReal (f m (pairPE (Φ (P p)))) ∂F.μ) +
          (∫⁻ _ in E_good, ENNReal.ofReal (ε_err / 10) ∂F.μ) := lintegral_add_right _ measurable_const
      _ ≤ (∫⁻ p, ENNReal.ofReal (f m (pairPE (Φ (P p)))) ∂F.μ) + ENNReal.ofReal (ε_err / 10) := by
          refine add_le_add (setLIntegral_le_lintegral _ _) ?_
          rw [setLIntegral_const]
          calc ENNReal.ofReal (ε_err / 10) * F.μ E_good ≤ ENNReal.ofReal (ε_err / 10) * 1 := by
                gcongr; rw [← measure_univ (μ := F.μ)]; exact measure_mono (subset_univ _)
            _ = ENNReal.ofReal (ε_err / 10) := mul_one _
      _ ≤ (∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + ENNReal.ofReal (ε_err / 10)) +
          ENNReal.ofReal (ε_err / 10) := add_le_add hRHS_tv le_rfl
      _ = ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + ENNReal.ofReal (2 * (ε_err / 10)) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  have hpart2 : ∫⁻ p in (Φ ⁻¹' G_M) \ E_good, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ ≤
      F.μ G_M'ᶜ + ENNReal.ofReal (5 * (ε_err / 10)) := by
    calc ∫⁻ p in (Φ ⁻¹' G_M) \ E_good, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ
        ≤ ∫⁻ _ in (Φ ⁻¹' G_M) \ E_good, (1 : ℝ≥0∞) ∂F.μ :=
          setLIntegral_mono' ((hΦm hGM_m).diff hEg_m) fun p _ => ENNReal.ofReal_le_one.mpr (hf1 m _)
      _ = F.μ ((Φ ⁻¹' G_M) \ E_good) := by rw [setLIntegral_const, one_mul]
      _ ≤ F.μ G_M'ᶜ + ENNReal.ofReal (5 * (ε_err / 10)) := hbad_meas
  calc (∫⁻ p in E_good, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ) +
        (∫⁻ p in (Φ ⁻¹' G_M) \ E_good, ENNReal.ofReal (f m (pairPE (ψ (Φ p)))) ∂F.μ)
      ≤ (∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + ENNReal.ofReal (2 * (ε_err / 10))) +
        (F.μ G_M'ᶜ + ENNReal.ofReal (5 * (ε_err / 10))) := add_le_add hpart1 hpart2
    _ = ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + F.μ G_M'ᶜ + ENNReal.ofReal (7 * (ε_err / 10)) := by
        have h7 : ENNReal.ofReal (2 * (ε_err / 10)) + ENNReal.ofReal (5 * (ε_err / 10)) =
            ENNReal.ofReal (7 * (ε_err / 10)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        calc _ = ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + F.μ G_M'ᶜ +
              (ENNReal.ofReal (2 * (ε_err / 10)) + ENNReal.ofReal (5 * (ε_err / 10))) := by abel
          _ = _ := by rw [h7]
    _ ≤ ∫⁻ x, ENNReal.ofReal (f m x) ∂(F.μ.map pairPE) + F.μ G_M'ᶜ + ENNReal.ofReal ε_err :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith only [hε_err_pos]))

/-! ### 3. Main Stage 3b4a Theorem: Full `R_t`-Invariance of `F.μ` -/

/-- **Main Stage 3b4a Theorem**: for every fixed `t : ℝ`, `unstableShiftRaw γ t` is regular on
both coordinates `F.μ`-a.e., and `F.μ` is strictly invariant under the fundamental-domain
unstable-leaf flow `R_t`. -/
theorem F_unstableShiftFund_inv (D : GraphDecomp C) (hγ : 0 ≤ γ)
    (heq6 : ∀ᵐ x ∂C.σ_fin,
      matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) = x.2.2.2.2.2.2.1 ∧
      matApp (D.L_mat x) (normStableVel L₁.scale L₁.schedule x.1) = x.2.2.2.2.2.2.2 ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier)
    (t : ℝ) :
    (∀ᵐ p ∂F.μ, IsRegCode γ (unstableShiftRaw γ t p.1) ∧ IsRegCode γ (unstableShiftRaw γ t p.2)) ∧
    F.μ.map (fun p => (unstableShiftFund γ t p.1, unstableShiftFund γ t p.2)) = F.μ := by
  have : IsProbabilityMeasure F.μ := F.isProb
  have : BorelSpace (CrossingCodePE × CrossingCodePE) := borelSpace_pairPE
  let μ_PE : Measure (CrossingCodePE × CrossingCodePE) := F.μ.map pairPE
  have : IsProbabilityMeasure μ_PE :=
    ⟨by rw [Measure.map_apply measurable_pairPE MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let R_t : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
    fun p => (unstableShiftFund γ t p.1, unstableShiftFund γ t p.2)
  have hRt_m : Measurable R_t :=
    ((measurable_codeToFund γ).comp (measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_fst)).prodMk
      ((measurable_codeToFund γ).comp (measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_snd))
  let S_bad : Set (CrossingCodePE × CrossingCodePE) :=
    { y | ¬ (IsRegCode γ (recoverCode L₁ y.1) ∧ IsRegCode γ (recoverCode L₂ y.2) ∧
      recoverCode L₁ y.1 ∈ fundDomCode γ ∧ recoverCode L₂ y.2 ∈ fundDomCode γ) }
  have hSbad_m : MeasurableSet S_bad := by
    have hfst : Measurable (Prod.fst : CrossingCodePE × CrossingCodePE → CrossingCodePE) := measurable_fst
    have hsnd : Measurable (Prod.snd : CrossingCodePE × CrossingCodePE → CrossingCodePE) := measurable_snd
    have h1 := ((measurable_recoverCode L₁).comp hfst) (measurableSet_isRegCode γ)
    have h2 := ((measurable_recoverCode L₂).comp hsnd) (measurableSet_isRegCode γ)
    have h3 := ((measurable_recoverCode L₁).comp hfst) (measurableSet_fundDomCode γ)
    have h4 := ((measurable_recoverCode L₂).comp hsnd) (measurableSet_fundDomCode γ)
    exact (h1.inter (h2.inter (h3.inter h4))).compl
  have hSbad_null : μ_PE S_bad = 0 := by
    rw [Measure.map_apply measurable_pairPE hSbad_m]
    refine measure_mono_null (fun p hp => ?_) F.supp
    intro hsupp
    obtain ⟨hl1, hl2, hr1, hr2, hfd1, hfd2⟩ := hsupp
    have hr1_eq := recoverCode_projPE_of_regular L₁ hl1 hr1
    have hr2_eq := recoverCode_projPE_of_regular L₂ hl2 hr2
    exact hp ⟨by simpa [pairPE, hr1_eq] using hr1, by simpa [pairPE, hr2_eq] using hr2,
      by simpa [pairPE, hr1_eq] using hfd1, by simpa [pairPE, hr2_eq] using hfd2⟩
  have hstep_MM' : ∀ (M M' : ℕ), ∃ M₀ : ℕ,
      let ψ := fun q : CrossingCode × CrossingCode =>
        (approxUnstableFund γ t M₀ q.1, approxUnstableFund γ t M₀ q.2)
      F.μ { q ∈ UnstPair γ L₁ L₂ t M |
        ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2) ∧
          unstableShiftFund γ t q.1 = (ψ q).1 ∧ unstableShiftFund γ t q.2 = (ψ q).2) } ≤
        F.μ (UnstPair γ L₁ L₂ t M')ᶜ ∧
      ∀ U : Set (CrossingCodePE × CrossingCodePE), IsOpen U →
        ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) U ≤ μ_PE U + F.μ (UnstPair γ L₁ L₂ t M')ᶜ := by
    intro M M'
    obtain ⟨M₀, hopen⟩ := D.open_bound_approxUnstableFund hγ heq6 t M M'
    refine ⟨M₀, ?_, hopen⟩
    let ψ : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
      fun q => (approxUnstableFund γ t M₀ q.1, approxUnstableFund γ t M₀ q.2)
    have hψm : Measurable ψ :=
      ((measurable_approxUnstableFund γ t M₀).comp measurable_fst).prodMk
        ((measurable_approxUnstableFund γ t M₀).comp measurable_snd)
    have hsub : { q ∈ UnstPair γ L₁ L₂ t M |
        ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2) ∧
          unstableShiftFund γ t q.1 = (ψ q).1 ∧ unstableShiftFund γ t q.2 = (ψ q).2) } ⊆
        (UnstPair γ L₁ L₂ t M) ∩ ((pairPE ∘ ψ) ⁻¹' S_bad) := by
      rintro q ⟨hqM, hnot⟩
      refine ⟨hqM, ?_⟩
      by_contra hgood
      change ¬ ¬ (IsRegCode γ (recoverCode L₁ (projPE (approxUnstableFund γ t M₀ q.1))) ∧
        IsRegCode γ (recoverCode L₂ (projPE (approxUnstableFund γ t M₀ q.2))) ∧
        recoverCode L₁ (projPE (approxUnstableFund γ t M₀ q.1)) ∈ fundDomCode γ ∧
        recoverCode L₂ (projPE (approxUnstableFund γ t M₀ q.2)) ∈ fundDomCode γ) at hgood
      rw [not_not] at hgood
      obtain ⟨hreg_w1, hreg_w2, hfd_w1, hfd_w2⟩ := hgood
      simp only [UnstPair, mem_iUnion, Finset.mem_Icc] at hqM
      obtain ⟨k₁, _, k₂, _, hq1, hq2⟩ := hqM
      have hfd_of_rec : ∀ (L : RigidityLabel γ) (w : CrossingCode),
          labelCodeOf w = (L.schedule.isAlternating, L.scale, L.multiplier) →
          w.2.2.2.1 < L.schedule.period →
          recoverCode L (projPE w) ∈ fundDomCode γ → w ∈ fundDomCode γ := by
        intro L w hwl hwi hfd
        have hpe : projPE (recoverCode L (projPE w)) = projPE w := by
          dsimp only [recoverCode, projPE]
          have hfl : Nat.floor (max 0 (w.2.2.2.1 : ℝ)) % L.schedule.period = w.2.2.2.1 := by
            rw [max_eq_right (Nat.cast_nonneg _), Nat.floor_natCast, Nat.mod_eq_of_lt hwi]
          exact Prod.ext (congrArg (Nat.cast (R := ℝ)) hfl) (Prod.ext rfl rfl)
        refine ⟨by simpa [recoverCode, projPE] using hfd.1, fun m => ?_⟩
        have hwl' : labelCodeOf (recoverCode L (projPE w)) = labelCodeOf w := hwl.symm
        have hsh := (codeShift_eq_on_PE (γ := γ) hwl' hpe ((m + 1 : ℕ) : ℤ)).2
        have hE : ((codeShiftFwd γ)^[m + 1] (recoverCode L (projPE w))).2.2.2.2.2.1 =
            ((codeShiftFwd γ)^[m + 1] w).2.2.2.2.2.1 := congrArg (fun x => x.2.2) hsh
        rw [← hE]; exact hfd.2 m
      have happrox_lbl_idx : ∀ (L : RigidityLabel γ) (c : CrossingCode),
          labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) →
          IsRegCode γ c →
          labelCodeOf (approxUnstableFund γ t M₀ c) = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
          (approxUnstableFund γ t M₀ c).2.2.2.1 < L.schedule.period := fun L c hlc hrc => by
        obtain ⟨Xc, _, hXcL, hXc_enc, _⟩ := crossing_of_isRegCode_label_2b L hlc hrc
        rcases Xc with ⟨Lc, ptc, Ec, Yc, brc⟩
        dsimp only at hXcL hXc_enc
        subst Lc
        have hu_l : labelCodeOf (unstableShiftRaw γ t c) =
            (L.schedule.isAlternating, L.scale, L.multiplier) := by
          dsimp only [unstableShiftRaw]; rw [← hXc_enc]
          rcases L.valid_schedule with hs | hs <;>
            simp [revCrossingCode, labelCodeOf, stableShiftRaw, stableShiftRawAt, LabeledCrossing.encode, hs, SineSchedule.isAlternating]
        have hu_i : (unstableShiftRaw γ t c).2.2.2.1 < (codeSchedule γ (unstableShiftRaw γ t c).1).period := by
          have hb : (unstableShiftRaw γ t c).1 = L.schedule.isAlternating := congrArg Prod.fst hu_l
          rw [hb, codeSchedule_eq_of_valid L.valid_schedule]
          have hper : (if (stableShiftRaw γ t (revCrossingCode c)).1 then 2 else 1) = L.schedule.period := by
            have h1 : (stableShiftRaw γ t (revCrossingCode c)).1 = L.schedule.isAlternating := hb
            rw [h1]; rcases L.valid_schedule with hs | hs <;> simp [hs, SineSchedule.isAlternating, SineSchedule.period]
          change (((stableShiftRaw γ t (revCrossingCode c)).2.2.2.1 +
            (if (stableShiftRaw γ t (revCrossingCode c)).1 then 2 else 1) - 1) %
            (if (stableShiftRaw γ t (revCrossingCode c)).1 then 2 else 1)) < L.schedule.period
          rw [hper]; exact Nat.mod_lt _ L.schedule.period_pos
        have hsh_l : labelCodeOf (approxUnstableFund γ t M₀ c) =
            (L.schedule.isAlternating, L.scale, L.multiplier) := by
          have hf : ∀ m : ℕ, labelCodeOf ((codeShiftFwd γ)^[m] (unstableShiftRaw γ t c)) =
              labelCodeOf (unstableShiftRaw γ t c) := fun m => by
            induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
          have hb : ∀ m : ℕ, labelCodeOf ((codeShiftBwd γ)^[m] (unstableShiftRaw γ t c)) =
              labelCodeOf (unstableShiftRaw γ t c) := fun m => by
            induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
          dsimp only [approxUnstableFund]
          cases lastBelowOne γ M₀ (unstableShiftRaw γ t c) with
          | ofNat m => exact (hf m).trans hu_l
          | negSucc m => exact (hb (m + 1)).trans hu_l
        have hsh_i : (approxUnstableFund γ t M₀ c).2.2.2.1 < L.schedule.period := by
          have h1 := codeShift_idx_lt _ hu_i (lastBelowOne γ M₀ (unstableShiftRaw γ t c))
          have hb : (approxUnstableFund γ t M₀ c).1 = L.schedule.isAlternating := congrArg Prod.fst hsh_l
          dsimp only [approxUnstableFund] at hb ⊢
          rwa [hb, codeSchedule_eq_of_valid L.valid_schedule] at h1
        exact ⟨hsh_l, hsh_i⟩
      have hli1 := happrox_lbl_idx L₁ q.1 hq1.1 hq1.2.1
      have hli2 := happrox_lbl_idx L₂ q.2 hq2.1 hq2.2.1
      have hfd1_a : codeShift γ (lastBelowOne γ M₀ (unstableShiftRaw γ t q.1)) (unstableShiftRaw γ t q.1) ∈ fundDomCode γ :=
        hfd_of_rec L₁ (approxUnstableFund γ t M₀ q.1) hli1.1 hli1.2 hfd_w1
      have hfd2_a : codeShift γ (lastBelowOne γ M₀ (unstableShiftRaw γ t q.2)) (unstableShiftRaw γ t q.2) ∈ fundDomCode γ :=
        hfd_of_rec L₂ (approxUnstableFund γ t M₀ q.2) hli2.1 hli2.2 hfd_w2
      have hres1 := unstableShiftRaw_eq_of_recover_regular L₁ hq1.1 hq1.2.1 hfd1_a hreg_w1
      have hres2 := unstableShiftRaw_eq_of_recover_regular L₂ hq2.1 hq2.2.1 hfd2_a hreg_w2
      have hside_eq : ∀ (L : RigidityLabel γ) (c : CrossingCode),
          labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) →
          IsRegCode γ c → IsRegCode γ (unstableShiftRaw γ t c) →
          unstableShiftFund γ t c = recoverCode L (projPE (approxUnstableFund γ t M₀ c)) →
          unstableShiftFund γ t c = approxUnstableFund γ t M₀ c := fun L c hlc hrc hru huf => by
        rw [huf]
        obtain ⟨Xc, _, hXcL, hXc_enc, _⟩ := crossing_of_isRegCode_label_2b L hlc hrc
        rcases Xc with ⟨Lc, ptc, Ec, Yc, brc⟩
        dsimp only at hXcL hXc_enc
        subst Lc
        have hu_l : labelCodeOf (unstableShiftRaw γ t c) =
            (L.schedule.isAlternating, L.scale, L.multiplier) := by
          dsimp only [unstableShiftRaw]; rw [← hXc_enc]
          rcases L.valid_schedule with hs | hs <;>
            simp [revCrossingCode, labelCodeOf, stableShiftRaw, stableShiftRawAt, LabeledCrossing.encode, hs, SineSchedule.isAlternating]
        obtain ⟨Xu, _, hXuL, hXu_enc, hXu_reg⟩ := crossing_of_isRegCode_label_2b L hu_l hru
        rcases Xu with ⟨Lu, ptu, Eu, Yu, bru⟩
        dsimp only at hXuL hXu_enc hXu_reg
        subst Lu
        let Xu' : LabeledCrossing γ := ⟨L, ptu, Eu, Yu, bru⟩
        have hu_sh_lbl := (happrox_lbl_idx L c hlc hrc).1
        have hu_sh_reg : IsRegCode γ (approxUnstableFund γ t M₀ c) := by
          set k0 : ℤ := lastBelowOne γ M₀ (unstableShiftRaw γ t c)
          change IsRegCode γ (codeShift γ k0 (unstableShiftRaw γ t c))
          rw [← hXu_enc]
          change IsRegCode γ (codeShift γ k0 Xu'.encode)
          rw [codeShift_encode]
          exact isRegCode_of_regular _ (isScheduleRegular_shiftDate (X := Xu') hXu_reg k0)
        exact recoverCode_projPE_of_regular L hu_sh_lbl hu_sh_reg
      exact hnot ⟨hres1.1, hres2.1,
        hside_eq L₁ q.1 hq1.1 hq1.2.1 hres1.1 hres1.2,
        hside_eq L₂ q.2 hq2.1 hq2.2.1 hres2.1 hres2.2⟩
    refine (measure_mono hsub).trans ?_
    have hmap_eq : F.μ ((UnstPair γ L₁ L₂ t M) ∩ ((pairPE ∘ ψ) ⁻¹' S_bad)) =
        ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) S_bad := by
      rw [Measure.map_apply (measurable_pairPE.comp hψm) hSbad_m,
        Measure.restrict_apply ((measurable_pairPE.comp hψm) hSbad_m), inter_comm]
    rw [hmap_eq]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨U, hSU, hUo, hU_lt⟩ := S_bad.exists_isOpen_lt_add (μ := μ_PE) (measure_ne_top μ_PE S_bad) (ENNReal.coe_pos.mpr hε).ne'
    rw [hSbad_null, zero_add] at hU_lt
    calc ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) S_bad
        ≤ ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) U := measure_mono hSU
      _ ≤ μ_PE U + F.μ (UnstPair γ L₁ L₂ t M')ᶜ := hopen U hUo
      _ ≤ (ε : ℝ≥0∞) + F.μ (UnstPair γ L₁ L₂ t M')ᶜ := add_le_add hU_lt.le le_rfl
      _ = F.μ (UnstPair γ L₁ L₂ t M')ᶜ + (ε : ℝ≥0∞) := add_comm _ _
  have hae_reg : ∀ᵐ p ∂F.μ, IsRegCode γ (unstableShiftRaw γ t p.1) ∧ IsRegCode γ (unstableShiftRaw γ t p.2) := by
    have hM_null : ∀ M : ℕ, F.μ { q ∈ UnstPair γ L₁ L₂ t M |
        ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2)) } = 0 := fun M => by
      refine le_antisymm ?_ bot_le
      have hle : ∀ M' : ℕ, F.μ { q ∈ UnstPair γ L₁ L₂ t M |
          ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2)) } ≤
          F.μ (UnstPair γ L₁ L₂ t M')ᶜ := fun M' => by
        obtain ⟨M₀, hbad, _⟩ := hstep_MM' M M'
        have hsub' : { q ∈ UnstPair γ L₁ L₂ t M |
            ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2)) } ⊆
            { q ∈ UnstPair γ L₁ L₂ t M |
              ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2) ∧
                unstableShiftFund γ t q.1 = approxUnstableFund γ t M₀ q.1 ∧
                unstableShiftFund γ t q.2 = approxUnstableFund γ t M₀ q.2) } :=
          fun q ⟨hqM, hnot⟩ => ⟨hqM, fun h => hnot ⟨h.1, h.2.1⟩⟩
        exact (measure_mono hsub').trans hbad
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_F_unstPair_compl_zero F t)
        (Eventually.of_forall hle)
    have hunion_null : F.μ (⋃ M : ℕ, UnstPair γ L₁ L₂ t M)ᶜ = 0 := by
      have hlim := tendsto_measure_iUnion_atTop (μ := F.μ) (unstPair_mono γ L₁ L₂ t)
      have h0 := tendsto_F_unstPair_compl_zero F t
      have hsub : ∀ M : ℕ, F.μ (UnstPair γ L₁ L₂ t M)ᶜ = F.μ univ - F.μ (UnstPair γ L₁ L₂ t M) := fun M =>
        measure_compl (measurableSet_unstPair γ L₁ L₂ t M) (measure_ne_top F.μ _)
      simp_rw [hsub] at h0
      have htot : F.μ (⋃ M : ℕ, UnstPair γ L₁ L₂ t M) = F.μ univ := by
        have hlim2 := ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top F.μ univ))
        have heq0 : F.μ univ - F.μ (⋃ M : ℕ, UnstPair γ L₁ L₂ t M) = 0 := tendsto_nhds_unique hlim2 h0
        exact le_antisymm (measure_mono (subset_univ _)) (tsub_eq_zero_iff_le.mp heq0)
      rw [measure_compl (MeasurableSet.iUnion (measurableSet_unstPair γ L₁ L₂ t)) (measure_ne_top F.μ _),
        htot, tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) (measure_union_null hunion_null (measure_iUnion_null hM_null))
    by_cases hu : q ∈ ⋃ M : ℕ, UnstPair γ L₁ L₂ t M
    · obtain ⟨M, hM⟩ := mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨M, hM, hq⟩)
    · exact Or.inl hu
  have hopen_Rt : ∀ U : Set (CrossingCodePE × CrossingCodePE), IsOpen U →
      (F.μ.map (pairPE ∘ R_t)) U ≤ μ_PE U := fun U hU => by
    have hM_le : ∀ M : ℕ, ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ R_t)) U ≤ μ_PE U := fun M => by
      have hle : ∀ M' : ℕ, ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ R_t)) U ≤
          μ_PE U + 2 * F.μ (UnstPair γ L₁ L₂ t M')ᶜ := fun M' => by
        obtain ⟨M₀, hbad, hopen⟩ := hstep_MM' M M'
        let ψ : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
          fun q => (approxUnstableFund γ t M₀ q.1, approxUnstableFund γ t M₀ q.2)
        have hψm : Measurable ψ :=
          ((measurable_approxUnstableFund γ t M₀).comp measurable_fst).prodMk
            ((measurable_approxUnstableFund γ t M₀).comp measurable_snd)
        rw [Measure.map_apply (measurable_pairPE.comp hRt_m) hU.measurableSet,
          Measure.restrict_apply ((measurable_pairPE.comp hRt_m) hU.measurableSet)]
        have hsub : ((pairPE ∘ R_t) ⁻¹' U) ∩ UnstPair γ L₁ L₂ t M ⊆
            (((pairPE ∘ ψ) ⁻¹' U) ∩ UnstPair γ L₁ L₂ t M) ∪
            { q ∈ UnstPair γ L₁ L₂ t M |
              ¬ (IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2) ∧
                unstableShiftFund γ t q.1 = (ψ q).1 ∧ unstableShiftFund γ t q.2 = (ψ q).2) } := by
          rintro q ⟨hqU, hqM⟩
          by_cases hgood : IsRegCode γ (unstableShiftRaw γ t q.1) ∧ IsRegCode γ (unstableShiftRaw γ t q.2) ∧
              unstableShiftFund γ t q.1 = (ψ q).1 ∧ unstableShiftFund γ t q.2 = (ψ q).2
          · left; refine ⟨?_, hqM⟩
            have hEq : R_t q = ψ q := Prod.ext hgood.2.2.1 hgood.2.2.2
            simpa only [mem_preimage, Function.comp_apply, ← hEq] using hqU
          · exact Or.inr ⟨hqM, hgood⟩
        calc F.μ (((pairPE ∘ R_t) ⁻¹' U) ∩ UnstPair γ L₁ L₂ t M)
            ≤ F.μ (((pairPE ∘ ψ) ⁻¹' U) ∩ UnstPair γ L₁ L₂ t M) + F.μ (UnstPair γ L₁ L₂ t M')ᶜ :=
              (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
          _ = ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ ψ)) U + F.μ (UnstPair γ L₁ L₂ t M')ᶜ := by
              rw [Measure.map_apply (measurable_pairPE.comp hψm) hU.measurableSet,
                Measure.restrict_apply ((measurable_pairPE.comp hψm) hU.measurableSet)]
          _ ≤ (μ_PE U + F.μ (UnstPair γ L₁ L₂ t M')ᶜ) + F.μ (UnstPair γ L₁ L₂ t M')ᶜ :=
              add_le_add (hopen U hU) le_rfl
          _ = μ_PE U + 2 * F.μ (UnstPair γ L₁ L₂ t M')ᶜ := by
              rw [add_assoc, ← two_mul (F.μ (UnstPair γ L₁ L₂ t M')ᶜ)]
      have hlim : Tendsto (fun M' : ℕ => μ_PE U + 2 * F.μ (UnstPair γ L₁ L₂ t M')ᶜ) atTop (𝓝 (μ_PE U)) := by
        have h1 : Tendsto (fun M' : ℕ => (2 : ℝ≥0∞) * F.μ (UnstPair γ L₁ L₂ t M')ᶜ) atTop (𝓝 0) := by
          simpa only [mul_zero] using (ENNReal.Tendsto.const_mul (tendsto_F_unstPair_compl_zero F t) (Or.inr ENNReal.ofNat_ne_top))
        simpa only [add_zero] using tendsto_const_nhds.add h1
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)
    rw [Measure.map_apply (measurable_pairPE.comp hRt_m) hU.measurableSet]
    have hle_M : ∀ M : ℕ, F.μ ((pairPE ∘ R_t) ⁻¹' U) ≤ μ_PE U + F.μ (UnstPair γ L₁ L₂ t M)ᶜ := fun M => by
      have hsub : (pairPE ∘ R_t) ⁻¹' U ⊆
          (((pairPE ∘ R_t) ⁻¹' U) ∩ UnstPair γ L₁ L₂ t M) ∪ (UnstPair γ L₁ L₂ t M)ᶜ := fun q hq => by
        by_cases hM : q ∈ UnstPair γ L₁ L₂ t M
        · exact Or.inl ⟨hq, hM⟩
        · exact Or.inr hM
      calc F.μ ((pairPE ∘ R_t) ⁻¹' U)
          ≤ F.μ (((pairPE ∘ R_t) ⁻¹' U) ∩ UnstPair γ L₁ L₂ t M) + F.μ (UnstPair γ L₁ L₂ t M)ᶜ :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = ((F.μ.restrict (UnstPair γ L₁ L₂ t M)).map (pairPE ∘ R_t)) U + F.μ (UnstPair γ L₁ L₂ t M)ᶜ := by
            rw [Measure.map_apply (measurable_pairPE.comp hRt_m) hU.measurableSet,
              Measure.restrict_apply ((measurable_pairPE.comp hRt_m) hU.measurableSet)]
        _ ≤ μ_PE U + F.μ (UnstPair γ L₁ L₂ t M)ᶜ := add_le_add (hM_le M) le_rfl
    have hlim : Tendsto (fun M : ℕ => μ_PE U + F.μ (UnstPair γ L₁ L₂ t M)ᶜ) atTop (𝓝 (μ_PE U)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_F_unstPair_compl_zero F t)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle_M)
  have hpe_eq : F.μ.map (pairPE ∘ R_t) = μ_PE := by
    let ν : Measure (CrossingCodePE × CrossingCodePE) := F.μ.map (pairPE ∘ R_t)
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (measurable_pairPE.comp hRt_m) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hle_all : ∀ E : Set (CrossingCodePE × CrossingCodePE), MeasurableSet E → ν E ≤ μ_PE E := fun E _ => by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨U, hEU, hUo, hU_lt⟩ := E.exists_isOpen_lt_add (μ := μ_PE) (measure_ne_top μ_PE E) (ENNReal.coe_pos.mpr hε).ne'
      exact ((measure_mono hEU).trans (hopen_Rt U hUo)).trans hU_lt.le
    ext E hE
    have h1 := hle_all E hE
    have h2 := hle_all Eᶜ hE.compl
    have hsum1 : ν E + ν Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
    have hsum2 : μ_PE E + μ_PE Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
    refine le_antisymm h1 ?_
    have hne : ν Eᶜ ≠ ⊤ := measure_ne_top ν Eᶜ
    by_contra hlt; push Not at hlt
    have hadd : ν E + ν Eᶜ < μ_PE E + μ_PE Eᶜ := ENNReal.add_lt_add_of_lt_of_le hne hlt h2
    rw [hsum1, hsum2] at hadd; exact lt_irrefl 1 hadd
  refine ⟨hae_reg, ?_⟩
  let recPair : CrossingCodePE × CrossingCodePE → CrossingCode × CrossingCode :=
    Prod.map (recoverCode L₁) (recoverCode L₂)
  have hrec_m : Measurable recPair :=
    ((measurable_recoverCode L₁).comp measurable_fst).prodMk ((measurable_recoverCode L₂).comp measurable_snd)
  have hL : (F.μ.map (pairPE ∘ R_t)).map recPair = F.μ.map R_t := by
    rw [Measure.map_map hrec_m (measurable_pairPE.comp hRt_m)]
    refine Measure.map_congr ?_
    filter_upwards [ae_iff.mpr F.supp, hae_reg] with p hsupp ⟨hreg1, hreg2⟩
    obtain ⟨hl1, hl2, hr1, hr2, _, _⟩ := hsupp
    have hside : ∀ (L : RigidityLabel γ) (c : CrossingCode),
        labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) →
        IsRegCode γ c → IsRegCode γ (unstableShiftRaw γ t c) →
        recoverCode L (projPE (unstableShiftFund γ t c)) = unstableShiftFund γ t c := fun L c hlc hrc hru => by
      obtain ⟨Xc, _, hXcL, hXc_enc, _⟩ := crossing_of_isRegCode_label_2b L hlc hrc
      rcases Xc with ⟨Lc, ptc, Ec, Yc, brc⟩
      dsimp only at hXcL hXc_enc
      subst Lc
      have hu_lbl : labelCodeOf (unstableShiftRaw γ t c) =
          (L.schedule.isAlternating, L.scale, L.multiplier) := by
        dsimp only [unstableShiftRaw]; rw [← hXc_enc]
        rcases L.valid_schedule with hs | hs <;>
          simp [revCrossingCode, labelCodeOf, stableShiftRaw, stableShiftRawAt, LabeledCrossing.encode, hs, SineSchedule.isAlternating]
      obtain ⟨Xu, _, hXuL, hXu_enc, hXu_reg⟩ := crossing_of_isRegCode_label_2b L hu_lbl hru
      rcases Xu with ⟨Lu, ptu, Eu, Yu, bru⟩
      dsimp only at hXuL hXu_enc hXu_reg
      subst Lu
      let Xu' : LabeledCrossing γ := ⟨L, ptu, Eu, Yu, bru⟩
      obtain ⟨k, hk⟩ := exists_shiftDate_eq_codeToFund Xu' hXu_reg
      have huf : unstableShiftFund γ t c = (Xu'.shiftDate k).encode := by
        unfold unstableShiftFund; rw [← hXu_enc]; exact hk
      have huf_lbl : labelCodeOf (unstableShiftFund γ t c) =
          (L.schedule.isAlternating, L.scale, L.multiplier) := by
        rw [huf]
        have hf : ∀ m : ℕ, (LabeledCrossing.stepFwd^[m] Xu').label = L := fun m => by
          induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
        have hb : ∀ m : ℕ, (LabeledCrossing.stepBwd^[m] Xu').label = L := fun m => by
          induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
        have hl : (Xu'.shiftDate k).label = L := by
          cases k with | ofNat m => exact hf m | negSucc m => exact hb (m + 1)
        change ((Xu'.shiftDate k).label.schedule.isAlternating, (Xu'.shiftDate k).label.scale,
          (Xu'.shiftDate k).label.multiplier) = _
        rw [hl]
      have huf_reg : IsRegCode γ (unstableShiftFund γ t c) := by
        rw [huf]; exact isRegCode_of_regular _ (isScheduleRegular_shiftDate (X := Xu') hXu_reg k)
      exact recoverCode_projPE_of_regular L huf_lbl huf_reg
    exact Prod.ext (hside L₁ p.1 hl1 hr1 hreg1) (hside L₂ p.2 hl2 hr2 hreg2)
  have hR : μ_PE.map recPair = F.μ := by
    dsimp only [μ_PE]
    rw [Measure.map_map hrec_m measurable_pairPE]
    have hid : F.μ.map (recPair ∘ pairPE) = F.μ.map id := by
      refine Measure.map_congr ?_
      filter_upwards [ae_iff.mpr F.supp] with p hsupp
      obtain ⟨hl1, hl2, hr1, hr2, _, _⟩ := hsupp
      exact Prod.ext (recoverCode_projPE_of_regular L₁ hl1 hr1) (recoverCode_projPE_of_regular L₂ hl2 hr2)
    rw [hid, Measure.map_id]
  rw [← hL, hpe_eq, hR]

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
