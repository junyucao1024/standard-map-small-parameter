module

public import SmallParameterStandardMap.Excursions.R04
public import SmallParameterStandardMap.TwoPeak.R18.Step6d1_SignedSpeed

@[expose] public section

/-!
# `R18` Step 6d2: Elimination of `BadMix`, Limiting Width Identities & Splitting Alignment (`R04`, `R18` L81–96)

Eliminates mixed Oseledets components (`L.μ_K BadMix = 0`), establishes the `R04` excursion width
identities on any shift-invariant event `G ⊆ KLimPath`, proves `∫ limWm = (ℓ_* - ℓ) / 2 > 0`, and
aligns the limiting physical tangent direction on `{0 < limWp}` with `± E_dir` and on `{0 < limWm}`
with `± Y_dir`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Shift Invariance & Nullity of `BadMix` -/

private lemma measurable_shiftKLim : Measurable shiftKLim :=
  measurable_pi_iff.mpr fun t => measurable_pi_apply (X := fun _ : ℤ => KLimStep) (t + 1)
private lemma measurable_shiftKLimInv : Measurable shiftKLimInv :=
  measurable_pi_iff.mpr fun t => measurable_pi_apply (X := fun _ : ℤ => KLimStep) (t - 1)
private lemma shiftKLim_right_inv (w : KLimPath) : shiftKLim (shiftKLimInv w) = w := by
  funext t; dsimp only [shiftKLim, shiftKLimInv]; rw [add_sub_cancel_right]

private lemma tendsto_div_nat_of_succ_eq {a b : ℕ → ℝ} {d c : ℝ}
    (h : ∀ n : ℕ, a (n + 1) = b n + d) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 c) ↔
    Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 c) := by
  have hr1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' (eventually_ge_atTop 1 |>.mono fun n hn => ?_)
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; push_cast; field_simp [hnp.ne']
  have hr2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (hr1.inv₀ one_ne_zero).congr fun n => inv_div _ _
  have hz1 : Tendsto (fun n : ℕ => d / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz2 := hz1.comp (tendsto_add_atTop_nat 1)
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · have hcomb := ((ha.comp (tendsto_add_atTop_nat 1)).mul hr1).sub hz1
    rw [mul_one, sub_zero] at hcomb
    refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn => ?_)
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]; rw [h n]; field_simp [hnp.ne', hn1.ne']; ring
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hcomb := (hb.mul hr2).add hz2; rw [mul_one, add_zero] at hcomb
    refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn => ?_)
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]; rw [h n]; field_simp [hnp.ne', hn1.ne']

private lemma tendsto_limH_shift_iff (D_plus D_minus C₁ : ℝ) (w : KLimPath) (c : ℝ) :
    (Tendsto (fun n : ℕ => limH D_plus D_minus C₁ (shiftKLim w) (n : ℤ) / (n : ℝ)) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (n : ℤ) / (n : ℝ)) atTop (𝓝 c)) ∧
    (Tendsto (fun n : ℕ => limH D_plus D_minus C₁ (shiftKLim w) (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 c)) := by
  refine ⟨(tendsto_div_nat_of_succ_eq (d := limH D_plus D_minus C₁ w 1) fun n => by
      have hi := limH_iterate D_plus D_minus C₁ w 1 (n : ℤ)
      simp only [Function.iterate_one, Nat.cast_one, Nat.cast_add] at hi ⊢; linarith).symm,
    tendsto_div_nat_of_succ_eq (d := -limH D_plus D_minus C₁ w 1) fun n => by
      have hi := limH_iterate D_plus D_minus C₁ w 1 (-((n + 1 : ℕ) : ℤ))
      rw [Function.iterate_one, Nat.cast_one, show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by omega] at hi
      linarith⟩

lemma preimage_shiftKLim_BadMix (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    shiftKLim ⁻¹' BadMix D_plus D_minus C₁ hC = BadMix D_plus D_minus C₁ hC := by
  let S := limSys D_plus D_minus hC
  have hchar : ∀ w ∈ GoodLim D_plus D_minus C₁ hC,
      w ∈ BadMix D_plus D_minus C₁ hC ↔
        0 < S.chi (limX w 0) ∧
        Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (n : ℤ) / (n : ℝ))
          atTop (𝓝 (S.chi (limX w 0))) ∧
        Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (n : ℝ))
          atTop (𝓝 (S.chi (limX w 0))) := fun w hw => by
    obtain ⟨hnot, hbm⟩ := goodLim_rates hC hw
    refine ⟨fun h => ⟨h.2.1, hbm h⟩, fun ⟨hχ, hf, hb⟩ => ?_⟩
    by_contra hnot_mem
    obtain ⟨hf', hb'⟩ := hnot hnot_mem
    have h1 := tendsto_nhds_unique hf' hf
    have hb_neg : Tendsto (fun n : ℕ => limH D_plus D_minus C₁ w (-(n : ℤ)) / (-(n : ℝ)))
        atTop (𝓝 (-S.chi (limX w 0))) := hb.neg.congr fun n => by rw [div_neg]
    have h2 := tendsto_nhds_unique hb' hb_neg
    linarith
  ext w; simp only [mem_preimage]
  have hG_iff : shiftKLim w ∈ GoodLim D_plus D_minus C₁ hC ↔ w ∈ GoodLim D_plus D_minus C₁ hC := by
    simpa only [mem_preimage] using Set.ext_iff.mp (preimage_shiftKLim_GoodLim D_plus D_minus C₁ hC) w
  have hchi_shift : ∀ w ∈ GoodLim D_plus D_minus C₁ hC,
      S.chi (limX (shiftKLim w) 0) = S.chi (limX w 0) := fun w hw => by
    change S.chi (limX w 1) = S.chi (limX w 0)
    rw [hw.2.1 1, show S.orb (limX w 0) 1 = S.T (limX w 0) by rfl]
    exact S.chi_T_of_oseledetsSet hw.1
  constructor
  · intro hsh
    have hwG := hG_iff.mp hsh.1
    obtain ⟨hχ, hf, hb⟩ := (hchar (shiftKLim w) hsh.1).mp hsh
    rw [hchi_shift w hwG] at hχ hf hb
    exact (hchar w hwG).mpr ⟨hχ, (tendsto_limH_shift_iff _ _ _ _ _).1.mp hf,
      (tendsto_limH_shift_iff _ _ _ _ _).2.mp hb⟩
  · intro hw
    have hshG := hG_iff.mpr hw.1
    obtain ⟨hχ, hf, hb⟩ := (hchar w hw.1).mp hw
    refine (hchar (shiftKLim w) hshG).mpr ?_; rw [hchi_shift w hw.1]
    exact ⟨hχ, (tendsto_limH_shift_iff _ _ _ _ _).1.mpr hf,
      (tendsto_limH_shift_iff _ _ _ _ _).2.mpr hb⟩

private lemma measurePreserving_shift_cond {μ : Measure KLimPath} [IsProbabilityMeasure μ]
    (hsh : MeasurePreserving shiftKLim μ μ) (hinv_mp : MeasurePreserving shiftKLimInv μ μ)
    {G : Set KLimPath} (hG : MeasurableSet G) (hinv : shiftKLim ⁻¹' G = G) (hpos : μ G ≠ 0) :
    let μ_G := (μ G)⁻¹ • μ.restrict G
    IsProbabilityMeasure μ_G ∧
    MeasurePreserving shiftKLim μ_G μ_G ∧
    MeasurePreserving shiftKLimInv μ_G μ_G := by
  have hinv' : shiftKLimInv ⁻¹' G = G := by
    ext w; simp only [mem_preimage]
    have h1 := Set.ext_iff.mp hinv (shiftKLimInv w)
    simp only [mem_preimage, shiftKLim_right_inv] at h1; exact h1.symm
  have hrest : MeasurePreserving shiftKLim (μ.restrict G) (μ.restrict G) := by
    refine ⟨measurable_shiftKLim, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply measurable_shiftKLim hA,
      Measure.restrict_apply (hA.preimage measurable_shiftKLim), Measure.restrict_apply hA,
      show shiftKLim ⁻¹' A ∩ G = shiftKLim ⁻¹' (A ∩ G) by rw [preimage_inter, hinv],
      hsh.measure_preimage (hA.inter hG).nullMeasurableSet]
  have hrest_inv : MeasurePreserving shiftKLimInv (μ.restrict G) (μ.restrict G) := by
    refine ⟨measurable_shiftKLimInv, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply measurable_shiftKLimInv hA,
      Measure.restrict_apply (hA.preimage measurable_shiftKLimInv), Measure.restrict_apply hA,
      show shiftKLimInv ⁻¹' A ∩ G = shiftKLimInv ⁻¹' (A ∩ G) by rw [preimage_inter, hinv'],
      hinv_mp.measure_preimage (hA.inter hG).nullMeasurableSet]
  exact ⟨⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hpos (measure_ne_top μ G)]⟩,
    ⟨measurable_shiftKLim, Measure.ext fun A hA => by
      rw [Measure.map_apply measurable_shiftKLim hA, Measure.smul_apply, Measure.smul_apply,
        ← Measure.map_apply measurable_shiftKLim hA, hrest.map_eq]⟩,
    ⟨measurable_shiftKLimInv, Measure.ext fun A hA => by
      rw [Measure.map_apply measurable_shiftKLimInv hA, Measure.smul_apply, Measure.smul_apply,
        ← Measure.map_apply measurable_shiftKLimInv hA, hrest_inv.map_eq]⟩⟩

private lemma ae_cond_of_ae {μ : Measure KLimPath} {G : Set KLimPath} {P : KLimPath → Prop}
    (h : ∀ᵐ w ∂μ, P w) : ∀ᵐ w ∂((μ G)⁻¹ • μ.restrict G), P w := by
  rw [ae_iff] at h ⊢
  rw [Measure.smul_apply, smul_eq_mul]
  have h0 : (μ.restrict G) { w | ¬ P w } = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans h.le)
  rw [h0, mul_zero]

private lemma limH_nat_sum (D_plus D_minus C₁ : ℝ) (w : KLimPath) (n : ℕ) :
    limH D_plus D_minus C₁ w (n : ℤ) =
      ∑ j ∈ Finset.range n, limH D_plus D_minus C₁ (shiftKLim^[j] w) 1 := by
  induction n with
  | zero => simp [limH_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, limH_iterate D_plus D_minus C₁ w k 1,
      show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]; ring

private lemma limH_bwd_eq_neg_shift (D_plus D_minus C₁ : ℝ) (w : KLimPath) (n : ℕ) :
    limH D_plus D_minus C₁ (shiftKLim^[n] w) (-(n : ℤ)) =
      -limH D_plus D_minus C₁ w (n : ℤ) := by
  rw [limH_iterate D_plus D_minus C₁ w n (-(n : ℤ)), neg_add_cancel, limH_zero, zero_sub]

private lemma limH_neg_eq_neg_shiftInv (D_plus D_minus C₁ : ℝ) (w : KLimPath) (n : ℕ) :
    limH D_plus D_minus C₁ w (-(n : ℤ)) =
      -limH D_plus D_minus C₁ (shiftKLimInv^[n] w) (n : ℤ) := by
  have hid : shiftKLim^[n] (shiftKLimInv^[n] w) = w := by
    induction n generalizing w with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', shiftKLim_right_inv, ih]
  have h := limH_bwd_eq_neg_shift D_plus D_minus C₁ (shiftKLimInv^[n] w) n
  rwa [hid] at h
private lemma limH_birkhoff_sq_le {μ : Measure KLimPath}
    (hsh : MeasurePreserving shiftKLim μ μ) (D_plus D_minus C₁ : ℝ)
    (hH1_sq : Integrable (fun w => (limH D_plus D_minus C₁ w 1) ^ 2) μ) (n : ℕ) :
    Integrable (fun w => (limH D_plus D_minus C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ)) ^ 2) μ ∧
    (∫ w, (limH D_plus D_minus C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ)) ^ 2 ∂μ) ≤
      ∫ w, (limH D_plus D_minus C₁ w 1) ^ 2 ∂μ := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Integrable (fun w => (limH D_plus D_minus C₁ (shiftKLim^[j] w) 1) ^ 2) μ :=
    fun j _ => (hsh.iterate j).integrable_comp_of_integrable hH1_sq
  have hrhs_int := (integrable_finsetSum _ hterm).div_const ((n + 1 : ℕ) : ℝ)
  have hcs : ∀ w : KLimPath,
      (limH D_plus D_minus C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
        (∑ j ∈ Finset.range (n + 1), (limH D_plus D_minus C₁ (shiftKLim^[j] w) 1) ^ 2) /
          ((n + 1 : ℕ) : ℝ) := fun w => by
    rw [limH_nat_sum D_plus D_minus C₁ w (n + 1)]
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
      (f := fun j => limH D_plus D_minus C₁ (shiftKLim^[j] w) 1)
    rw [Finset.card_range] at hsq
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have hint_lhs : Integrable (fun w =>
      (limH D_plus D_minus C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ)) ^ 2) μ :=
    hrhs_int.mono' (((measurable_limH D_plus D_minus C₁ _).div_const _).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hcs w)
  refine ⟨hint_lhs, (integral_mono hint_lhs hrhs_int hcs).trans_eq ?_⟩
  rw [integral_div, integral_finsetSum _ hterm, Finset.sum_congr rfl fun j _ =>
    integral_comp_measurePreserving (g := fun w => (limH D_plus D_minus C₁ w 1) ^ 2)
      (hsh.iterate j) hH1_sq.aestronglyMeasurable,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne']

/-- Mixed Oseledets vectors have zero measure under `L.μ_K`. -/
theorem measure_BadMix_eq_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) :
    L.μ_K (BadMix D_plus D_minus L.C₁ hC) = 0 := by
  have := L.isProb_K
  let S := limSys D_plus D_minus hC
  let B := BadMix D_plus D_minus L.C₁ hC
  have hB_meas : MeasurableSet B := measurableSet_BadMix D_plus D_minus L.C₁ hC
  have hB_inv : shiftKLim ⁻¹' B = B := preimage_shiftKLim_BadMix D_plus D_minus L.C₁ hC
  by_contra hne0
  obtain ⟨hprob_B, hsh_B, hinv_B⟩ :=
    measurePreserving_shift_cond L.shift_mp L.shiftInv_mp hB_meas hB_inv hne0
  let μ_B : Measure KLimPath := (L.μ_K B)⁻¹ • L.μ_K.restrict B
  have hH1_sq_B : Integrable (fun w => (limH D_plus D_minus L.C₁ w 1) ^ 2) μ_B :=
    (L.integrable_H1_sq.restrict).smul_measure (ENNReal.inv_ne_top.mpr hne0)
  have hH1_B : Integrable (fun w => limH D_plus D_minus L.C₁ w 1) μ_B :=
    ((integrable_const (1 : ℝ)).add hH1_sq_B).mono'
      (measurable_limH D_plus D_minus L.C₁ 1).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|limH D_plus D_minus L.C₁ w 1| - 1),
          sq_abs (limH D_plus D_minus L.C₁ w 1)])
  let M_B : ℝ := ∫ w, (limH D_plus D_minus L.C₁ w 1) ^ 2 ∂μ_B
  have hMB_nn : 0 ≤ M_B := integral_nonneg fun _ => sq_nonneg _
  have hfwd_sq := limH_birkhoff_sq_le hsh_B D_plus D_minus L.C₁ hH1_sq_B
  have hbwd_sq : ∀ n : ℕ,
      Integrable (fun w => (limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℝ)) ^ 2) μ_B ∧
      (∫ w, (limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 ∂μ_B) ≤ M_B := fun n => by
    have heq : (fun w => (limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℝ)) ^ 2) =
        fun w => (limH D_plus D_minus L.C₁ (shiftKLimInv^[n + 1] w) ((n + 1 : ℕ) : ℤ) /
          ((n + 1 : ℕ) : ℝ)) ^ 2 := funext fun w => by rw [limH_neg_eq_neg_shiftInv, neg_div, neg_sq]
    rw [heq]; refine ⟨(hinv_B.iterate (n + 1)).integrable_comp_of_integrable (hfwd_sq n).1, ?_⟩
    rw [integral_comp_measurePreserving (g := fun w =>
      (limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ)) ^ 2)
      (hinv_B.iterate (n + 1)) (hfwd_sq n).1.aestronglyMeasurable]; exact (hfwd_sq n).2
  let avg (n : ℕ) (w : KLimPath) : ℝ :=
    (limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ) +
      limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ))) / ((n + 1 : ℕ) : ℝ)
  have havg_sq : ∀ n : ℕ, Integrable (fun w => (avg n w) ^ 2) μ_B ∧
      (∫ w, (avg n w) ^ 2 ∂μ_B) ≤ 4 * M_B := fun n => by
    have hpt : ∀ w, (avg n w) ^ 2 ≤
        2 * (limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ)) ^ 2 +
        2 * (limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 := fun w => by
      dsimp only [avg]; rw [add_div]; nlinarith [sq_nonneg
        (limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ) -
          limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℝ))]
    have hdom := ((hfwd_sq n).1.const_mul 2).add ((hbwd_sq n).1.const_mul 2)
    have hint := hdom.mono'
      ((((measurable_limH D_plus D_minus L.C₁ _).add (measurable_limH D_plus D_minus L.C₁ _)).div_const _).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt w)
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    dsimp only [Pi.add_apply]
    rw [integral_add ((hfwd_sq n).1.const_mul 2) ((hbwd_sq n).1.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith [(hfwd_sq n).2, (hbwd_sq n).2]
  have havg_zero : ∀ n : ℕ, (∫ w, avg n w ∂μ_B) = 0 := fun n => by
    have hf_int : Integrable (fun w => limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ)) μ_B := by
      simp_rw [limH_nat_sum D_plus D_minus L.C₁ _ (n + 1)]
      exact integrable_finsetSum _ fun j _ => (hsh_B.iterate j).integrable_comp_of_integrable hH1_B
    have hb_eq : (fun w => limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ))) =
        fun w => -limH D_plus D_minus L.C₁ (shiftKLimInv^[n + 1] w) ((n + 1 : ℕ) : ℤ) :=
      funext fun w => limH_neg_eq_neg_shiftInv D_plus D_minus L.C₁ w (n + 1)
    have hb_int : Integrable (fun w => limH D_plus D_minus L.C₁ w (-((n + 1 : ℕ) : ℤ))) μ_B := by
      rw [hb_eq]; exact ((hinv_B.iterate (n + 1)).integrable_comp_of_integrable hf_int).neg
    dsimp only [avg]
    rw [integral_div, integral_add hf_int hb_int, hb_eq, integral_neg,
      integral_comp_measurePreserving (g := fun w => limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ))
        (hinv_B.iterate (n + 1)) hf_int.aestronglyMeasurable, add_neg_cancel, zero_div]
  have hae_B : ∀ᵐ w ∂μ_B, w ∈ B := by
    rw [ae_iff]; simp only [μ_B, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
    right; change (L.μ_K.restrict B) Bᶜ = 0
    rw [Measure.restrict_apply hB_meas.compl, compl_inter_self, measure_empty]
  have havg_lim : ∀ᵐ w ∂μ_B, Tendsto (fun n => avg n w) atTop (𝓝 (2 * S.chi (limX w 0))) :=
    hae_B.mono fun w hw => by
      obtain ⟨hf, hb⟩ := (goodLim_rates hC hw.1).2 hw
      have hsum := (hf.comp (tendsto_add_atTop_nat 1)).add (hb.comp (tendsto_add_atTop_nat 1))
      rw [show S.chi (limX w 0) + S.chi (limX w 0) = 2 * S.chi (limX w 0) by ring] at hsum
      exact hsum.congr fun n => by dsimp only [Function.comp_apply, avg]; rw [add_div]
  obtain ⟨_, _, h2chi_int, htend⟩ := integrable_sq_and_tendsto_integral_of_ae_tendsto
    (by positivity : (0 : ℝ) ≤ 4 * M_B)
    (fun n => (((measurable_limH D_plus D_minus L.C₁ _).add
      (measurable_limH D_plus D_minus L.C₁ _)).div_const _).aestronglyMeasurable)
    ((S.measurable_chi.comp (measurable_limX 0)).const_mul 2).aestronglyMeasurable
    (fun n => (havg_sq n).1) (fun n => (havg_sq n).2) havg_lim
  have hzero_int : (∫ w, 2 * S.chi (limX w 0) ∂μ_B) = 0 :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (havg_zero n).symm)
  have hae_zero : (fun w => 2 * S.chi (limX w 0)) =ᵐ[μ_B] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun w => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (S.chi_nonneg (limX w 0))) h2chi_int).mp hzero_int
  have hae_false : ∀ᵐ w ∂μ_B, False := by
    filter_upwards [hae_B, hae_zero] with w hw h0
    change 2 * S.chi (limX w 0) = 0 at h0; linarith [hw.2.1]
  have hμ0 : μ_B Set.univ = 0 := by
    rw [ae_iff] at hae_false; simpa only [not_false_eq_true, Set.ofPred_true] using hae_false
  exact one_ne_zero (hprob_B.measure_univ.symm.trans hμ0)

/-! ## 2. Clean Shift-Invariant Set `CleanLim`, Width Measurability, and `R04` Consequences -/

noncomputable def CleanLim (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) : Set KLimPath :=
  GoodLim D_plus D_minus C₁ hC \ BadMix D_plus D_minus C₁ hC
lemma measurableSet_CleanLim (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    MeasurableSet (CleanLim D_plus D_minus C₁ hC) :=
  (measurableSet_GoodLim D_plus D_minus C₁ hC).diff (measurableSet_BadMix D_plus D_minus C₁ hC)
lemma preimage_shiftKLim_CleanLim (D_plus D_minus C₁ : ℝ) {C : ℝ} (hC : 0 < C) :
    shiftKLim ⁻¹' CleanLim D_plus D_minus C₁ hC = CleanLim D_plus D_minus C₁ hC := by
  rw [CleanLim, preimage_sdiff, preimage_shiftKLim_GoodLim, preimage_shiftKLim_BadMix]
lemma limSignedSpeed_shift_of_mem_CleanLim {D_plus D_minus C₁ C : ℝ} (hC : 0 < C)
    {w : KLimPath} (hw : w ∈ CleanLim D_plus D_minus C₁ hC) :
    limSignedSpeed D_plus D_minus hC (shiftKLim w) = limSignedSpeed D_plus D_minus hC w := by
  have hsh : shiftKLim w ∈ CleanLim D_plus D_minus C₁ hC := by
    rwa [← preimage_shiftKLim_CleanLim D_plus D_minus C₁ hC] at hw
  exact tendsto_nhds_unique ((goodLim_rates hC hsh.1).1 hsh.2).1
    ((tendsto_limH_shift_iff D_plus D_minus C₁ w _).1.mpr ((goodLim_rates hC hw.1).1 hw.2).1)
noncomputable def limWp (D_plus D_minus C₁ : ℝ) (w : KLimPath) : ℝ :=
  max 0 (⨅ i : ℕ, limH D_plus D_minus C₁ w (i + 1 : ℤ))
noncomputable def limWm (D_plus D_minus C₁ : ℝ) (w : KLimPath) : ℝ :=
  max 0 (⨅ i : ℕ, limH D_plus D_minus C₁ w (-(i + 1 : ℤ)))

private lemma measurable_ciInf_nat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => ⨅ i : ℕ, f i ω := by
  let B : Set Ω := { ω | BddBelow (Set.range fun i : ℕ => f i ω) }
  have hB_eq : B = ⋃ M : ℕ, ⋂ i : ℕ, { ω | -(M : ℝ) ≤ f i ω } := by
    ext ω; simp only [B, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨b, hb⟩; obtain ⟨M, hM⟩ := exists_nat_ge (-b)
      exact ⟨M, fun i => by linarith [hb ⟨i, rfl⟩]⟩
    · rintro ⟨M, hM⟩; exact ⟨-(M : ℝ), by rintro _ ⟨i, rfl⟩; exact hM i⟩
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (hf i)
  refine measurable_of_Ici fun a => ?_
  have hpre : (fun ω => ⨅ i : ℕ, f i ω) ⁻¹' Ici a =
      (B ∩ ⋂ i : ℕ, { ω | a ≤ f i ω }) ∪ (Bᶜ ∩ { _ω : Ω | a ≤ (0 : ℝ) }) := by
    ext ω; simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    by_cases hω : ω ∈ B
    · have hnot : ¬ ω ∈ Bᶜ := fun h => h hω
      simp only [hω, hnot, true_and, false_and, or_false]; exact le_ciInf_iff hω
    · have hmemc : ω ∈ Bᶜ := hω
      simp only [hω, hmemc, false_and, true_and, false_or]
      change a ≤ sInf (Set.range fun i : ℕ => f i ω) ↔ a ≤ 0
      rw [Real.sInf_of_not_bddBelow hω]
  rw [hpre]
  exact (hB_meas.inter (MeasurableSet.iInter fun i => measurableSet_le measurable_const (hf i))).union
    (hB_meas.compl.inter (MeasurableSet.const _))

lemma measurable_limWp (D_plus D_minus C₁ : ℝ) : Measurable (limWp D_plus D_minus C₁) :=
  measurable_const.max (measurable_ciInf_nat fun i => measurable_limH D_plus D_minus C₁ (i + 1 : ℤ))

lemma measurable_limWm (D_plus D_minus C₁ : ℝ) : Measurable (limWm D_plus D_minus C₁) :=
  measurable_const.max (measurable_ciInf_nat fun i => measurable_limH D_plus D_minus C₁ (-(i + 1 : ℤ)))

private lemma integrable_H1_Wp_Wm {μ : Measure KLimPath} [IsProbabilityMeasure μ]
    (hinv_mp : MeasurePreserving shiftKLimInv μ μ) (D_plus D_minus C₁ : ℝ)
    (hH1_sq : Integrable (fun w => (limH D_plus D_minus C₁ w 1) ^ 2) μ) :
    Integrable (fun w => limH D_plus D_minus C₁ w 1) μ ∧
    Integrable (limWp D_plus D_minus C₁) μ ∧
    Integrable (limWm D_plus D_minus C₁) μ := by
  have hH1 : Integrable (fun w => limH D_plus D_minus C₁ w 1) μ :=
    ((integrable_const (1 : ℝ)).add hH1_sq).mono'
      (measurable_limH D_plus D_minus C₁ 1).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|limH D_plus D_minus C₁ w 1| - 1),
          sq_abs (limH D_plus D_minus C₁ w 1)])
  have hHm1 : Integrable (fun w => limH D_plus D_minus C₁ w (-1)) μ := by
    have heq : (fun w => limH D_plus D_minus C₁ w (-1)) =
        fun w => -limH D_plus D_minus C₁ (shiftKLimInv w) 1 := funext fun w => by
      simpa [Function.iterate_one] using limH_neg_eq_neg_shiftInv D_plus D_minus C₁ w 1
    rw [heq]; exact (hinv_mp.integrable_comp_of_integrable hH1).neg
  have hW_bound : ∀ (f : ℕ → KLimPath → ℝ),
      (∀ w, 0 ≤ max 0 (⨅ i : ℕ, f i w) ∧ max 0 (⨅ i : ℕ, f i w) ≤ |f 0 w|) := fun f w => by
    refine ⟨le_max_left _ _, max_le (abs_nonneg _) ?_⟩
    by_cases hb : BddBelow (Set.range fun i : ℕ => f i w)
    · exact (ciInf_le hb 0).trans (le_abs_self _)
    · change sInf (Set.range fun i : ℕ => f i w) ≤ _
      rw [Real.sInf_of_not_bddBelow hb]; exact abs_nonneg _
  have hWp : Integrable (limWp D_plus D_minus C₁) μ :=
    hH1.abs.mono' (measurable_limWp D_plus D_minus C₁).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        have hb := hW_bound (fun i w => limH D_plus D_minus C₁ w (i + 1 : ℤ)) w
        dsimp only [limWp]; rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; simpa using hb.2)
  have hWm : Integrable (limWm D_plus D_minus C₁) μ :=
    hHm1.abs.mono' (measurable_limWm D_plus D_minus C₁).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        have hb := hW_bound (fun i w => limH D_plus D_minus C₁ w (-(i + 1 : ℤ))) w
        dsimp only [limWm]; rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; simpa using hb.2)
  exact ⟨hH1, hWp, hWm⟩

lemma ae_mem_CleanLim {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) :
    ∀ᵐ w ∂L.μ_K, w ∈ CleanLim D_plus D_minus L.C₁ hC := by
  have hg : ∀ᵐ w ∂L.μ_K, w ∈ GoodLim D_plus D_minus L.C₁ hC := by
    rw [L.μ_K_eq]
    exact (ae_map_iff L.measurable_limRec.aemeasurable
      (measurableSet_GoodLim D_plus D_minus L.C₁ hC)).mpr
      (L.ae_coupled.mono fun ω hω => ⟨hω.1, hω.2.2.1, hω.2.2.2.1, hω.2.2.2.2.1⟩)
  have hnb : ∀ᵐ w ∂L.μ_K, w ∉ BadMix D_plus D_minus L.C₁ hC := by
    rw [ae_iff]; simpa using measure_BadMix_eq_zero L
  filter_upwards [hg, hnb] with w h1 h2; exact ⟨h1, h2⟩

/-- `R04` crossing-width identity restricted to any pointwise `shiftKLim`-invariant event `G`. -/
theorem r04_on_invariant_set {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    {G : Set KLimPath} (hG : MeasurableSet G) (hinv : shiftKLim ⁻¹' G = G) :
    (∫ w in G, limWp D_plus D_minus L.C₁ w ∂L.μ_K) =
      ∫ w in G, max 0 (limSignedSpeed D_plus D_minus hC w) ∂L.μ_K ∧
    (∫ w in G, limWm D_plus D_minus L.C₁ w ∂L.μ_K) =
      ∫ w in G, max 0 (-limSignedSpeed D_plus D_minus hC w) ∂L.μ_K ∧
    (∫ w in G, limH D_plus D_minus L.C₁ w 1 ∂L.μ_K) =
      ∫ w in G, limSignedSpeed D_plus D_minus hC w ∂L.μ_K := by
  have := L.isProb_K
  let S := limSys D_plus D_minus hC
  by_cases hG0 : L.μ_K G = 0
  · simp [Measure.restrict_eq_zero.mpr hG0]
  obtain ⟨hprob_G, hsh_G, hinv_G⟩ :=
    measurePreserving_shift_cond L.shift_mp L.shiftInv_mp hG hinv hG0
  let μ_G : Measure KLimPath := (L.μ_K G)⁻¹ • L.μ_K.restrict G
  have hc_pos : 0 < (L.μ_K G).toReal := ENNReal.toReal_pos hG0 (measure_ne_top L.μ_K G)
  let P_G : StationarySL2Process :=
    { Ω := KLimPath, μ := μ_G, isProb := hprob_G, shift := shiftKLim, shift_mp := hsh_G
      stepMat := fun w => limitingPhysDeriv D_plus D_minus (limX w 0)
      det_one := Eventually.of_forall fun w => limitingPhysDeriv_det_one D_plus D_minus (limX w 0)
      stepBound := limStepBound L.C₁
      bound_ge_two := Eventually.of_forall fun w => limStepBoundAt_ge_two L.C₁ (limX w 0)
      norm_le_bound := ae_cond_of_ae L.norm_le_bound
      tailC := (L.μ_K G).toReal⁻¹ * (2 * max L.C₂ 1), tailc := 1
      tail_pos := ⟨by have := L.hC₂_pos; positivity, zero_lt_one⟩
      log_tail := fun t ht => by
        have hm : MeasurableSet { w : KLimPath | t < Real.log (limStepBound L.C₁ w) } :=
          measurableSet_lt measurable_const (Real.measurable_log.comp (measurable_limStepBound L.C₁))
        change (((L.μ_K G)⁻¹ • L.μ_K.restrict G) { w | t < Real.log (limStepBound L.C₁ w) }).toReal ≤ _
        rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          Measure.restrict_apply hm, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)).trans
            (L.log_tail t ht)) (inv_nonneg.mpr hc_pos.le) }
  have hH1_sq_G : Integrable (fun w => (limH D_plus D_minus L.C₁ w 1) ^ 2) μ_G :=
    (L.integrable_H1_sq.restrict).smul_measure (ENNReal.inv_ne_top.mpr hG0)
  obtain ⟨hH1_G, hWp_G, hWm_G⟩ := integrable_H1_Wp_Wm hinv_G D_plus D_minus L.C₁ hH1_sq_G
  have hchi_int_K : Integrable (fun w => S.chi (limX w 0)) L.μ_K :=
    (⟨measurable_limX 0, L.marg_zero⟩ :
      MeasurePreserving (fun w => limX w 0) L.μ_K (limitingMeasure C)).integrable_comp_of_integrable
      S.integrable_chi
  have hchi_G : Integrable (fun w => S.chi (limX w 0)) μ_G :=
    (hchi_int_K.restrict).smul_measure (ENNReal.inv_ne_top.mpr hG0)
  have hae_tend_G : ∀ᵐ w ∂μ_G,
      Tendsto (fun n : ℕ => limH D_plus D_minus L.C₁ w (n : ℤ) / (n : ℝ))
        atTop (𝓝 (limSignedSpeed D_plus D_minus hC w)) ∧
      Tendsto (fun n : ℕ => limH D_plus D_minus L.C₁ w (-(n : ℤ)) / (-(n : ℝ)))
        atTop (𝓝 (limSignedSpeed D_plus D_minus hC w)) :=
    (ae_cond_of_ae (ae_mem_CleanLim L)).mono fun w hw => (goodLim_rates hC hw.1).1 hw.2
  have hmean_G : (∫ w, limH D_plus D_minus L.C₁ w 1 ∂μ_G) =
      ∫ w, limSignedSpeed D_plus D_minus hC w ∂μ_G := by
    let M_G : ℝ := ∫ w, (limH D_plus D_minus L.C₁ w 1) ^ 2 ∂μ_G
    have hsq_n := limH_birkhoff_sq_le hsh_G D_plus D_minus L.C₁ hH1_sq_G
    obtain ⟨_, _, _, htend⟩ := integrable_sq_and_tendsto_integral_of_ae_tendsto
      (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ M_G)
      (fun n => ((measurable_limH D_plus D_minus L.C₁ _).div_const _).aestronglyMeasurable)
      (measurable_limSignedSpeed D_plus D_minus hC).aestronglyMeasurable
      (fun n => (hsq_n n).1) (fun n => (hsq_n n).2)
      (hae_tend_G.mono fun w hw => hw.1.comp (tendsto_add_atTop_nat 1))
    have hconst : ∀ n : ℕ, (∫ w, limH D_plus D_minus L.C₁ w ((n + 1 : ℕ) : ℤ) /
        ((n + 1 : ℕ) : ℝ) ∂μ_G) = ∫ w, limH D_plus D_minus L.C₁ w 1 ∂μ_G := fun n => by
      have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      simp_rw [limH_nat_sum D_plus D_minus L.C₁ _ (n + 1)]
      rw [integral_div, integral_finsetSum (Finset.range (n + 1))
        (f := fun j w => limH D_plus D_minus L.C₁ (shiftKLim^[j] w) 1)
        (fun j _ => (hsh_G.iterate j).integrable_comp_of_integrable hH1_G),
        Finset.sum_congr rfl fun j _ =>
          integral_comp_measurePreserving (g := fun w => limH D_plus D_minus L.C₁ w 1)
            (hsh_G.iterate j) hH1_G.aestronglyMeasurable,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hnp.ne']
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hconst n).symm) htend
  obtain ⟨hWp_eq, hWm_eq, _⟩ := stationaryExcursionLoss_proof P_G
    (limH D_plus D_minus L.C₁) (fun w => S.chi (limX w 0)) (limSignedSpeed D_plus D_minus hC)
    (limH_zero D_plus D_minus L.C₁) (limH_iterate D_plus D_minus L.C₁)
    (abs_limH_step_le D_plus D_minus L.C₁) hH1_G hchi_G
    (Eventually.of_forall (abs_limSignedSpeed_eq_chi D_plus D_minus hC))
    hae_tend_G hmean_G ⟨hWp_G, hWm_G⟩
  have hcancel : ∀ a b : ℝ, (L.μ_K G).toReal⁻¹ * a = (L.μ_K G).toReal⁻¹ * b → a = b :=
    fun a b h => mul_left_cancel₀ (inv_ne_zero hc_pos.ne') h
  simp only [P_G, μ_G, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hWp_eq hWm_eq hmean_G
  exact ⟨hcancel _ _ hWp_eq, hcancel _ _ hWm_eq, hcancel _ _ hmean_G⟩

/-- Exact limiting excursion widths `∫ limWp = (ℓ_* + ℓ) / 2`, `∫ limWm = (ℓ_* - ℓ) / 2 > 0`, and
Oseledets `± E_dir` / `± Y_dir` alignment on `{0 < limWp}` and `{0 < limWm}`. -/
theorem coupledLimitingLift_widths_and_splitting {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    let S := limSys D_plus D_minus hC
    let loss := ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2
    0 < loss ∧
    (∫ w, limSignedSpeed D_plus D_minus hC w ∂L.μ_K) = ℓ ∧
    (∫ w, limWp D_plus D_minus L.C₁ w ∂L.μ_K) =
      ((limitingMeanExponent D_plus D_minus C).toReal + ℓ) / 2 ∧
    (∫ w, limWm D_plus D_minus L.C₁ w ∂L.μ_K) = loss ∧
    (∀ᵐ w ∂L.μ_K, 0 < limWp D_plus D_minus L.C₁ w →
      0 < S.chi (limX w 0) ∧
      limSignedSpeed D_plus D_minus hC w = S.chi (limX w 0) ∧
      (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.E_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.E_dir (limX w 0))) ∧
    (∀ᵐ w ∂L.μ_K, 0 < limWm D_plus D_minus L.C₁ w →
      0 < S.chi (limX w 0) ∧
      limSignedSpeed D_plus D_minus hC w = -S.chi (limX w 0) ∧
      (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.Y_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.Y_dir (limX w 0))) := by
  have := L.isProb_K
  let S := limSys D_plus D_minus hC
  have hℓ_lt_real : ℓ < (limitingMeanExponent D_plus D_minus C).toReal := by
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (limitingMeanExponent_lt_top D_plus D_minus hC).ne).mpr hℓ_lt
    rwa [ENNReal.toReal_ofReal hℓ_nn] at hlt
  obtain ⟨hWp_u, hWm_u, hv_u⟩ := r04_on_invariant_set L MeasurableSet.univ rfl
  rw [Measure.restrict_univ] at hWp_u hWm_u hv_u
  have hv_eq_ℓ : (∫ w, limSignedSpeed D_plus D_minus hC w ∂L.μ_K) = ℓ :=
    hv_u.symm.trans L.integral_H1_eq
  have hchi_int : Integrable (fun w => S.chi (limX w 0)) L.μ_K :=
    (⟨measurable_limX 0, L.marg_zero⟩ :
      MeasurePreserving (fun w => limX w 0) L.μ_K (limitingMeasure C)).integrable_comp_of_integrable
      S.integrable_chi
  have hv_int : Integrable (limSignedSpeed D_plus D_minus hC) L.μ_K :=
    hchi_int.mono' (measurable_limSignedSpeed D_plus D_minus hC).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_limSignedSpeed_eq_chi])
  have hmp_int : Integrable (fun w => max 0 (limSignedSpeed D_plus D_minus hC w)) L.μ_K := (integrable_const 0).sup hv_int
  have hmn_int : Integrable (fun w => max 0 (-limSignedSpeed D_plus D_minus hC w)) L.μ_K := (integrable_const 0).sup hv_int.neg
  have hsum_chi : (∫ w, limWp D_plus D_minus L.C₁ w ∂L.μ_K) +
      (∫ w, limWm D_plus D_minus L.C₁ w ∂L.μ_K) = (limitingMeanExponent D_plus D_minus C).toReal := by
    rw [hWp_u, hWm_u, ← integral_add hmp_int hmn_int, limitingMeanExponent_toReal_eq_integral_chi]
    have hpt : (fun w => max 0 (limSignedSpeed D_plus D_minus hC w) +
        max 0 (-limSignedSpeed D_plus D_minus hC w)) = fun w => S.chi (limX w 0) := funext fun w => by
      rw [← abs_limSignedSpeed_eq_chi D_plus D_minus hC w]
      rcases le_total 0 (limSignedSpeed D_plus D_minus hC w) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), add_zero, abs_of_nonneg h]
      · rw [max_eq_left h, max_eq_right (by linarith), zero_add, abs_of_nonpos h]
    rw [hpt, ← L.marg_zero, integral_map (measurable_limX 0).aemeasurable
      (by rw [L.marg_zero]; exact S.measurable_chi.aestronglyMeasurable)]
  have hdiff_ℓ : (∫ w, limWp D_plus D_minus L.C₁ w ∂L.μ_K) -
      (∫ w, limWm D_plus D_minus L.C₁ w ∂L.μ_K) = ℓ := by
    rw [hWp_u, hWm_u, ← integral_sub hmp_int hmn_int]
    refine (congrArg (fun f => ∫ w, f w ∂L.μ_K) (funext fun w => ?_)).trans hv_eq_ℓ
    rcases le_total 0 (limSignedSpeed D_plus D_minus hC w) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  let Cl := CleanLim D_plus D_minus L.C₁ hC
  have hCl_meas := measurableSet_CleanLim D_plus D_minus L.C₁ hC
  have hCl_inv := preimage_shiftKLim_CleanLim D_plus D_minus L.C₁ hC
  let G_le := Cl ∩ { w | limSignedSpeed D_plus D_minus hC w ≤ 0 }
  let G_ge := Cl ∩ { w | 0 ≤ limSignedSpeed D_plus D_minus hC w }
  have hGle_meas : MeasurableSet G_le :=
    hCl_meas.inter (measurableSet_le (measurable_limSignedSpeed D_plus D_minus hC) measurable_const)
  have hGge_meas : MeasurableSet G_ge :=
    hCl_meas.inter (measurableSet_le measurable_const (measurable_limSignedSpeed D_plus D_minus hC))
  have hG_inv : ∀ P : ℝ → Prop, shiftKLim ⁻¹' (Cl ∩ { w | P (limSignedSpeed D_plus D_minus hC w) }) =
      Cl ∩ { w | P (limSignedSpeed D_plus D_minus hC w) } := fun P => by
    ext w; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
    have hiff : shiftKLim w ∈ Cl ↔ w ∈ Cl := by
      simpa only [mem_preimage] using Set.ext_iff.mp hCl_inv w
    refine ⟨fun ⟨hc, hp⟩ => ?_, fun ⟨hc, hp⟩ =>
      ⟨hiff.mpr hc, by rwa [limSignedSpeed_shift_of_mem_CleanLim hC hc]⟩⟩
    have hw := hiff.mp hc; rw [limSignedSpeed_shift_of_mem_CleanLim hC hw] at hp; exact ⟨hw, hp⟩
  obtain ⟨_, hWp_int, hWm_int⟩ :=
    integrable_H1_Wp_Wm L.shiftInv_mp D_plus D_minus L.C₁ L.integrable_H1_sq
  have hae_Wp_pos : ∀ᵐ w ∂L.μ_K, w ∈ G_le → limWp D_plus D_minus L.C₁ w = 0 :=
    (ae_restrict_iff' hGle_meas).mp ((integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => le_max_left 0 _) hWp_int.restrict).mp
      ((r04_on_invariant_set L hGle_meas (hG_inv (· ≤ 0))).1.trans
        (setIntegral_eq_zero_of_forall_eq_zero fun _ hw => max_eq_left hw.2)))
  have hae_Wm_pos : ∀ᵐ w ∂L.μ_K, w ∈ G_ge → limWm D_plus D_minus L.C₁ w = 0 :=
    (ae_restrict_iff' hGge_meas).mp ((integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => le_max_left 0 _) hWm_int.restrict).mp
      ((r04_on_invariant_set L hGge_meas (hG_inv (0 ≤ ·))).2.1.trans
        (setIntegral_eq_zero_of_forall_eq_zero fun _ hw => max_eq_left (neg_nonpos.mpr hw.2))))
  refine ⟨by linarith, hv_eq_ℓ, by linarith, by linarith, ?_, ?_⟩
  · filter_upwards [ae_mem_CleanLim L, hae_Wp_pos] with w hcl hle hwp
    have hv_pos : 0 < limSignedSpeed D_plus D_minus hC w := by
      by_contra hnot; push Not at hnot; exact hwp.ne' (hle ⟨hcl, hnot⟩)
    obtain ⟨hf, hb⟩ := (goodLim_rates hC hcl.1).1 hcl.2
    exact (limitingPhysDeriv_chi_and_splitting hC hcl.1.1 (limH_zero _ _ _ w) hcl.1.2.2.1
      (fun t => by rw [← hcl.1.2.1 t]; exact hcl.1.2.2.2 t) hf hb).2.2.1 hv_pos
  · filter_upwards [ae_mem_CleanLim L, hae_Wm_pos] with w hcl hge hwm
    have hv_neg : limSignedSpeed D_plus D_minus hC w < 0 := by
      by_contra hnot; push Not at hnot; exact hwm.ne' (hge ⟨hcl, hnot⟩)
    obtain ⟨hf, hb⟩ := (goodLim_rates hC hcl.1).1 hcl.2
    exact (limitingPhysDeriv_chi_and_splitting hC hcl.1.1 (limH_zero _ _ _ w) hcl.1.2.2.1
      (fun t => by rw [← hcl.1.2.1 t]; exact hcl.1.2.2.2 t) hf hb).2.2.2 hv_neg

end SmallParameterStandardMap.TwoPeak.R18
