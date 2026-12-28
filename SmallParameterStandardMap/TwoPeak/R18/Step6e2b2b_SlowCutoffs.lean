module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b2a2_UpperInjective
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2a2_WidthConvergence
public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b1b_PeakLevelShift

@[expose] public section

/-!
# `R18` Step 6e2b2b: Diagonal Slow Cutoffs `1 ≪ J_n ≪ D_n` (`R12` Eq. (1))

Constructs on any `CoupledLimitingLift` with strict exponent loss and any diverging cap
`R_cap : ℕ → ℝ` (`R_cap → ∞`) a strictly increasing subsequence `sub' : ℕ → ℕ` and slow cutoffs
`J_seq, D_seq : ℕ → ℝ` (`J_seq n = j_n`, `D_seq n = j_n ^ 2 ≤ R_cap (sub' n)`) satisfying:
1. `J_seq → ∞`, `D_seq → ∞`, `J_seq / D_seq → 0`.
2. `∫ |pairWidthBwd (H_{sub' n}) (J_seq n) - limWm| dℙ_inf → 0` and
   `(highPairMeas (SL (sub' n)) (J_seq n) univ).toReal → ((limitingMeanExponent - ℓ) / 2)`.
3. `lim_{d → ∞} limsup_{n → ∞} ∫⁻_{d < b_0 ≤ D_seq n} b_0 d(SL (sub' n)).ν = 0` (`R12` eq. (1)).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- Uniform upper bound `(pairMeas SL univ).toReal ≤ 5 + 24 * C₂` at any stage `SL`. -/
lemma pairMeas_univ_le_five_add {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    pairMeas SL univ ≤ ENNReal.ofReal (5 + 24 * C₂) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  have hH1_int : Integrable (fun x => max 0 (SL.H x 1)) SL.ν :=
    ((integrable_const (1 : ℝ)).add SL.integrable_H1_sq).mono'
      (measurable_const.max (SL.measurable_H 1)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; dsimp only [Pi.add_apply]
        have hsq : (max 0 (SL.H x 1)) ^ 2 ≤ (SL.H x 1) ^ 2 := by
          rcases le_total 0 (SL.H x 1) with h | h
          · rw [max_eq_right h]
          · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
        nlinarith [sq_nonneg (max 0 (SL.H x 1) - 1)])
  have hH1_le : ∫ x, max 0 (SL.H x 1) ∂SL.ν ≤ 5 + 24 * C₂ := by
    have hpt : ∀ x, max 0 (SL.H x 1) ≤ 1 + (SL.H x 1) ^ 2 := fun x => by
      have hsq : (max 0 (SL.H x 1)) ^ 2 ≤ (SL.H x 1) ^ 2 := by
        rcases le_total 0 (SL.H x 1) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
      nlinarith [sq_nonneg (max 0 (SL.H x 1) - 1)]
    refine (integral_mono hH1_int ((integrable_const 1).add SL.integrable_H1_sq) hpt).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrable_const 1) SL.integrable_H1_sq, integral_const, probReal_univ, one_smul]
    linarith [SL.H1_sq_le]
  have hS_m : MeasurableSet { p : LiftState Torus × ℝ | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_const.max (SL.measurable_H 1)).comp measurable_fst))
  calc pairMeas SL univ
      ≤ μP { p | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } := by
        rw [pairMeas, Measure.restrict_apply_univ]
        refine measure_mono fun p hlag => ⟨(isFinitePair_pairLag hlag).2.1, ?_⟩
        have h2 : 2 ≤ pairLag (SL.H p.1) p.2 := hlag
        exact ((isFinitePair_pairLag h2).2.2.2 1 Nat.zero_lt_one (by omega)).trans_le (le_max_right 0 _)
    _ = ENNReal.ofReal (∫ x, max 0 (SL.H x 1) ∂SL.ν) := by
        rw [Measure.prod_apply hS_m]
        have hslice : ∀ x, (volume : Measure ℝ) (Prod.mk x ⁻¹' { p | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) }) =
            ENNReal.ofReal (max 0 (SL.H x 1)) := fun x => by
          rw [show Prod.mk x ⁻¹' { p : LiftState Torus × ℝ | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } =
            Ioo 0 (max 0 (SL.H x 1)) by ext u; simp, Real.volume_Ioo, sub_zero]
        simp_rw [hslice]
        exact (ofReal_integral_eq_lintegral_ofReal hH1_int (Eventually.of_forall fun _ => le_max_left 0 _)).symm
    _ ≤ ENNReal.ofReal (5 + 24 * C₂) := ENNReal.ofReal_le_ofReal hH1_le

/-- Coordinatewise Bolzano–Weierstrass extraction for a uniformly bounded sequence of nonnegative
sequences `a : ℕ → ℕ → ℝ` (`0 ≤ a m k ≤ M`). -/
private lemma exists_subseq_coord_tendsto {a : ℕ → ℕ → ℝ} {M : ℝ}
    (ha : ∀ m k, a m k ∈ Icc (0 : ℝ) M) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono φ ∧ (∀ k, c k ∈ Icc (0 : ℝ) M) ∧
      ∀ k, Tendsto (fun n => a (φ n) k) atTop (𝓝 (c k)) := by
  let x : ℕ → (ℕ → Icc (0 : ℝ) M) := fun m k => ⟨a m k, ha m k⟩
  have hcomp : IsCompact (univ : Set (ℕ → Icc (0 : ℝ) M)) := isCompact_univ
  obtain ⟨c_sub, -, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq (x := x) (fun _ => mem_univ _)
  refine ⟨φ, fun k => (c_sub k).1, hφ_mono, fun k => (c_sub k).2, fun k => ?_⟩
  have h1 := (continuous_apply k).continuousAt.tendsto.comp hφ_tend
  exact continuous_subtypeVal.continuousAt.tendsto.comp h1

/-- Packaged slow cutoffs datum on `CoupledLimitingLift` (`R12` eq. (1)). -/
structure SlowCutoffSubseq {d_plus d_minus : ℝ → ℝ} (h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (ks : ℕ → ℝ)
    (D_plus D_minus ℓ : ℝ) (hC : 0 < C)
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) (R_cap : ℕ → ℝ) where
  sub' : ℕ → ℕ
  strictMono_sub' : StrictMono sub'
  j_nat : ℕ → ℕ
  j_pos : ∀ n, 1 ≤ j_nat n
  J_seq : ℕ → ℝ := fun n => (j_nat n : ℝ)
  D_seq : ℕ → ℝ := fun n => ((j_nat n ^ 2 : ℕ) : ℝ)
  D_le_cap : ∀ n, D_seq n ≤ R_cap (sub' n)
  tendsto_J : Tendsto J_seq atTop atTop
  tendsto_D : Tendsto D_seq atTop atTop
  tendsto_J_div_D : Tendsto (fun n => J_seq n / D_seq n) atTop (𝓝 0)
  tendsto_width_L1 : Tendsto (fun n =>
    ∫ ω, |pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (J_seq n) -
      limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) atTop (𝓝 0)
  tendsto_highMass : Tendsto (fun n =>
    (highPairMeas (L.SL (sub' n)) (J_seq n) univ).toReal) atTop
    (𝓝 (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2))
  valley_bin_tail : ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ᶠ n in atTop,
    (∫⁻ x in { x : LiftState Torus |
        (d : ℝ) < (valleySmallerRise ((L.SL (sub' n)).H x) x.2.2).toReal ∧
        (valleySmallerRise ((L.SL (sub' n)).H x) x.2.2).toReal ≤ D_seq n },
      valleySmallerRise ((L.SL (sub' n)).H x) x.2.2 ∂(L.SL (sub' n)).ν) ≤ ENNReal.ofReal ε

/-- Existence of `SlowCutoffSubseq` on any `CoupledLimitingLift` with strict loss and any
diverging upper cap `R_cap → ∞` (`R12` eq. (1) & L86). -/
theorem exists_slowCutoffSubseq {d_plus d_minus h_mult b : ℝ → ℝ}
    {C : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (R_cap : ℕ → ℝ) (hR_top : Tendsto R_cap atTop atTop) :
    Nonempty (SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap) := by
  let _ : MeasurableSpace L.Ω_inf := L.mΩ_inf
  have _ : IsProbabilityMeasure L.ℙ_inf := L.isProb_inf
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  let M : ℝ := 5 + 24 * L.C₂
  have hM_nn : 0 ≤ M := by dsimp only [M]; linarith [L.hC₂_pos]
  let binSet (m k : ℕ) : Set (LiftState Torus) :=
    { x | (k : ℝ) < (valleySmallerRise ((L.SL m).H x) x.2.2).toReal ∧
      (valleySmallerRise ((L.SL m).H x) x.2.2).toReal ≤ ((k + 1 : ℕ) : ℝ) }
  have hbin_meas : ∀ m k, MeasurableSet (binSet m k) := fun m k =>
    (measurableSet_lt measurable_const (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise (L.SL m)))).inter
      (measurableSet_le (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise (L.SL m))) measurable_const)
  let binMass (m k : ℕ) : ℝ :=
    (∫⁻ x in binSet m k, valleySmallerRise ((L.SL m).H x) x.2.2 ∂(L.SL m).ν).toReal
  have hbin_sum_le : ∀ m K : ℕ, ∑ k ∈ Finset.range K, binMass m k ≤ M := fun m K => by
    have hdisj : Pairwise fun k₁ k₂ : ℕ => Disjoint (binSet m k₁) (binSet m k₂) := by
      intro k₁ k₂ hne; rw [disjoint_left]; intro x h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcast : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith [h1.2, h2.1]
      · have hcast : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith [h2.2, h1.1]
    have hfin_k : ∀ k : ℕ, (∫⁻ x in binSet m k, valleySmallerRise ((L.SL m).H x) x.2.2 ∂(L.SL m).ν) ≤
        ENNReal.ofReal M := fun k =>
      (setLIntegral_le_lintegral _ _).trans
        ((map_upperPeakMap_le_and_lintegral_valleySmallerRise_le (L.SL m)).2.trans
          (pairMeas_univ_le_five_add (L.SL m)))
    have hsum_enn : (∑ k ∈ Finset.range K,
        ∫⁻ x in binSet m k, valleySmallerRise ((L.SL m).H x) x.2.2 ∂(L.SL m).ν) ≤ ENNReal.ofReal M := by
      rw [← lintegral_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj hne) (fun k _ => hbin_meas m k)]
      exact (setLIntegral_le_lintegral _ _).trans
        ((map_upperPeakMap_le_and_lintegral_valleySmallerRise_le (L.SL m)).2.trans
          (pairMeas_univ_le_five_add (L.SL m)))
    have htoReal_sum : ∑ k ∈ Finset.range K, binMass m k =
        (∑ k ∈ Finset.range K, ∫⁻ x in binSet m k, valleySmallerRise ((L.SL m).H x) x.2.2 ∂(L.SL m).ν).toReal :=
      (ENNReal.toReal_sum fun k _ => (lt_of_le_of_lt (hfin_k k) ENNReal.ofReal_lt_top).ne).symm
    rw [htoReal_sum]
    exact ENNReal.toReal_le_of_le_ofReal hM_nn hsum_enn
  have hbin_Icc : ∀ m k, binMass m k ∈ Icc (0 : ℝ) M := fun m k => by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h1 := hbin_sum_le m (k + 1)
    have h2 := Finset.single_le_sum (f := fun r => binMass m r) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
    linarith
  obtain ⟨φ, c, hφ_mono, hc_Icc, hc_tend⟩ := exists_subseq_coord_tendsto hbin_Icc
  have hc_sum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, c k ≤ M := fun K =>
    le_of_tendsto (tendsto_finsetSum _ fun k _ => hc_tend k) (Eventually.of_forall fun n => hbin_sum_le (φ n) K)
  have hc_summable : Summable c := summable_of_sum_range_le (fun k => (hc_Icc k).1) hc_sum_le
  -- Now construct `j_nat n` and `idx n` (with `sub' n = φ (idx n)`) by diagonalization
  have hW_L1 := (coupledLimitingLift_pairWidth_L1_and_fwd_limsup L hℓ_nn hℓ_lt).1
  obtain ⟨_, _, _, hWm_int_eq, _, _⟩ := coupledLimitingLift_widths_and_splitting L hℓ_nn hℓ_lt
  have hstep : ∀ n : ℕ, ∃ J₀ : ℕ, n + 1 ≤ J₀ ∧
      ∃ M₀ : ℕ, ∀ m ≥ M₀,
        (∫ ω, |pairWidthBwd ((L.SL m).H (L.stgLift m ω)) (J₀ : ℝ) -
          limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) ≤ 1 / ((n + 1 : ℕ) : ℝ) := fun n => by
    obtain ⟨J_r, hJr1, hJr⟩ := hW_L1 (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
    let J₀ : ℕ := max (n + 1) ⌈J_r⌉₊
    have hJ₀_ge : J_r ≤ (J₀ : ℝ) := (Nat.le_ceil J_r).trans (by exact_mod_cast le_max_right (n + 1) ⌈J_r⌉₊)
    obtain ⟨M₀, hM₀⟩ := hJr (J₀ : ℝ) hJ₀_ge
    exact ⟨J₀, le_max_left _ _, M₀, hM₀⟩
  let j_nat (n : ℕ) : ℕ := Classical.choose (hstep n)
  have hj_ge : ∀ n, n + 1 ≤ j_nat n := fun n => (Classical.choose_spec (hstep n)).1
  have hM_good : ∀ n, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (∫ ω, |pairWidthBwd ((L.SL m).H (L.stgLift m ω)) (j_nat n : ℝ) -
        limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    fun n => (Classical.choose_spec (hstep n)).2
  have hex_idx : ∀ n prev : ℕ, ∃ q : ℕ, prev < q ∧
      ((j_nat n ^ 2 : ℕ) : ℝ) ≤ R_cap (φ q) ∧
      (∫ ω, |pairWidthBwd ((L.SL (φ q)).H (L.stgLift (φ q) ω)) (j_nat n : ℝ) -
        limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧
      (∑ k ∈ Finset.range (j_nat n ^ 2), |binMass (φ q) k - c k|) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n prev
    obtain ⟨M₀, hM₀⟩ := hM_good n
    have h1 : ∀ᶠ q in atTop, prev < q := eventually_gt_atTop prev
    have h2 : ∀ᶠ q in atTop, ((j_nat n ^ 2 : ℕ) : ℝ) ≤ R_cap (φ q) :=
      (Filter.tendsto_atTop.mp (hR_top.comp hφ_mono.tendsto_atTop)) _
    have h3 : ∀ᶠ q in atTop, M₀ ≤ φ q := (Filter.tendsto_atTop.mp hφ_mono.tendsto_atTop) M₀
    have h4 : ∀ᶠ q in atTop,
        (∑ k ∈ Finset.range (j_nat n ^ 2), |binMass (φ q) k - c k|) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      have ht : Tendsto (fun q => ∑ k ∈ Finset.range (j_nat n ^ 2), |binMass (φ q) k - c k|) atTop (𝓝 0) := by
        have hsum := tendsto_finsetSum (Finset.range (j_nat n ^ 2)) fun k _ =>
          ((hc_tend k).sub (tendsto_const_nhds (x := c k))).abs
        simpa [sub_self] using hsum
      exact (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht (1 / ((n + 1 : ℕ) : ℝ)) (by positivity))).mono fun q hq => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hq
        exact hq.le
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := (h1.and (h2.and (h3.and h4))).exists
    exact ⟨q, hq1, hq2, hM₀ (φ q) hq3, hq4⟩
  let idx : ℕ → ℕ := Nat.rec (Classical.choose (hex_idx 0 0))
    (fun n prev => Classical.choose (hex_idx (n + 1) prev))
  have hidx_spec : ∀ n,
      ((j_nat n ^ 2 : ℕ) : ℝ) ≤ R_cap (φ (idx n)) ∧
      (∫ ω, |pairWidthBwd ((L.SL (φ (idx n))).H (L.stgLift (φ (idx n)) ω)) (j_nat n : ℝ) -
        limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧
      (∑ k ∈ Finset.range (j_nat n ^ 2), |binMass (φ (idx n)) k - c k|) ≤ 1 / ((n + 1 : ℕ) : ℝ) := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hex_idx 0 0)).2
    | succ n => exact (Classical.choose_spec (hex_idx (n + 1) (idx n))).2
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n =>
    (Classical.choose_spec (hex_idx (n + 1) (idx n))).1
  let sub' : ℕ → ℕ := fun n => φ (idx n)
  have hsub'_mono : StrictMono sub' := hφ_mono.comp hidx_mono
  have htend_J : Tendsto (fun n => (j_nat n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp only [Function.comp_apply]; exact_mod_cast hj_ge n)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htend_D : Tendsto (fun n => ((j_nat n ^ 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      have h1 : j_nat n ≤ j_nat n ^ 2 := by nlinarith [hj_ge n]
      exact_mod_cast h1) htend_J
  have htend_J_div_D : Tendsto (fun n => (j_nat n : ℝ) / ((j_nat n ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity) (fun n => ?_)
    have hj1 : (1 : ℝ) ≤ (j_nat n : ℝ) := by exact_mod_cast (by have := hj_ge n; omega : 1 ≤ j_nat n)
    have hge : ((n + 1 : ℕ) : ℝ) ≤ (j_nat n : ℝ) := by exact_mod_cast hj_ge n
    have hcast : ((j_nat n ^ 2 : ℕ) : ℝ) = (j_nat n : ℝ) * (j_nat n : ℝ) := by push_cast; ring
    rw [hcast, div_mul_eq_div_div, div_self (by linarith)]
    push_cast; exact one_div_le_one_div_of_le (by positivity) (by push_cast at hge; exact hge)
  have htend_L1 : Tendsto (fun n =>
      ∫ ω, |pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (j_nat n : ℝ) -
        limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by push_cast; rfl)
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hidx_spec n).2.1)
  have htend_mass : Tendsto (fun n => (highPairMeas (L.SL (sub' n)) (j_nat n : ℝ) univ).toReal) atTop
      (𝓝 (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)) := by
    have hWm_int_K : Integrable (limWm D_plus D_minus L.C₁) L.μ_K := by
      have h1 : Integrable (fun w => limH D_plus D_minus L.C₁ w 1) L.μ_K :=
        ((integrable_const (1 : ℝ)).add L.integrable_H1_sq).mono'
          (measurable_limH D_plus D_minus L.C₁ 1).aestronglyMeasurable (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|limH D_plus D_minus L.C₁ w 1| - 1), sq_abs (limH D_plus D_minus L.C₁ w 1)])
      have hm1 : Integrable (fun w => limH D_plus D_minus L.C₁ w (-1)) L.μ_K := by
        have heq : (fun w => limH D_plus D_minus L.C₁ w (-1)) =
            fun w => -limH D_plus D_minus L.C₁ (shiftKLimInv w) 1 := funext fun w => by
          have h1' := limH_iterate D_plus D_minus L.C₁ (shiftKLimInv w) 1 (-1)
          have hinv : shiftKLim (shiftKLimInv w) = w := by funext t; simp [shiftKLim, shiftKLimInv]
          rw [Function.iterate_one, hinv, Nat.cast_one, neg_add_cancel, limH_zero] at h1'; linarith
        rw [heq]; exact (L.shiftInv_mp.integrable_comp_of_integrable h1).neg
      exact ((integrable_const 0).sup hm1).mono' (measurable_limWm D_plus D_minus L.C₁).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
          by_cases hbdd : BddBelow (range fun i : ℕ => limH D_plus D_minus L.C₁ w (-((i : ℤ) + 1)))
          · exact max_le_max_left 0 (by simpa using ciInf_le hbdd 0)
          · unfold limWm; rw [Real.iInf_of_not_bddBelow hbdd, max_self]; exact le_max_left 0 _)
    have hWm_int : Integrable (fun ω => limWm D_plus D_minus L.C₁ (L.limRec ω)) L.ℙ_inf :=
      (MeasurePreserving.mk L.measurable_limRec L.μ_K_eq.symm).integrable_comp_of_integrable hWm_int_K
    have hWm_eq : ∫ ω, limWm D_plus D_minus L.C₁ (L.limRec ω) ∂L.ℙ_inf =
        ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2 := by
      rw [← hWm_int_eq, L.μ_K_eq, integral_map L.measurable_limRec.aemeasurable
        (measurable_limWm D_plus D_minus L.C₁).aestronglyMeasurable]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_L1 ε hε
    refine ⟨N₀, fun n hn => ?_⟩
    have hmass_eq : (highPairMeas (L.SL (sub' n)) (j_nat n : ℝ) univ).toReal =
        ∫ ω, pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (j_nat n : ℝ) ∂L.ℙ_inf := by
      have hright := (highPairMeas_left_le_and_right_eq (L.SD (sub' n)) (L.SL (sub' n))
        (J := (j_nat n : ℝ)) (by exact_mod_cast (by have := hj_ge n; omega : 0 < j_nat n))).2.2
      have hwb_nn : 0 ≤ ∫ x, pairWidthBwd ((L.SL (sub' n)).H x) (j_nat n : ℝ) ∂(L.SL (sub' n)).ν :=
        integral_nonneg fun _ => le_max_left 0 _
      rw [hright, ENNReal.toReal_ofReal hwb_nn, ← (L.stgLift_mp (sub' n)).map_eq,
        integral_map (L.measurable_stgLift (sub' n)).aemeasurable
          (by rw [(L.stgLift_mp (sub' n)).map_eq]; exact (measurable_pairWidthBwd _ _).aestronglyMeasurable)]
    have hwb_int : Integrable (fun ω => pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (j_nat n : ℝ)) L.ℙ_inf := by
      have hHm1_sq : Integrable (fun x : LiftState Torus => ((L.SL (sub' n)).H x (-1)) ^ 2) (L.SL (sub' n)).ν := by
        have heq : (fun x : LiftState Torus => ((L.SL (sub' n)).H x (-1)) ^ 2) =
            fun x => ((L.SL (sub' n)).H (liftShiftZ (-1) x) 1) ^ 2 := funext fun x => by
          rw [H_shiftZ (L.SL (sub' n)) (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, (L.SL (sub' n)).H_zero, zero_sub, neg_sq]
        rw [heq]; exact (liftShiftZ_mp (L.SL (sub' n)) (-1)).integrable_comp_of_integrable (L.SL (sub' n)).integrable_H1_sq
      exact ((integrable_const (1 : ℝ)).add ((L.stgLift_mp (sub' n)).integrable_comp_of_integrable hHm1_sq)).mono'
        ((measurable_pairWidthBwd (L.SL (sub' n)) _).comp (L.measurable_stgLift (sub' n))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; dsimp only [Pi.add_apply, Function.comp_apply]
          have hle := (pairWidthBwd_le_max_Hm1 ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (j_nat n : ℝ)).trans
            (max_le (abs_nonneg _) (le_abs_self _))
          have hnn : 0 ≤ pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (j_nat n : ℝ) := le_max_left 0 _
          nlinarith [sq_nonneg (pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (j_nat n : ℝ) - 1),
            sq_abs ((L.SL (sub' n)).H (L.stgLift (sub' n) ω) (-1))])
    rw [Real.dist_eq, hmass_eq, ← hWm_eq, ← integral_sub hwb_int hWm_int]
    refine lt_of_le_of_lt (abs_integral_le_integral_abs) ?_
    have h1 := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  refine ⟨⟨sub', hsub'_mono, j_nat, fun n => by have := hj_ge n; omega, _, _,
    fun n => (hidx_spec n).1, htend_J, htend_D, htend_J_div_D, htend_L1, htend_mass, ?_⟩⟩
  -- Valley bin tail (`R12` eq. (1))
  intro ε hε
  obtain ⟨d₀, hd₀⟩ := (Metric.tendsto_atTop.mp hc_summable.hasSum.tendsto_sum_nat (ε / 2) (by linarith))
  refine ⟨d₀, fun d hd => ?_⟩
  have hev_n : ∀ᶠ n in atTop, 1 / ((n + 1 : ℕ) : ℝ) ≤ ε / 2 :=
    (Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (2 / ε)).mono fun n hn => by
      change 2 / ε ≤ ((n + 1 : ℕ) : ℝ) at hn
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      have := (div_le_iff₀ hε).mp hn; linarith
  filter_upwards [hev_n] with n hn_eps
  let S_n : Set (LiftState Torus) := { x | (d : ℝ) < (valleySmallerRise ((L.SL (sub' n)).H x) x.2.2).toReal ∧
      (valleySmallerRise ((L.SL (sub' n)).H x) x.2.2).toReal ≤ ((j_nat n ^ 2 : ℕ) : ℝ) }
  have hsub_bins : S_n ⊆ ⋃ k ∈ Finset.Ico d (j_nat n ^ 2), binSet (sub' n) k := by
    intro x ⟨hgt, hle⟩
    set r := (valleySmallerRise ((L.SL (sub' n)).H x) x.2.2).toReal
    have hr_pos : 0 < r := lt_of_le_of_lt (Nat.cast_nonneg d) hgt
    let k : ℕ := ⌈r⌉₊ - 1
    have hk_ceil : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr_pos).ne'
    have hk_lo : (k : ℝ) < r := by
      have h1 : (⌈r⌉₊ - 1 : ℕ) < ⌈r⌉₊ := by omega
      exact (Nat.lt_ceil).mp h1
    have hk_hi : r ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [show k + 1 = ⌈r⌉₊ by omega]; exact Nat.le_ceil r
    have hk_ge_d : d ≤ k := by
      have : (d : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hgt hk_hi
      have : d < k + 1 := by exact_mod_cast this
      omega
    have hk_lt_D : k < j_nat n ^ 2 := by
      have : (k : ℝ) < ((j_nat n ^ 2 : ℕ) : ℝ) := lt_of_lt_of_le hk_lo hle
      exact_mod_cast this
    exact mem_biUnion (Finset.mem_Ico.mpr ⟨hk_ge_d, hk_lt_D⟩) ⟨hk_lo, hk_hi⟩
  have hdisj : Pairwise fun k₁ k₂ : ℕ => Disjoint (binSet (sub' n) k₁) (binSet (sub' n) k₂) := by
    intro k₁ k₂ hne; rw [disjoint_left]; intro x h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcast : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have hcast : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2.2, h1.1]
  have hfin_k : ∀ k : ℕ, (∫⁻ x in binSet (sub' n) k, valleySmallerRise ((L.SL (sub' n)).H x) x.2.2 ∂(L.SL (sub' n)).ν) ≠ ⊤ :=
    fun k => (lt_of_le_of_lt ((setLIntegral_le_lintegral _ _).trans
      ((map_upperPeakMap_le_and_lintegral_valleySmallerRise_le (L.SL (sub' n))).2.trans
        (pairMeas_univ_le_five_add (L.SL (sub' n))))) ENNReal.ofReal_lt_top).ne
  have hsum_real : ∑ k ∈ Finset.Ico d (j_nat n ^ 2), binMass (sub' n) k ≤ ε := by
    have hc_tail : ∑ k ∈ Finset.Ico d (j_nat n ^ 2), c k ≤ ε / 2 := by
      by_cases hleD : d ≤ j_nat n ^ 2
      · have h1 := hd₀ d hd; have h2 := hd₀ (j_nat n ^ 2) (hd.trans hleD)
        have hsum_ge : ∑ k ∈ Finset.range d, c k ≤ ∑' k, c k :=
          hc_summable.sum_le_tsum _ fun _ _ => (hc_Icc _).1
        have hsum_ge2 : ∑ k ∈ Finset.range (j_nat n ^ 2), c k ≤ ∑' k, c k :=
          hc_summable.sum_le_tsum _ fun _ _ => (hc_Icc _).1
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsum_ge)] at h1
        have hsplit : ∑ k ∈ Finset.range d, c k + ∑ k ∈ Finset.Ico d (j_nat n ^ 2), c k =
            ∑ k ∈ Finset.range (j_nat n ^ 2), c k := Finset.sum_range_add_sum_Ico c hleD
        linarith
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; linarith
    have herr : ∑ k ∈ Finset.Ico d (j_nat n ^ 2), |binMass (sub' n) k - c k| ≤ ε / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        fun _ _ _ => abs_nonneg _).trans ((hidx_spec n).2.2.trans hn_eps)
    calc ∑ k ∈ Finset.Ico d (j_nat n ^ 2), binMass (sub' n) k
        ≤ ∑ k ∈ Finset.Ico d (j_nat n ^ 2), (c k + |binMass (sub' n) k - c k|) :=
          Finset.sum_le_sum fun k _ => by linarith [le_abs_self (binMass (sub' n) k - c k)]
      _ = ∑ k ∈ Finset.Ico d (j_nat n ^ 2), c k + ∑ k ∈ Finset.Ico d (j_nat n ^ 2), |binMass (sub' n) k - c k| :=
          Finset.sum_add_distrib
      _ ≤ ε := by linarith
  calc (∫⁻ x in S_n, valleySmallerRise ((L.SL (sub' n)).H x) x.2.2 ∂(L.SL (sub' n)).ν)
      ≤ ∫⁻ x in ⋃ k ∈ Finset.Ico d (j_nat n ^ 2), binSet (sub' n) k,
          valleySmallerRise ((L.SL (sub' n)).H x) x.2.2 ∂(L.SL (sub' n)).ν :=
        lintegral_mono_set hsub_bins
    _ = ∑ k ∈ Finset.Ico d (j_nat n ^ 2),
          ∫⁻ x in binSet (sub' n) k, valleySmallerRise ((L.SL (sub' n)).H x) x.2.2 ∂(L.SL (sub' n)).ν :=
        lintegral_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj hne) (fun k _ => hbin_meas (sub' n) k) _
    _ = ∑ k ∈ Finset.Ico d (j_nat n ^ 2), ENNReal.ofReal (binMass (sub' n) k) :=
        Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_toReal (hfin_k k)).symm
    _ = ENNReal.ofReal (∑ k ∈ Finset.Ico d (j_nat n ^ 2), binMass (sub' n) k) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hsum_real

end SmallParameterStandardMap.TwoPeak.R18
