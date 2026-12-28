module

public import SmallParameterStandardMap.Convergence.R27.Step6b4a1_LyapBinsAndPolish

@[expose] public section

/-!
# R27 Step 6b4a (`R26` Probabilistic Magnification Comparison Core)

Proves `prob_codeDist_recenter_tendsto_zero` (`R26` L91–172): under setwise convergence of
unscaled and magnified-section laws to regular reference measures `μ_init, μ_sec`, tightness of
`(u, v, κ, V)`, compact continuity of `borelRecenterCode` on `(X_sec, τ)`, high-probability
alignment, and Taylor `(2)` errors `→ 0` in probability,
`codeDist (X'_sec_δ).encode (borelRecenterCode γ (X_sec_δ).encode (v_δ + α_δ * u_δ)) → 0`
in probability as `δ → 0+`. Covers BOTH the row and column comparisons `(1)`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-- Finite-bin truncation of `IsInitRegularBin`. -/
private def InitSet (γ : ℝ) (N : ℕ) : Set CrossingCode :=
  ⋃ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), { c | IsInitRegularBin γ m N c }

/-- Finite-bin truncation of `IsSecRegularBin`. -/
private def SecSet (γ : ℝ) (N : ℕ) : Set CrossingCode :=
  ⋃ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), { c | IsSecRegularBin γ m N c }

private lemma measurableSet_initSet (γ : ℝ) (N : ℕ) : MeasurableSet (InitSet γ N) :=
  MeasurableSet.biUnion (Set.to_countable _) fun m _ => measurableSet_isInitRegularBin γ m N

private lemma measurableSet_secSet (γ : ℝ) (N : ℕ) : MeasurableSet (SecSet γ N) :=
  MeasurableSet.biUnion (Set.to_countable _) fun m _ => measurableSet_isSecRegularBin γ m N

private lemma exists_N_bin_lt {γ : ℝ}
    (μ_init μ_sec : Measure CrossingCode) [IsProbabilityMeasure μ_init] [IsProbabilityMeasure μ_sec]
    (hμ_init_reg : μ_init (RegularCodeSet γ) = 1)
    (hμ_sec_reg : μ_sec (RegularSecCodeSet γ) = 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ (μ_init (InitSet γ N)ᶜ).toReal < η ∧ (μ_sec (SecSet γ N)ᶜ).toReal < η := by
  have hInit_mono : Monotone (InitSet γ) := fun a b hab c hc => by
    rcases Set.mem_iUnion₂.mp hc with ⟨m, hm, hbin⟩
    have hm' : m ∈ Finset.Icc (-(b : ℤ)) (b : ℤ) := by rw [Finset.mem_Icc] at hm ⊢; omega
    have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hbin.1)
    have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_pos hle
    exact Set.mem_iUnion₂.mpr ⟨m, hm', hbin.1.trans hab, hbin.2.1, hbin.2.2.1.trans hle,
      (one_div_le_one_div hb_pos ha_pos).mpr hle |>.trans hbin.2.2.2.1,
      hbin.2.2.2.2.1.trans hle,
      (one_div_le_one_div hb_pos ha_pos).mpr hle |>.trans hbin.2.2.2.2.2.1,
      hbin.2.2.2.2.2.2.1.trans hle, hbin.2.2.2.2.2.2.2.1.trans hle,
      fun r => (hbin.2.2.2.2.2.2.2.2.1 r).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le),
      fun j => (hbin.2.2.2.2.2.2.2.2.2 j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le)⟩
  have hSec_mono : Monotone (SecSet γ) := fun a b hab c hc => by
    rcases Set.mem_iUnion₂.mp hc with ⟨m, hm, hbin⟩
    have hm' : m ∈ Finset.Icc (-(b : ℤ)) (b : ℤ) := by rw [Finset.mem_Icc] at hm ⊢; omega
    have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact Set.mem_iUnion₂.mpr ⟨m, hm', hbin.1.trans hab, hbin.2.1, hbin.2.2.1,
      fun j => (hbin.2.2.2.1 j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le),
      fun j => (hbin.2.2.2.2 j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le)⟩
  have hInit_union : RegularCodeSet γ ⊆ ⋃ N : ℕ, InitSet γ N := fun c hc => by
    obtain ⟨m, C, hbin⟩ := Set.mem_iUnion₂.mp (regularCodeSet_subset_iUnion_initBin γ hc)
    let N := max C m.natAbs
    have hle : (C : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left C m.natAbs
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hbin.1)
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hCpos hle
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      hbin.1.trans (le_max_left _ _), hbin.2.1, hbin.2.2.1.trans hle,
      (one_div_le_one_div hNpos hCpos).mpr hle |>.trans hbin.2.2.2.1,
      hbin.2.2.2.2.1.trans hle,
      (one_div_le_one_div hNpos hCpos).mpr hle |>.trans hbin.2.2.2.2.2.1,
      hbin.2.2.2.2.2.2.1.trans hle, hbin.2.2.2.2.2.2.2.1.trans hle,
      fun r => (hbin.2.2.2.2.2.2.2.2.1 r).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le),
      fun j => (hbin.2.2.2.2.2.2.2.2.2 j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le)⟩⟩
  have hSec_union : RegularSecCodeSet γ ⊆ ⋃ N : ℕ, SecSet γ N := fun c hc => by
    obtain ⟨m, C, hbin⟩ := Set.mem_iUnion₂.mp (regularSecCodeSet_subset_iUnion_secBin γ hc)
    let N := max C m.natAbs
    have hle : (C : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left C m.natAbs
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      hbin.1.trans (le_max_left _ _), hbin.2.1, hbin.2.2.1,
      fun j => (hbin.2.2.2.1 j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le),
      fun j => (hbin.2.2.2.2 j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le)⟩⟩
  have hInit_tend : Tendsto (fun N => (μ_init (InitSet γ N)ᶜ).toReal) atTop (𝓝 0) := by
    have ht1 := tendsto_measure_iUnion_atTop (μ := μ_init) hInit_mono
    have hfull : μ_init (⋃ N, InitSet γ N) = 1 :=
      le_antisymm prob_le_one (by rw [← hμ_init_reg]; exact measure_mono hInit_union)
    rw [hfull] at ht1
    have htr := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht1
    have heq : ∀ N, (μ_init (InitSet γ N)ᶜ).toReal = 1 - (μ_init (InitSet γ N)).toReal := fun N => by
      rw [prob_compl_eq_one_sub (measurableSet_initSet γ N), ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htr
  have hSec_tend : Tendsto (fun N => (μ_sec (SecSet γ N)ᶜ).toReal) atTop (𝓝 0) := by
    have ht1 := tendsto_measure_iUnion_atTop (μ := μ_sec) hSec_mono
    have hfull : μ_sec (⋃ N, SecSet γ N) = 1 :=
      le_antisymm prob_le_one (by rw [← hμ_sec_reg]; exact measure_mono hSec_union)
    rw [hfull] at ht1
    have htr := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht1
    have heq : ∀ N, (μ_sec (SecSet γ N)ᶜ).toReal = 1 - (μ_sec (SecSet γ N)).toReal := fun N => by
      rw [prob_compl_eq_one_sub (measurableSet_secSet γ N), ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htr
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hInit_tend.eventually (Iio_mem_nhds hη))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hSec_tend.eventually (Iio_mem_nhds hη))
  exact ⟨max 1 (max N₁ N₂), le_max_left _ _,
    hN₁ _ (le_trans (le_max_left _ _) (le_max_right _ _)),
    hN₂ _ (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private lemma tendsto_prob_past_vel_ge_one {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) [∀ δ, IsProbabilityMeasure (P δ)]
    (Z : ℝ → Ω → LabeledCrossing γ)
    (μ_init : Measure CrossingCode) [IsProbabilityMeasure μ_init]
    (hZ_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (P δ { ω | (Z δ ω).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (μ_init s).toReal))
    (m : ℕ) :
    Tendsto (fun δ => (P δ { ω | ∃ r : ℕ, r ≤ m ∧
      (1 : ℝ) ≤ δ * norm2 (codeShiftDate γ (-(r : ℤ)) (Z δ ω).encode).2.2.2.2.2.2 }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let S_R : ℕ → Set CrossingCode := fun R =>
    { c | ∀ r : ℕ, r ≤ m → norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.2 ≤ (R : ℝ) }
  have hSR_m : ∀ R, MeasurableSet (S_R R) := fun R => by
    have heq : S_R R = ⋂ r : ℕ, ⋂ (_ : r ≤ m), { c | norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.2 ≤ (R : ℝ) } := by
      ext c; simp [S_R]
    rw [heq]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ (-(r : ℤ))))))))))
        measurable_const
  have hSR_mono : Monotone S_R := fun a b hab c hc r hr => (hc r hr).trans (by exact_mod_cast hab)
  have hSR_univ : (⋃ R : ℕ, S_R R) = Set.univ := by
    ext c; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let M_c : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
      (fun r => norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.2)
    obtain ⟨R, hR⟩ := exists_nat_ge M_c
    exact ⟨R, fun r hr => (Finset.le_sup' (s := Finset.range (m + 1))
      (f := fun r => norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans hR⟩
  have hSR_tend : Tendsto (fun R => (μ_init (S_R R)ᶜ).toReal) atTop (𝓝 0) := by
    have ht1 := tendsto_measure_iUnion_atTop (μ := μ_init) hSR_mono
    rw [hSR_univ, measure_univ] at ht1
    have htr := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht1
    have heq : ∀ R, (μ_init (S_R R)ᶜ).toReal = 1 - (μ_init (S_R R)).toReal := fun R => by
      rw [prob_compl_eq_one_sub (hSR_m R), ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htr
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hSR_tend.eventually (Iio_mem_nhds (half_pos hε)))
  have hR_lt : (μ_init (S_R R)ᶜ).toReal < ε := (hR R le_rfl).trans (half_lt_self hε)
  have hev1 := (hZ_law (S_R R)ᶜ (hSR_m R).compl).eventually (Iio_mem_nhds hR_lt)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * (R : ℝ) < 1 := by
    have h1 : Tendsto (fun δ : ℝ => δ * (R : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const (R : ℝ)
    exact h1.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with δ h1 h2 hδpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hsub : { ω | ∃ r : ℕ, r ≤ m ∧ (1 : ℝ) ≤ δ * norm2 (codeShiftDate γ (-(r : ℤ)) (Z δ ω).encode).2.2.2.2.2.2 } ⊆
      { ω | (Z δ ω).encode ∈ (S_R R)ᶜ } := fun ω ⟨r, hr, hge⟩ hmem => by
    have hle := mul_le_mul_of_nonneg_left (hmem r hr) (le_of_lt hδpos)
    linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := P δ) hsub)).trans_lt h1

private lemma hD_proj_pair {γ : ℝ} {X X' : LabeledCrossing γ} {δ L L' C : ℝ} {n n' : ℕ}
    (B : MagOrbitBounds X δ L C n) (B' : MagOrbitBounds X' δ L' C n')
    (D : ℝ × ℝ) (hD_eq : X.point.2 + radianLiftProj D = X'.point.2) :
    radianLiftProj (scheduleLiftIter B.X_sec.label.scale B.X_sec.label.schedule
      B.X_sec.point.1.val n (canonicalRadianLift B.X_sec.point.2) + D) = X'.point.2 ∧
    radianLiftProj (scheduleLiftIter B'.X_sec.label.scale B'.X_sec.label.schedule
      B'.X_sec.point.1.val n' (canonicalRadianLift B'.X_sec.point.2) + -D) = X.point.2 := by
  have hrad_add : ∀ a b : ℝ × ℝ, radianLiftProj (a + b) = radianLiftProj a + radianLiftProj b := fun a b =>
    Prod.ext (AddCircle.coe_add (2 * Real.pi) a.1 b.1) (AddCircle.coe_add (2 * Real.pi) a.2 b.2)
  have hrad_neg : ∀ a : ℝ × ℝ, radianLiftProj (-a) = -radianLiftProj a := fun a =>
    Prod.ext (AddCircle.coe_neg (p := 2 * Real.pi) (x := a.1)) (AddCircle.coe_neg (p := 2 * Real.pi) (x := a.2))
  refine ⟨?_, ?_⟩
  · rw [hrad_add, ← (B.X_sec_shift_nat_point_and_Y n).2.1, B.shiftDate_X_sec_eq_heightShift]
    exact hD_eq
  · rw [hrad_add, hrad_neg, ← (B'.X_sec_shift_nat_point_and_Y n').2.1, B'.shiftDate_X_sec_eq_heightShift]
    change X'.point.2 + -radianLiftProj D = X.point.2
    rw [← hD_eq, add_neg_cancel_right]

/-- Abstract continuity-to-`codeDist` helper so `whnf` never unfolds `borelRecenterCode`. -/
private lemma tendsto_codeDist_of_continuousOn
    {f : CrossingCode × ℝ → CrossingCode} {K : Set (CrossingCode × ℝ)} (hf : ContinuousOn f K)
    {x y : ℕ → CrossingCode} {t : ℕ → ℝ} {x₀ y₀ : CrossingCode} {t₀ : ℝ}
    (hid : y₀ = f (x₀, t₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hc : (x₀, t₀) ∈ K) (hEv : ∀ k, (x k, t k) ∈ K) :
    Tendsto (fun k => codeDist (y k) (f (x k, t k))) atTop (𝓝 0) := by
  have hlim_ev : Tendsto (fun k => (x k, t k)) atTop (𝓝 (x₀, t₀)) := hx.prodMk_nhds ht
  have hf_lim : Tendsto (fun k => f (x k, t k)) atTop (𝓝 (f (x₀, t₀))) :=
    (hf.continuousWithinAt hc).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_ev (Eventually.of_forall hEv))
  have h1 : Tendsto (fun k => codeDist (y k) y₀) atTop (𝓝 0) := tendsto_iff_tendsto_codeDist.mp hy
  have h2 : Tendsto (fun k => codeDist (f (x k, t k)) y₀) atTop (𝓝 0) :=
    tendsto_iff_tendsto_codeDist.mp (by rwa [hid])
  have hsum : Tendsto (fun k => codeDist (y k) y₀ + codeDist (f (x k, t k)) y₀) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun k => codeDist_nonneg _ _) (fun k => ?_) hsum
  rw [codeDist_comm (f (x k, t k)) y₀]
  exact codeDist_triangle _ y₀ _

/-- Second half of the subsequence contradiction: given an already-convergent subsequence with
fixed bins and `MagOrbitBounds`, apply `deterministic_magnification_subseq_limit` to reach `False`. -/
private lemma false_of_convergent_bad_seq {γ : ℝ} (hR23 : RegularProfilesProp)
    {ε₀ C_0 : ℝ} (hε₀ : 0 < ε₀) (hC₀ : 1 ≤ C_0) {L L' C : ℝ}
    {K_eval : Set (CrossingCode × ℝ)}
    (hKeval_cont : ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K_eval)
    (δ : ℕ → ℝ) (X X' : ℕ → LabeledCrossing γ)
    (V : ℕ → ℝ × ℝ) (κ u v : ℕ → ℝ) (D_init : ℕ → ℝ × ℝ)
    (n n' : ℕ → ℕ) (B : ∀ k, MagOrbitBounds (X k) (δ k) L C (n k))
    (B' : ∀ k, MagOrbitBounds (X' k) (δ k) L' C (n' k))
    {X_bar X'_bar : LabeledCrossing γ} {χ_bar χ'_bar τ_star : ℝ}
    (hregX : ∀ k, ∃ χ, IsScheduleRegular (X k).label.scale (X k).label.schedule (X k).point (X k).E (X k).Y χ)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hn_inf : Tendsto n atTop atTop)
    (hsched : ∀ k, (X' k).label.schedule = (X k).label.schedule)
    (hphase : ∀ k, (X' k).point.1.val = (X k).point.1.val)
    (hD_eq : ∀ k, (X k).point.2 + radianLiftProj (D_init k) = (X' k).point.2)
    (hmul_err : Tendsto (fun k => |(X' k).label.multiplier - (X k).label.multiplier|) atTop (𝓝 0))
    (hbd_uv : ∀ k, |u k| ≤ C_0 ∧ |v k| ≤ C_0 ∧ |κ k| ≤ C_0 ∧ norm2 (V k) ≤ C_0 ∧
      norm2 (X k).E ≤ C_0 ∧ norm2 (X' k).E ≤ C_0 ∧ norm2 (X k).Y ≤ C_0 ∧ norm2 (X' k).Y ≤ C_0)
    (herr_A : Tendsto (fun k => |(X' k).label.scale - (X k).label.scale - δ k * u k * κ k| / δ k) atTop (𝓝 0))
    (herr_D : Tendsto (fun k => norm2 (D_init k - δ k • (u k • V k + v k • (X k).Y)) / δ k) atTop (𝓝 0))
    (herr_Y : Tendsto (fun k => norm2 ((X' k).Y - (X k).Y)) atTop (𝓝 0))
    (hreg_bar : IsScheduleRegular X_bar.label.scale X_bar.label.schedule X_bar.point X_bar.E X_bar.Y χ_bar)
    (hreg'_bar : IsScheduleRegular X'_bar.label.scale X'_bar.label.schedule X'_bar.point X'_bar.E X'_bar.Y χ'_bar)
    (hsec'_bar : isLastGeOneAt γ X'_bar.encode 0)
    (hlim_X : Tendsto (fun k => (B k).X_sec.encode) atTop (𝓝 X_bar.encode))
    (hlim_X' : Tendsto (fun k => (B' k).X_sec.encode) atTop (𝓝 X'_bar.encode))
    (hlim_τ : Tendsto (fun k => v k + borelAlpha γ (X k).encode (V k) (κ k) * u k) atTop (𝓝 τ_star))
    (hc_ev : (X_bar.encode, τ_star) ∈ K_eval)
    (hEv : ∀ k, ((B k).X_sec.encode, v k + borelAlpha γ (X k).encode (V k) (κ k) * u k) ∈ K_eval)
    (hDistBad : ∀ k, ε₀ ≤ codeDist (B' k).X_sec.encode
      (borelRecenterCode γ (B k).X_sec.encode (v k + borelAlpha γ (X k).encode (V k) (κ k) * u k))) :
    False := by
  have hid := (deterministic_magnification_subseq_limit hR23 B B' hregX hC₀ hδ0 hn_inf
    hsched hphase hmul_err (fun k => (hD_proj_pair (B k) (B' k) (D_init k) (hD_eq k)).1)
    (fun k => (hD_proj_pair (B k) (B' k) (D_init k) (hD_eq k)).2)
    hbd_uv herr_A herr_D herr_Y hreg_bar hreg'_bar hsec'_bar hlim_X hlim_X' hlim_τ).2
  have hdist_lim := tendsto_codeDist_of_continuousOn hKeval_cont hid hlim_X hlim_X' hlim_τ hc_ev hEv
  have hge_lim : ε₀ ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall hDistBad)
  linarith

/-- Pure deterministic subsequence contradiction extracted from a bad sequence of realizations. -/
private lemma false_of_distBad_seq {γ : ℝ} (hR23 : RegularProfilesProp)
    {ε₀ C₀_aux : ℝ} (hε₀ : 0 < ε₀) (hC₀_aux : 1 ≤ C₀_aux) {N_bin : ℕ}
    {K_sec : Set CrossingCode} (hKsec_sub : K_sec ⊆ RegularSecCodeSet γ) (hKsec_c : IsCompact K_sec)
    {K_eval : Set (CrossingCode × ℝ)} (hKeval_c : IsCompact K_eval)
    (hKeval_cont : ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K_eval)
    (δ_s : ℕ → ℝ) (X_s X'_s : ℕ → LabeledCrossing γ)
    (V_s : ℕ → ℝ × ℝ) (κ_s u_s v_s : ℕ → ℝ) (D_s : ℕ → ℝ × ℝ)
    (hδpos : ∀ k, 0 < δ_s k)
    (hδ_lt : ∀ k, δ_s k < 1 / ((k : ℝ) + 1))
    (hδN : ∀ k, δ_s k * (N_bin : ℝ) < 1)
    (hDistBad : ∀ k, ε₀ ≤ codeDist (toLastGeOneSection ((X'_s k).heightShift (Real.log (δ_s k)))).encode
      (borelRecenterCode γ (toLastGeOneSection ((X_s k).heightShift (Real.log (δ_s k)))).encode
        (v_s k + borelAlpha γ (X_s k).encode (V_s k) (κ_s k) * u_s k)))
    (hregX : ∀ k, ∃ χ, IsScheduleRegular (X_s k).label.scale (X_s k).label.schedule (X_s k).point (X_s k).E (X_s k).Y χ)
    (hregX' : ∀ k, ∃ χ', IsScheduleRegular (X'_s k).label.scale (X'_s k).label.schedule (X'_s k).point (X'_s k).E (X'_s k).Y χ')
    (hsched : ∀ k, (X'_s k).label.schedule = (X_s k).label.schedule)
    (hphase : ∀ k, (X'_s k).point.1.val = (X_s k).point.1.val)
    (hD_eq : ∀ k, (X_s k).point.2 + radianLiftProj (D_s k) = (X'_s k).point.2)
    (hI1 : ∀ k, (X_s k).encode ∈ InitSet γ N_bin)
    (hI2 : ∀ k, (X'_s k).encode ∈ InitSet γ N_bin)
    (hS1 : ∀ k, (toLastGeOneSection ((X_s k).heightShift (Real.log (δ_s k)))).encode ∈ SecSet γ N_bin)
    (hS2 : ∀ k, (toLastGeOneSection ((X'_s k).heightShift (Real.log (δ_s k)))).encode ∈ SecSet γ N_bin)
    (hK1 : ∀ k, (toLastGeOneSection ((X_s k).heightShift (Real.log (δ_s k)))).encode ∈ K_sec)
    (hK2 : ∀ k, (toLastGeOneSection ((X'_s k).heightShift (Real.log (δ_s k)))).encode ∈ K_sec)
    (hAux : ∀ k, |u_s k| ≤ C₀_aux ∧ |v_s k| ≤ C₀_aux ∧ |κ_s k| ≤ C₀_aux ∧ norm2 (V_s k) ≤ C₀_aux)
    (hEv : ∀ k, ((toLastGeOneSection ((X_s k).heightShift (Real.log (δ_s k)))).encode,
      v_s k + borelAlpha γ (X_s k).encode (V_s k) (κ_s k) * u_s k) ∈ K_eval)
    (hp1 : ∀ k, ∀ r : ℕ, r ≤ k → δ_s k * norm2 (codeShiftDate γ (-(r : ℤ)) (X_s k).encode).2.2.2.2.2.2 < 1)
    (hp2 : ∀ k, ∀ r : ℕ, r ≤ k → δ_s k * norm2 (codeShiftDate γ (-(r : ℤ)) (X'_s k).encode).2.2.2.2.2.2 < 1)
    (hm_e : ∀ k, |(X'_s k).label.multiplier - (X_s k).label.multiplier| < 1 / ((k : ℝ) + 1))
    (hA_e : ∀ k, |(X'_s k).label.scale - (X_s k).label.scale - δ_s k * u_s k * κ_s k| / δ_s k < 1 / ((k : ℝ) + 1))
    (hD_e : ∀ k, norm2 (D_s k - δ_s k • (u_s k • V_s k + v_s k • (X_s k).Y)) / δ_s k < 1 / ((k : ℝ) + 1))
    (hY_e : ∀ k, norm2 ((X'_s k).Y - (X_s k).Y) < 1 / ((k : ℝ) + 1)) : False := by
  let Xsec : ℕ → LabeledCrossing γ := fun k => toLastGeOneSection ((X_s k).heightShift (Real.log (δ_s k)))
  let X'sec : ℕ → LabeledCrossing γ := fun k => toLastGeOneSection ((X'_s k).heightShift (Real.log (δ_s k)))
  let τ : ℕ → ℝ := fun k => v_s k + borelAlpha γ (X_s k).encode (V_s k) (κ_s k) * u_s k
  let n_s : ℕ → ℕ := fun k => (-lastGeOneDateCode γ ((X_s k).heightShift (Real.log (δ_s k))).encode).toNat
  let n'_s : ℕ → ℕ := fun k => (-lastGeOneDateCode γ ((X'_s k).heightShift (Real.log (δ_s k))).encode).toNat
  have hbins : ∀ k : ℕ, ∃ (m m' : ℤ), m ∈ Finset.Icc (-(N_bin : ℤ)) (N_bin : ℤ) ∧
      m' ∈ Finset.Icc (-(N_bin : ℤ)) (N_bin : ℤ) ∧ k < n_s k ∧ k < n'_s k ∧
      Nonempty (MagOrbitBounds (X_s k) (δ_s k) (L_bin m) (N_bin : ℝ) (n_s k)) ∧
      Nonempty (MagOrbitBounds (X'_s k) (δ_s k) (L_bin m') (N_bin : ℝ) (n'_s k)) := fun k => by
    obtain ⟨m, hm_mem, hIm⟩ := Set.mem_iUnion₂.mp (hI1 k)
    obtain ⟨_, _, hSm⟩ := Set.mem_iUnion₂.mp (hS1 k)
    obtain ⟨m', hm'_mem, hIm'⟩ := Set.mem_iUnion₂.mp (hI2 k)
    obtain ⟨_, _, hSm'⟩ := Set.mem_iUnion₂.mp (hS2 k)
    obtain ⟨χ, hrx⟩ := hregX k
    obtain ⟨χ', hrx'⟩ := hregX' k
    obtain ⟨⟨hn_gt, _⟩, B⟩ := mkMagOrbitBounds_of_bins hrx (hδpos k) hIm hSm (hδN k) (hp1 k)
    obtain ⟨⟨hn'_gt, _⟩, B'⟩ := mkMagOrbitBounds_of_bins hrx' (hδpos k) hIm' hSm' (hδN k) (hp2 k)
    refine ⟨m, m', hm_mem, hm'_mem, hn_gt, hn'_gt, ?_, ?_⟩
    · rw [max_self] at B; exact ⟨B⟩
    · rw [max_self] at B'; exact ⟨B'⟩
  choose m_s m'_s hm_mem hm'_mem hn_gt hn'_gt hB_ne hB'_ne using hbins
  obtain ⟨m_star, φ₁, hφ₁, hm_const⟩ := exists_subseq_const_of_mem_Icc (f := m_s) (fun k => hm_mem k)
  obtain ⟨m'_star, φ₂, hφ₂, hm'_const⟩ := exists_subseq_const_of_mem_Icc (f := fun k => m'_s (φ₁ k)) (fun k => hm'_mem (φ₁ k))
  let ψ₁ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ₁ : StrictMono ψ₁ := hφ₁.comp hφ₂
  obtain ⟨⟨c_bar, τ_star⟩, hc_ev, φ₃, hφ₃, hlim_ev₀⟩ :=
    hKeval_c.tendsto_subseq (x := fun k => ((Xsec (ψ₁ k)).encode, τ (ψ₁ k))) (fun k => hEv (ψ₁ k))
  let ψ₂ : ℕ → ℕ := ψ₁ ∘ φ₃
  have hψ₂ : StrictMono ψ₂ := hψ₁.comp hφ₃
  obtain ⟨c'_bar, hc'_sec, φ₄, hφ₄, hlim_X'⟩ :=
    hKsec_c.tendsto_subseq (x := fun k => (X'sec (ψ₂ k)).encode) (fun k => hK2 (ψ₂ k))
  let ρ : ℕ → ℕ := ψ₂ ∘ φ₄
  have hρ : StrictMono ρ := hψ₂.comp hφ₄
  have hlim_ev : Tendsto (fun k => ((Xsec (ρ k)).encode, τ (ρ k))) atTop (𝓝 (c_bar, τ_star)) :=
    hlim_ev₀.comp hφ₄.tendsto_atTop
  have hlim_X : Tendsto (fun k => (Xsec (ρ k)).encode) atTop (𝓝 c_bar) := (continuous_fst.tendsto _).comp hlim_ev
  have hlim_τ : Tendsto (fun k => τ (ρ k)) atTop (𝓝 τ_star) := (continuous_snd.tendsto _).comp hlim_ev
  have hc_sec : c_bar ∈ K_sec := hKsec_c.isClosed.mem_of_tendsto hlim_X (Eventually.of_forall fun k => hK1 (ρ k))
  obtain ⟨X_bar, χ_bar, hXbar_enc, _, hreg_bar⟩ := exists_crossing_of_mem_regularSecCodeSet (hKsec_sub hc_sec)
  obtain ⟨X'_bar, χ'_bar, hX'bar_enc, hsec'_bar, hreg'_bar⟩ := exists_crossing_of_mem_regularSecCodeSet (hKsec_sub hc'_sec)
  have hB_sub_ex : Nonempty (∀ k, MagOrbitBounds (X_s (ρ k)) (δ_s (ρ k)) (L_bin m_star) (N_bin : ℝ) (n_s (ρ k))) :=
    ⟨fun k => by
      have hm : m_s (ρ k) = m_star := hm_const (φ₂ (φ₃ (φ₄ k)))
      rw [← hm]; exact Classical.choice (hB_ne (ρ k))⟩
  have hB'_sub_ex : Nonempty (∀ k, MagOrbitBounds (X'_s (ρ k)) (δ_s (ρ k)) (L_bin m'_star) (N_bin : ℝ) (n'_s (ρ k))) :=
    ⟨fun k => by
      have hm' : m'_s (ρ k) = m'_star := hm'_const (φ₃ (φ₄ k))
      rw [← hm']; exact Classical.choice (hB'_ne (ρ k))⟩
  obtain ⟨B_sub⟩ := hB_sub_ex
  obtain ⟨B'_sub⟩ := hB'_sub_ex
  have hB_sec_eq : ∀ k, (B_sub k).X_sec = Xsec (ρ k) := fun k => by
    have h1 := (B_sub k).hX_sec
    have h2 : -(n_s (ρ k) : ℤ) = lastGeOneDateCode γ ((X_s (ρ k)).heightShift (Real.log (δ_s (ρ k)))).encode := by
      have := hn_gt (ρ k); dsimp [n_s] at this ⊢; omega
    rw [h1, h2]; rfl
  have hB'_sec_eq : ∀ k, (B'_sub k).X_sec = X'sec (ρ k) := fun k => by
    have h1 := (B'_sub k).hX_sec
    have h2 : -(n'_s (ρ k) : ℤ) = lastGeOneDateCode γ ((X'_s (ρ k)).heightShift (Real.log (δ_s (ρ k)))).encode := by
      have := hn'_gt (ρ k); dsimp [n'_s] at this ⊢; omega
    rw [h1, h2]; rfl
  have hone_div_tend : Tendsto (fun k : ℕ => 1 / (((ρ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hρ.tendsto_atTop
  have hsqz : ∀ {f : ℕ → ℝ}, (∀ k, 0 ≤ f k) → (∀ k, f k < 1 / (((ρ k : ℕ) : ℝ) + 1)) →
      Tendsto f atTop (𝓝 0) := fun hnn hlt => squeeze_zero hnn (fun k => (hlt k).le) hone_div_tend
  have hC₀_tot : 1 ≤ max C₀_aux (N_bin : ℝ) := hC₀_aux.trans (le_max_left _ _)
  have hbd_uv : ∀ k, |u_s (ρ k)| ≤ max C₀_aux (N_bin : ℝ) ∧ |v_s (ρ k)| ≤ max C₀_aux (N_bin : ℝ) ∧
      |κ_s (ρ k)| ≤ max C₀_aux (N_bin : ℝ) ∧ norm2 (V_s (ρ k)) ≤ max C₀_aux (N_bin : ℝ) ∧
      norm2 (X_s (ρ k)).E ≤ max C₀_aux (N_bin : ℝ) ∧ norm2 (X'_s (ρ k)).E ≤ max C₀_aux (N_bin : ℝ) ∧
      norm2 (X_s (ρ k)).Y ≤ max C₀_aux (N_bin : ℝ) ∧ norm2 (X'_s (ρ k)).Y ≤ max C₀_aux (N_bin : ℝ) := fun k => by
    obtain ⟨_, _, hI⟩ := Set.mem_iUnion₂.mp (hI1 (ρ k))
    obtain ⟨_, _, hI'⟩ := Set.mem_iUnion₂.mp (hI2 (ρ k))
    exact ⟨(hAux (ρ k)).1.trans (le_max_left _ _), (hAux (ρ k)).2.1.trans (le_max_left _ _),
      (hAux (ρ k)).2.2.1.trans (le_max_left _ _), (hAux (ρ k)).2.2.2.trans (le_max_left _ _),
      hI.2.2.2.2.2.2.1.trans (le_max_right _ _), hI'.2.2.2.2.2.2.1.trans (le_max_right _ _),
      hI.2.2.2.2.2.2.2.1.trans (le_max_right _ _), hI'.2.2.2.2.2.2.2.1.trans (le_max_right _ _)⟩
  exact false_of_convergent_bad_seq hR23 hε₀ hC₀_tot hKeval_cont
    (fun k => δ_s (ρ k)) (fun k => X_s (ρ k)) (fun k => X'_s (ρ k))
    (fun k => V_s (ρ k)) (fun k => κ_s (ρ k)) (fun k => u_s (ρ k)) (fun k => v_s (ρ k))
    (fun k => D_s (ρ k)) (fun k => n_s (ρ k)) (fun k => n'_s (ρ k)) B_sub B'_sub
    (fun k => hregX (ρ k))
    (hsqz (fun k => (hδpos (ρ k)).le) (fun k => hδ_lt (ρ k)))
    (tendsto_atTop_mono (fun k => (hn_gt (ρ k)).le) hρ.tendsto_atTop)
    (fun k => hsched (ρ k)) (fun k => hphase (ρ k)) (fun k => hD_eq (ρ k))
    (hsqz (fun _ => abs_nonneg _) (fun k => hm_e (ρ k))) hbd_uv
    (hsqz (fun k => div_nonneg (abs_nonneg _) (hδpos (ρ k)).le) (fun k => hA_e (ρ k)))
    (hsqz (fun k => div_nonneg (norm2_nonneg _) (hδpos (ρ k)).le) (fun k => hD_e (ρ k)))
    (hsqz (fun _ => norm2_nonneg _) (fun k => hY_e (ρ k)))
    hreg_bar hreg'_bar hsec'_bar
    (by simp_rw [hB_sec_eq, hXbar_enc]; exact hlim_X)
    (by simp_rw [hB'_sec_eq, hX'bar_enc]; exact hlim_X')
    hlim_τ (by rwa [hXbar_enc])
    (fun k => by rw [hB_sec_eq k]; exact hEv (ρ k))
    (fun k => by rw [hB_sec_eq k, hB'_sec_eq k]; exact hDistBad (ρ k))

/-- **General Probabilistic Magnification Comparison (`R26` L91–172):**
Covers BOTH the row side `(V, κ) = (Γ_dot, k_dot)` and the column side `(V, κ) = (Y, 0)` where
`borelAlpha γ X.encode X.Y 0 = 1`. -/
theorem prob_codeDist_recenter_tendsto_zero {γ : ℝ} (hR23 : RegularProfilesProp)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) [∀ δ, IsProbabilityMeasure (P δ)]
    (X X' : ℝ → Ω → LabeledCrossing γ)
    (V : ℝ → Ω → ℝ × ℝ) (κ u v : ℝ → Ω → ℝ) (D_init : ℝ → Ω → ℝ × ℝ)
    (μ_init μ_sec : Measure CrossingCode) [IsProbabilityMeasure μ_init] [IsProbabilityMeasure μ_sec]
    (hμ_init_reg : μ_init (RegularCodeSet γ) = 1)
    (hμ_sec_reg : μ_sec (RegularSecCodeSet γ) = 1)
    (hX_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (P δ { ω | (X δ ω).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (μ_init s).toReal))
    (hX'_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (P δ { ω | (X' δ ω).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (μ_init s).toReal))
    (hXsec_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (P δ { ω | (toLastGeOneSection ((X δ ω).heightShift (Real.log δ))).encode ∈ s }).toReal)
        (𝓝[>] 0) (𝓝 (μ_sec s).toReal))
    (hX'sec_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (P δ { ω | (toLastGeOneSection ((X' δ ω).heightShift (Real.log δ))).encode ∈ s }).toReal)
        (𝓝[>] 0) (𝓝 (μ_sec s).toReal))
    (htight_aux : ∀ η > 0, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ δ in 𝓝[>] 0,
      (P δ { ω | ¬(|u δ ω| ≤ C₀ ∧ |v δ ω| ≤ C₀ ∧ |κ δ ω| ≤ C₀ ∧ norm2 (V δ ω) ≤ C₀) }).toReal < η)
    (hcompact_eval : ∀ η > 0, ∃ K : Set (CrossingCode × ℝ), IsCompact K ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K ∧
      ∀ᶠ δ in 𝓝[>] 0, (P δ { ω | ((toLastGeOneSection ((X δ ω).heightShift (Real.log δ))).encode,
        v δ ω + borelAlpha γ (X δ ω).encode (V δ ω) (κ δ ω) * u δ ω) ∉ K }).toReal < η)
    (GoodA : ℝ → Set Ω)
    (hGoodA_spec : ∀ δ, ∀ ω ∈ GoodA δ,
      (∃ χ, IsScheduleRegular (X δ ω).label.scale (X δ ω).label.schedule (X δ ω).point (X δ ω).E (X δ ω).Y χ) ∧
      (∃ χ', IsScheduleRegular (X' δ ω).label.scale (X' δ ω).label.schedule (X' δ ω).point (X' δ ω).E (X' δ ω).Y χ') ∧
      (X' δ ω).label.schedule = (X δ ω).label.schedule ∧
      (X' δ ω).point.1.val = (X δ ω).point.1.val ∧
      (X δ ω).point.2 + radianLiftProj (D_init δ ω) = (X' δ ω).point.2)
    (hGoodA_tend : Tendsto (fun δ => (P δ (GoodA δ)ᶜ).toReal) (𝓝[>] 0) (𝓝 0))
    (hmul_err : ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ |(X' δ ω).label.multiplier - (X δ ω).label.multiplier| }).toReal) (𝓝[>] 0) (𝓝 0))
    (herr_A : ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ |(X' δ ω).label.scale - (X δ ω).label.scale - δ * u δ ω * κ δ ω| / δ }).toReal) (𝓝[>] 0) (𝓝 0))
    (herr_D : ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ norm2 (D_init δ ω - δ • (u δ ω • V δ ω + v δ ω • (X δ ω).Y)) / δ }).toReal) (𝓝[>] 0) (𝓝 0))
    (herr_Y : ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ norm2 ((X' δ ω).Y - (X δ ω).Y) }).toReal) (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ codeDist
      (toLastGeOneSection ((X' δ ω).heightShift (Real.log δ))).encode
      (borelRecenterCode γ (toLastGeOneSection ((X δ ω).heightShift (Real.log δ))).encode
        (v δ ω + borelAlpha γ (X δ ω).encode (V δ ω) (κ δ ω) * u δ ω)) }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  intro ε₀ hε₀
  let Xsec : ℝ → Ω → LabeledCrossing γ := fun δ ω => toLastGeOneSection ((X δ ω).heightShift (Real.log δ))
  let X'sec : ℝ → Ω → LabeledCrossing γ := fun δ ω => toLastGeOneSection ((X' δ ω).heightShift (Real.log δ))
  let τ : ℝ → Ω → ℝ := fun δ ω => v δ ω + borelAlpha γ (X δ ω).encode (V δ ω) (κ δ ω) * u δ ω
  let DistBad : ℝ → Set Ω := fun δ =>
    { ω | ε₀ ≤ codeDist (X'sec δ ω).encode (borelRecenterCode γ (Xsec δ ω).encode (τ δ ω)) }
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨η₀, hη₀, hfreq⟩ := hnot
  obtain ⟨N_bin, _, hInit_lt, hSec_lt⟩ := exists_N_bin_lt μ_init μ_sec hμ_init_reg hμ_sec_reg (by linarith : (0 : ℝ) < η₀ / 20)
  have hεK_ne : ENNReal.ofReal (η₀ / 20) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨K_sec, hKsec_sub, hKsec_c, hKsec_diff, _⟩ :=
    exists_compact_continuousOn_of_measurable μ_sec (f := id) measurable_id (measurableSet_regularSecCodeSet γ) hεK_ne
  have hKsec_compl_lt : (μ_sec K_secᶜ).toReal < η₀ / 20 := by
    have h1 : μ_sec K_secᶜ ≤ μ_sec (RegularSecCodeSet γ \ K_sec) := by
      have h2 : K_secᶜ ⊆ (RegularSecCodeSet γ \ K_sec) ∪ (RegularSecCodeSet γ)ᶜ := fun c hc => by
        by_cases hr : c ∈ RegularSecCodeSet γ; exact Or.inl ⟨hr, hc⟩; exact Or.inr hr
      calc μ_sec K_secᶜ ≤ μ_sec (RegularSecCodeSet γ \ K_sec) + μ_sec (RegularSecCodeSet γ)ᶜ :=
            (measure_mono h2).trans (measure_union_le _ _)
        _ = μ_sec (RegularSecCodeSet γ \ K_sec) := by
            rw [prob_compl_eq_one_sub (measurableSet_regularSecCodeSet γ), hμ_sec_reg, tsub_self, add_zero]
    exact ENNReal.toReal_lt_of_lt_ofReal (h1.trans_lt hKsec_diff)
  obtain ⟨C₀_aux, hC₀_aux, hAux_ev⟩ := htight_aux (η₀ / 20) (by linarith)
  obtain ⟨K_eval, hKeval_c, hKeval_cont, hEval_ev⟩ := hcompact_eval (η₀ / 20) (by linarith)
  have hFixed_ev : ∀ᶠ δ in 𝓝[>] 0,
      (P δ { ω | (X δ ω).encode ∉ InitSet γ N_bin ∨ (X' δ ω).encode ∉ InitSet γ N_bin ∨
        (Xsec δ ω).encode ∉ SecSet γ N_bin ∨ (X'sec δ ω).encode ∉ SecSet γ N_bin ∨
        (Xsec δ ω).encode ∉ K_sec ∨ (X'sec δ ω).encode ∉ K_sec ∨
        ¬(|u δ ω| ≤ C₀_aux ∧ |v δ ω| ≤ C₀_aux ∧ |κ δ ω| ≤ C₀_aux ∧ norm2 (V δ ω) ≤ C₀_aux) ∨
        ((Xsec δ ω).encode, τ δ ω) ∉ K_eval }).toReal < η₀ / 2 := by
    have hev1 := (hX_law (InitSet γ N_bin)ᶜ (measurableSet_initSet γ N_bin).compl).eventually (Iio_mem_nhds hInit_lt)
    have hev2 := (hX'_law (InitSet γ N_bin)ᶜ (measurableSet_initSet γ N_bin).compl).eventually (Iio_mem_nhds hInit_lt)
    have hev3 := (hXsec_law (SecSet γ N_bin)ᶜ (measurableSet_secSet γ N_bin).compl).eventually (Iio_mem_nhds hSec_lt)
    have hev4 := (hX'sec_law (SecSet γ N_bin)ᶜ (measurableSet_secSet γ N_bin).compl).eventually (Iio_mem_nhds hSec_lt)
    have hev5 := (hXsec_law K_secᶜ hKsec_c.isClosed.measurableSet.compl).eventually (Iio_mem_nhds hKsec_compl_lt)
    have hev6 := (hX'sec_law K_secᶜ hKsec_c.isClosed.measurableSet.compl).eventually (Iio_mem_nhds hKsec_compl_lt)
    filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6, hAux_ev, hEval_ev] with δ h1 h2 h3 h4 h5 h6 h7 h8
    have hunion : ∀ (A B : Set Ω), (P δ (A ∪ B)).toReal ≤ (P δ A).toReal + (P δ B).toReal := fun A B => by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le (μ := P δ) A B)
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    let E1 : Set Ω := { ω | (X δ ω).encode ∈ (InitSet γ N_bin)ᶜ }
    let E2 : Set Ω := { ω | (X' δ ω).encode ∈ (InitSet γ N_bin)ᶜ }
    let E3 : Set Ω := { ω | (Xsec δ ω).encode ∈ (SecSet γ N_bin)ᶜ }
    let E4 : Set Ω := { ω | (X'sec δ ω).encode ∈ (SecSet γ N_bin)ᶜ }
    let E5 : Set Ω := { ω | (Xsec δ ω).encode ∈ K_secᶜ }
    let E6 : Set Ω := { ω | (X'sec δ ω).encode ∈ K_secᶜ }
    let E7 : Set Ω := { ω | ¬(|u δ ω| ≤ C₀_aux ∧ |v δ ω| ≤ C₀_aux ∧ |κ δ ω| ≤ C₀_aux ∧ norm2 (V δ ω) ≤ C₀_aux) }
    let E8 : Set Ω := { ω | ((Xsec δ ω).encode, τ δ ω) ∉ K_eval }
    have hE_eq : { ω | (X δ ω).encode ∉ InitSet γ N_bin ∨ (X' δ ω).encode ∉ InitSet γ N_bin ∨
        (Xsec δ ω).encode ∉ SecSet γ N_bin ∨ (X'sec δ ω).encode ∉ SecSet γ N_bin ∨
        (Xsec δ ω).encode ∉ K_sec ∨ (X'sec δ ω).encode ∉ K_sec ∨
        ¬(|u δ ω| ≤ C₀_aux ∧ |v δ ω| ≤ C₀_aux ∧ |κ δ ω| ≤ C₀_aux ∧ norm2 (V δ ω) ≤ C₀_aux) ∨
        ((Xsec δ ω).encode, τ δ ω) ∉ K_eval } =
        E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ (E6 ∪ (E7 ∪ E8)))))) := by ext ω; simp [E1, E2, E3, E4, E5, E6, E7, E8]
    rw [hE_eq]
    have u1 := hunion E1 (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ (E6 ∪ (E7 ∪ E8))))))
    have u2 := hunion E2 (E3 ∪ (E4 ∪ (E5 ∪ (E6 ∪ (E7 ∪ E8)))))
    have u3 := hunion E3 (E4 ∪ (E5 ∪ (E6 ∪ (E7 ∪ E8))))
    have u4 := hunion E4 (E5 ∪ (E6 ∪ (E7 ∪ E8)))
    have u5 := hunion E5 (E6 ∪ (E7 ∪ E8))
    have u6 := hunion E6 (E7 ∪ E8)
    have u7 := hunion E7 E8
    have h1' : (P δ E1).toReal < η₀ / 20 := h1
    have h2' : (P δ E2).toReal < η₀ / 20 := h2
    have h3' : (P δ E3).toReal < η₀ / 20 := h3
    have h4' : (P δ E4).toReal < η₀ / 20 := h4
    have h5' : (P δ E5).toReal < η₀ / 20 := h5
    have h6' : (P δ E6).toReal < η₀ / 20 := h6
    have h7' : (P δ E7).toReal < η₀ / 20 := h7
    have h8' : (P δ E8).toReal < η₀ / 20 := h8
    linarith
  have hex_step : ∀ m : ℕ, ∃ (δ : ℝ) (ω : Ω),
      0 < δ ∧ δ < 1 / ((m : ℝ) + 1) ∧ δ * (N_bin : ℝ) < 1 ∧
      ω ∈ DistBad δ ∧ ω ∈ GoodA δ ∧
      (X δ ω).encode ∈ InitSet γ N_bin ∧ (X' δ ω).encode ∈ InitSet γ N_bin ∧
      (Xsec δ ω).encode ∈ SecSet γ N_bin ∧ (X'sec δ ω).encode ∈ SecSet γ N_bin ∧
      (Xsec δ ω).encode ∈ K_sec ∧ (X'sec δ ω).encode ∈ K_sec ∧
      (|u δ ω| ≤ C₀_aux ∧ |v δ ω| ≤ C₀_aux ∧ |κ δ ω| ≤ C₀_aux ∧ norm2 (V δ ω) ≤ C₀_aux) ∧
      ((Xsec δ ω).encode, τ δ ω) ∈ K_eval ∧
      (∀ r : ℕ, r ≤ m → δ * norm2 (codeShiftDate γ (-(r : ℤ)) (X δ ω).encode).2.2.2.2.2.2 < 1) ∧
      (∀ r : ℕ, r ≤ m → δ * norm2 (codeShiftDate γ (-(r : ℤ)) (X' δ ω).encode).2.2.2.2.2.2 < 1) ∧
      |(X' δ ω).label.multiplier - (X δ ω).label.multiplier| < 1 / ((m : ℝ) + 1) ∧
      |(X' δ ω).label.scale - (X δ ω).label.scale - δ * u δ ω * κ δ ω| / δ < 1 / ((m : ℝ) + 1) ∧
      norm2 (D_init δ ω - δ • (u δ ω • V δ ω + v δ ω • (X δ ω).Y)) / δ < 1 / ((m : ℝ) + 1) ∧
      norm2 ((X' δ ω).Y - (X δ ω).Y) < 1 / ((m : ℝ) + 1) := by
    intro m
    let εm : ℝ := 1 / ((m : ℝ) + 1)
    have hεm : 0 < εm := by dsimp [εm]; positivity
    have hev_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < εm ∧ δ * (N_bin : ℝ) < 1 := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < εm :=
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hεm)
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * (N_bin : ℝ) < 1 := by
        have ht : Tendsto (fun δ : ℝ => δ * (N_bin : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const (N_bin : ℝ)
        exact ht.eventually (Iio_mem_nhds zero_lt_one)
      exact h1.and h2
    have hη20 : (0 : ℝ) < η₀ / 20 := by linarith
    have hev_van : ∀ᶠ δ in 𝓝[>] 0,
        (P δ (GoodA δ)ᶜ).toReal < η₀ / 20 ∧
        (P δ { ω | ∃ r : ℕ, r ≤ m ∧ (1 : ℝ) ≤ δ * norm2 (codeShiftDate γ (-(r : ℤ)) (X δ ω).encode).2.2.2.2.2.2 }).toReal < η₀ / 20 ∧
        (P δ { ω | ∃ r : ℕ, r ≤ m ∧ (1 : ℝ) ≤ δ * norm2 (codeShiftDate γ (-(r : ℤ)) (X' δ ω).encode).2.2.2.2.2.2 }).toReal < η₀ / 20 ∧
        (P δ { ω | εm ≤ |(X' δ ω).label.multiplier - (X δ ω).label.multiplier| }).toReal < η₀ / 20 ∧
        (P δ { ω | εm ≤ |(X' δ ω).label.scale - (X δ ω).label.scale - δ * u δ ω * κ δ ω| / δ }).toReal < η₀ / 20 ∧
        (P δ { ω | εm ≤ norm2 (D_init δ ω - δ • (u δ ω • V δ ω + v δ ω • (X δ ω).Y)) / δ }).toReal < η₀ / 20 ∧
        (P δ { ω | εm ≤ norm2 ((X' δ ω).Y - (X δ ω).Y) }).toReal < η₀ / 20 :=
      (hGoodA_tend.eventually (Iio_mem_nhds hη20)).and
        (((tendsto_prob_past_vel_ge_one P X μ_init hX_law m).eventually (Iio_mem_nhds hη20)).and
        (((tendsto_prob_past_vel_ge_one P X' μ_init hX'_law m).eventually (Iio_mem_nhds hη20)).and
        (((hmul_err εm hεm).eventually (Iio_mem_nhds hη20)).and
        (((herr_A εm hεm).eventually (Iio_mem_nhds hη20)).and
        (((herr_D εm hεm).eventually (Iio_mem_nhds hη20)).and
         ((herr_Y εm hεm).eventually (Iio_mem_nhds hη20)))))))
    have hpos_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have hcomb := hpos_ev.and (hev_small.and (hFixed_ev.and hev_van))
    obtain ⟨δ, hδ_ge, hδpos, ⟨hδ_lt, hδN⟩, hfix_lt, hgA, hp1, hp2, hm_e, hA_e, hD_e, hY_e⟩ :=
      (hfreq.and_eventually hcomb).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hδ_ge
    let B0 : Set Ω := { ω | (X δ ω).encode ∉ InitSet γ N_bin ∨ (X' δ ω).encode ∉ InitSet γ N_bin ∨
      (Xsec δ ω).encode ∉ SecSet γ N_bin ∨ (X'sec δ ω).encode ∉ SecSet γ N_bin ∨
      (Xsec δ ω).encode ∉ K_sec ∨ (X'sec δ ω).encode ∉ K_sec ∨
      ¬(|u δ ω| ≤ C₀_aux ∧ |v δ ω| ≤ C₀_aux ∧ |κ δ ω| ≤ C₀_aux ∧ norm2 (V δ ω) ≤ C₀_aux) ∨
      ((Xsec δ ω).encode, τ δ ω) ∉ K_eval }
    let B1 : Set Ω := (GoodA δ)ᶜ
    let B2 : Set Ω := { ω | ∃ r : ℕ, r ≤ m ∧ (1 : ℝ) ≤ δ * norm2 (codeShiftDate γ (-(r : ℤ)) (X δ ω).encode).2.2.2.2.2.2 }
    let B3 : Set Ω := { ω | ∃ r : ℕ, r ≤ m ∧ (1 : ℝ) ≤ δ * norm2 (codeShiftDate γ (-(r : ℤ)) (X' δ ω).encode).2.2.2.2.2.2 }
    let B4 : Set Ω := { ω | εm ≤ |(X' δ ω).label.multiplier - (X δ ω).label.multiplier| }
    let B5 : Set Ω := { ω | εm ≤ |(X' δ ω).label.scale - (X δ ω).label.scale - δ * u δ ω * κ δ ω| / δ }
    let B6 : Set Ω := { ω | εm ≤ norm2 (D_init δ ω - δ • (u δ ω • V δ ω + v δ ω • (X δ ω).Y)) / δ }
    let B7 : Set Ω := { ω | εm ≤ norm2 ((X' δ ω).Y - (X δ ω).Y) }
    let BadTot : Set Ω := B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7
    have hBadTot_lt : (P δ BadTot).toReal < η₀ := by
      have hunion : ∀ (A B : Set Ω), (P δ (A ∪ B)).toReal ≤ (P δ A).toReal + (P δ B).toReal := fun A B => by
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le (μ := P δ) A B)
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      have u1 := hunion (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7
      have u2 := hunion (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
      have u3 := hunion (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4) B5
      have u4 := hunion (B0 ∪ B1 ∪ B2 ∪ B3) B4
      have u5 := hunion (B0 ∪ B1 ∪ B2) B3
      have u6 := hunion (B0 ∪ B1) B2
      have u7 := hunion B0 B1
      dsimp only [BadTot]; linarith
    have hne : (DistBad δ \ BadTot).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := P δ) hempty)
      linarith
    obtain ⟨ω, hωD, hωNB⟩ := hne
    simp only [BadTot, B0, B1, B2, B3, B4, B5, B6, B7, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hωNB
    rcases hωNB with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    push Not at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact ⟨δ, ω, hδpos, hδ_lt, hδN, hωD, h9, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12, h13, h14, h15⟩
  choose δ_s ω_s hδpos hδ_lt hδN hDistBad hGA hI1 hI2 hS1 hS2 hK1 hK2 hAux hEv hp1 hp2 hm_e hA_e hD_e hY_e using hex_step
  exact false_of_distBad_seq hR23 hε₀ hC₀_aux hKsec_sub hKsec_c hKeval_c hKeval_cont
    δ_s (fun k => X (δ_s k) (ω_s k)) (fun k => X' (δ_s k) (ω_s k))
    (fun k => V (δ_s k) (ω_s k)) (fun k => κ (δ_s k) (ω_s k))
    (fun k => u (δ_s k) (ω_s k)) (fun k => v (δ_s k) (ω_s k)) (fun k => D_init (δ_s k) (ω_s k))
    hδpos hδ_lt hδN hDistBad
    (fun k => (hGoodA_spec _ _ (hGA k)).1) (fun k => (hGoodA_spec _ _ (hGA k)).2.1)
    (fun k => (hGoodA_spec _ _ (hGA k)).2.2.1) (fun k => (hGoodA_spec _ _ (hGA k)).2.2.2.1)
    (fun k => (hGoodA_spec _ _ (hGA k)).2.2.2.2)
    hI1 hI2 hS1 hS2 hK1 hK2 hAux hEv hp1 hp2 hm_e hA_e hD_e hY_e

end SmallParameterStandardMap.R27.Step6
