module

public import SmallParameterStandardMap.TwoPeak.R18.Step1_MaximalSublinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # `R18` Step 1b: `L¹` Kingman Subadditive Ergodic Theorem (`R18` L70–76) -/

namespace SmallParameterStandardMap.TwoPeak.R18
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

private lemma ennreal_tendsto_const_add_inv_succ (A : ℝ≥0∞) :
    Tendsto (fun k : ℕ => A + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 A) := by
  have henn : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hadd : Continuous (fun z : ℝ≥0∞ => A + z) := continuous_const.add continuous_id
  simpa only [Function.comp_def, add_zero] using (hadd.tendsto 0).comp henn

private lemma ennreal_liminf_add_const_le (a : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    Filter.liminf (fun n => a n + c) atTop ≤ Filter.liminf a atTop + c := by
  by_cases htop : Filter.liminf a atTop = ⊤
  · rw [htop, top_add]; exact le_top
  · refine ge_of_tendsto' (ennreal_tendsto_const_add_inv_succ (Filter.liminf a atTop + c)) fun k => ?_
    let δ : ℝ≥0∞ := ENNReal.ofReal (1 / ((k : ℝ) + 1))
    have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right htop hδ.ne')
    refine Filter.liminf_le_of_frequently_le' (hfreq.mono fun n hn => ?_)
    calc a n + c ≤ (Filter.liminf a atTop + δ) + c := add_le_add hn.le le_rfl
      _ = (Filter.liminf a atTop + c) + δ := by ac_rfl

/-- A nonnegative measurable subadditive cocycle over `T : X → X` (no boundedness hypothesis). -/
structure SubadditiveCocycle (X : Type*) [MeasurableSpace X] (T : X → X) where
  val : ℕ → X → ℝ
  val_zero : ∀ x, val 0 x = 0
  measurable : ∀ n, Measurable (val n)
  nonneg : ∀ n x, 0 ≤ val n x
  subadd : ∀ m n x, val (m + n) x ≤ val m x + val n (T^[m] x)

namespace SubadditiveCocycle

variable {X : Type*} [MeasurableSpace X] {T : X → X} (C : SubadditiveCocycle X T)

lemma val_le_birkhoffSum (n : ℕ) (x : X) : C.val n x ≤ birkhoffSum T (C.val 1) n x := by
  induction n with
  | zero => simp [C.val_zero, birkhoffSum]
  | succ n ih => rw [birkhoffSum_succ_apply]; exact (C.subadd n 1 x).trans (add_le_add ih le_rfl)

/-- Lower asymptotic rate in `ℝ≥0∞` (where `liminf` requires no boundedness hypotheses). -/
noncomputable def rateENN (x : X) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ => ENNReal.ofReal (C.val (n + 1) x / ((n + 1 : ℕ) : ℝ))) atTop
/-- Real pointwise asymptotic rate `g(x) = liminf (F_n(x) / n) ≥ 0`. -/
noncomputable def rate (x : X) : ℝ := (C.rateENN x).toReal
lemma measurable_rateENN : Measurable C.rateENN :=
  Measurable.liminf fun n => ((C.measurable (n + 1)).div_const _).ennreal_ofReal
lemma measurable_rate : Measurable C.rate := C.measurable_rateENN.ennreal_toReal
lemma rate_nonneg (x : X) : 0 ≤ C.rate x := ENNReal.toReal_nonneg

lemma rateENN_le_shift (x : X) : C.rateENN x ≤ C.rateENN (T x) := by
  dsimp only [rateENN]
  have h1_zero : Tendsto (fun n : ℕ => ENNReal.ofReal (C.val 1 x / ((n + 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => C.val 1 x / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  refine ge_of_tendsto' (ennreal_tendsto_const_add_inv_succ _) fun k => ?_
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_enn : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hstep : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C.val (n + 2) x / ((n + 2 : ℕ) : ℝ)) ≤
      ENNReal.ofReal (C.val (n + 1) (T x) / ((n + 1 : ℕ) : ℝ)) + ENNReal.ofReal ε := by
    filter_upwards [h1_zero.eventually (gt_mem_nhds hε_enn)] with n hn
    have hsub := C.subadd 1 (n + 1) x
    rw [Function.iterate_one, show 1 + (n + 1) = n + 2 by omega] at hsub
    have hdiv : C.val (n + 2) x / ((n + 2 : ℕ) : ℝ) ≤
        C.val 1 x / ((n + 2 : ℕ) : ℝ) + C.val (n + 1) (T x) / ((n + 1 : ℕ) : ℝ) :=
      calc C.val (n + 2) x / ((n + 2 : ℕ) : ℝ)
          ≤ (C.val 1 x + C.val (n + 1) (T x)) / ((n + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsub (by positivity)
        _ = C.val 1 x / ((n + 2 : ℕ) : ℝ) + C.val (n + 1) (T x) / ((n + 2 : ℕ) : ℝ) :=
            add_div _ _ _
        _ ≤ C.val 1 x / ((n + 2 : ℕ) : ℝ) + C.val (n + 1) (T x) / ((n + 1 : ℕ) : ℝ) :=
            add_le_add le_rfl (div_le_div_of_nonneg_left (C.nonneg _ _) (by positivity)
              (by exact_mod_cast (show n + 1 ≤ n + 2 by omega)))
    calc ENNReal.ofReal (C.val (n + 2) x / ((n + 2 : ℕ) : ℝ))
        ≤ ENNReal.ofReal (C.val 1 x / ((n + 2 : ℕ) : ℝ) +
            C.val (n + 1) (T x) / ((n + 1 : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (C.val 1 x / ((n + 2 : ℕ) : ℝ)) +
            ENNReal.ofReal (C.val (n + 1) (T x) / ((n + 1 : ℕ) : ℝ)) :=
          ENNReal.ofReal_add (div_nonneg (C.nonneg _ _) (by positivity))
            (div_nonneg (C.nonneg _ _) (by positivity))
      _ ≤ ENNReal.ofReal (C.val (n + 1) (T x) / ((n + 1 : ℕ) : ℝ)) + ENNReal.ofReal ε := by
          rw [add_comm]; exact add_le_add le_rfl hn.le
  rw [← Filter.liminf_nat_add
    (fun n : ℕ => ENNReal.ofReal (C.val (n + 1) x / ((n + 1 : ℕ) : ℝ))) 1]
  exact (Filter.liminf_le_liminf hstep).trans (ennreal_liminf_add_const_le _ _)

section Measure

variable {μ : Measure X}

lemma integrable_val (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) (n : ℕ) :
    Integrable (C.val n) μ := by
  have hbirk : Integrable (birkhoffSum T (C.val 1) n) μ :=
    integrable_finsetSum (Finset.range n) (f := fun k x => C.val 1 (T^[k] x))
      fun k _ => (hT.iterate k).integrable_comp_of_integrable hInt1
  refine hbirk.mono' (C.measurable n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (C.nonneg n x)]; exact C.val_le_birkhoffSum n x

lemma lintegral_rateENN_le (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    (∫⁻ x, C.rateENN x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (C.val 1 x) ∂μ := by
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := μ) (u := atTop)
    (f := fun n x => ENNReal.ofReal (C.val (n + 1) x / ((n + 1 : ℕ) : ℝ)))
    (fun n => ((C.measurable (n + 1)).div_const _).ennreal_ofReal)
  refine hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hb
  refine (hn n le_rfl).trans ?_
  have hint_n := C.integrable_val hT hInt1 (n + 1)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_n.div_const _)
    (Eventually.of_forall fun _ => div_nonneg (C.nonneg _ _) (by positivity)),
    ← ofReal_integral_eq_lintegral_ofReal hInt1 (Eventually.of_forall (C.nonneg 1))]
  apply ENNReal.ofReal_le_ofReal; rw [integral_div]
  have hbirk_int : Integrable (birkhoffSum T (C.val 1) (n + 1)) μ :=
    integrable_finsetSum (Finset.range (n + 1)) (f := fun k x => C.val 1 (T^[k] x))
      fun k _ => (hT.iterate k).integrable_comp_of_integrable hInt1
  have hbirk_le := integral_mono hint_n hbirk_int (C.val_le_birkhoffSum (n + 1))
  have hbirk_eq : (∫ x, birkhoffSum T (C.val 1) (n + 1) x ∂μ) =
      ((n + 1 : ℕ) : ℝ) * ∫ x, C.val 1 x ∂μ := by
    unfold birkhoffSum
    rw [integral_finsetSum (Finset.range (n + 1)) (f := fun k x => C.val 1 (T^[k] x))
      (fun k _ => (hT.iterate k).integrable_comp_of_integrable hInt1)]
    have hterm : ∀ k ∈ Finset.range (n + 1), (∫ x, C.val 1 (T^[k] x) ∂μ) = ∫ x, C.val 1 x ∂μ :=
      fun k _ => integral_comp_measurePreserving (hT.iterate k) hInt1.aestronglyMeasurable
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity), mul_comm]; linarith

lemma ae_rateENN_lt_top (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    ∀ᵐ x ∂μ, C.rateENN x < ⊤ := by
  refine ae_lt_top C.measurable_rateENN (lt_of_le_of_lt (C.lintegral_rateENN_le hT hInt1) ?_).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hInt1 (Eventually.of_forall (C.nonneg 1))]
  exact ENNReal.ofReal_lt_top

lemma integrable_rate (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    Integrable C.rate μ := by
  refine ⟨C.measurable_rate.aestronglyMeasurable, ?_⟩
  have hlt : (∫⁻ x, C.rateENN x ∂μ) < ⊤ := by
    refine lt_of_le_of_lt (C.lintegral_rateENN_le hT hInt1) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hInt1 (Eventually.of_forall (C.nonneg 1))]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
  filter_upwards [C.ae_rateENN_lt_top hT hInt1] with x hx
  dsimp only [HasFiniteIntegral, rate]
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

lemma ae_rate_shift (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    ∀ᵐ x ∂μ, C.rate (T x) = C.rate x := by
  have hint := C.integrable_rate hT hInt1
  have hintT : Integrable (fun x => C.rate (T x)) μ := hT.integrable_comp_of_integrable hint
  have hle_ae : ∀ᵐ x ∂μ, C.rate x ≤ C.rate (T x) := by
    filter_upwards [C.ae_rateENN_lt_top hT hInt1,
      (hT.quasiMeasurePreserving.ae (C.ae_rateENN_lt_top hT hInt1))] with x _ hxT
    exact ENNReal.toReal_mono hxT.ne (C.rateENN_le_shift x)
  have hdiff_int : ∫ x, (C.rate (T x) - C.rate x) ∂μ = 0 := by
    rw [integral_sub hintT hint, integral_comp_measurePreserving hT hint.aestronglyMeasurable,
      sub_self]
  have hae0 : (fun x => C.rate (T x) - C.rate x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hle_ae.mono fun _ h => sub_nonneg.mpr h)
      (hintT.sub hint)).mp hdiff_int
  filter_upwards [hae0] with x hx; exact sub_eq_zero.mp hx

lemma ae_rate_iterate (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    ∀ᵐ x ∂μ, ∀ k : ℕ, C.rate (T^[k] x) = C.rate x := by
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, C.rate (T (T^[k] x)) = C.rate (T^[k] x) :=
    ae_all_iff.mpr fun k => (hT.iterate k).quasiMeasurePreserving.ae (C.ae_rate_shift hT hInt1)
  filter_upwards [hall] with x hx k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hx k, ih]

private noncomputable def badBlockSet (t : ℝ) (M : ℕ) : Set X :=
  (⋃ j ∈ Set.Ioc 0 M, { x | C.val j x ≤ (j : ℝ) * (C.rate x + t) })ᶜ
private noncomputable def badStepObs (t : ℝ) (M : ℕ) : X → ℝ :=
  (C.badBlockSet t M).indicator (C.val 1)
private lemma measurableSet_badBlockSet (t : ℝ) (M : ℕ) : MeasurableSet (C.badBlockSet t M) :=
  (MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
    measurableSet_le (C.measurable j) (measurable_const.mul (C.measurable_rate.add_const t))).compl
private lemma measurable_badStepObs (t : ℝ) (M : ℕ) : Measurable (C.badStepObs t M) :=
  (C.measurable 1).indicator (C.measurableSet_badBlockSet t M)
private lemma badStepObs_bounds (t : ℝ) (M : ℕ) (x : X) :
    0 ≤ C.badStepObs t M x ∧ C.badStepObs t M x ≤ C.val 1 x := by
  classical
  by_cases hx : x ∈ C.badBlockSet t M <;> simp [badStepObs, hx, C.nonneg 1 x]

private lemma exists_good_block_of_lt_top {x : X} (hfin : C.rateENN x < ⊤) {t : ℝ} (ht : 0 < t) :
    ∃ j : ℕ, 0 < j ∧ C.val j x ≤ (j : ℝ) * (C.rate x + t) := by
  have hlt : C.rateENN x < ENNReal.ofReal (C.rate x + t) := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (C.rate_nonneg x) ht)).mpr
      (lt_add_of_pos_right _ ht)
  obtain ⟨m, _, hm⟩ := Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt) 0
  have hreal : C.val (m + 1) x / ((m + 1 : ℕ) : ℝ) < C.rate x + t := by
    by_contra hge; push Not at hge; exact hm.not_ge (ENNReal.ofReal_le_ofReal hge)
  exact ⟨m + 1, Nat.succ_pos m,
    by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mp hreal]⟩

/-- Block concatenation inequality (`R18` eq. on L72). -/
private lemma block_concat_bound {t : ℝ} (ht : 0 ≤ t) (M N : ℕ) {x : X}
    (hinv : ∀ k : ℕ, C.rate (T^[k] x) = C.rate x) :
    C.val N x ≤ (N : ℝ) * (C.rate x + t) + birkhoffSum T (C.badStepObs t M) N x +
      ∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x) := by
  classical
  induction N using Nat.strong_induction_on generalizing x with
  | ind N ih =>
    have hrate_nn : 0 ≤ C.rate x + t := add_nonneg (C.rate_nonneg x) ht
    have hbirk_nn : ∀ k y, 0 ≤ birkhoffSum T (C.badStepObs t M) k y :=
      fun _ y => Finset.sum_nonneg fun i _ => (C.badStepObs_bounds t M (T^[i] y)).1
    by_cases hNM : N ≤ M
    · rw [Nat.sub_eq_zero_of_le hNM]
      have hval_le : C.val N x ≤ ∑ j ∈ Finset.Ico 0 N, C.val 1 (T^[j] x) := by
        simpa only [birkhoffSum, Nat.Ico_zero_eq_range] using C.val_le_birkhoffSum N x
      linarith [mul_nonneg (Nat.cast_nonneg N) hrate_nn, hbirk_nn N x]
    · have hN1 : 1 ≤ N := by omega
      have h1_rate : C.rate (T x) = C.rate x := by simpa only [Function.iterate_one] using hinv 1
      have hinv_T : ∀ k : ℕ, C.rate (T^[k] (T x)) = C.rate (T x) := fun k => by
        rw [← Function.iterate_succ_apply T k x, hinv (k + 1), h1_rate]
      by_cases hx_bad : x ∈ C.badBlockSet t M
      · have hsub := C.subadd 1 (N - 1) x
        rw [show 1 + (N - 1) = N by omega, Function.iterate_one] at hsub
        have hih := ih (N - 1) (by omega) hinv_T
        rw [h1_rate, Nat.cast_sub hN1, Nat.cast_one, sub_mul, one_mul] at hih
        have hbirk_split : birkhoffSum T (C.badStepObs t M) N x =
            C.val 1 x + birkhoffSum T (C.badStepObs t M) (N - 1) (T x) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega]
          rw [birkhoffSum_succ_apply',
            show C.badStepObs t M x = C.val 1 x from Set.indicator_of_mem hx_bad _]
        have htail_eq : (∑ j ∈ Finset.Ico ((N - 1) - M) (N - 1), C.val 1 (T^[j] (T x))) =
            ∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x) := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
          · intro _ _ _ _ h; omega
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rw [← Function.iterate_succ_apply]
        rw [htail_eq] at hih; rw [hbirk_split]; linarith
      · obtain ⟨j, hj1⟩ := Set.mem_iUnion.mp (not_not.mp hx_bad)
        obtain ⟨hj_mem, hj_val⟩ := Set.mem_iUnion.mp hj1
        have hjN : j ≤ N := by have := hj_mem.2; omega
        have hej : j + (N - j) = N := Nat.add_sub_of_le hjN
        have hsub := C.subadd j (N - j) x; rw [hej] at hsub
        have hinv_Tj : ∀ k : ℕ, C.rate (T^[k] (T^[j] x)) = C.rate (T^[j] x) := fun k => by
          rw [← Function.iterate_add_apply, hinv (k + j), hinv j]
        have hih := ih (N - j) (by have := hj_mem.1; omega) hinv_Tj
        rw [hinv j, Nat.cast_sub hjN, sub_mul] at hih
        have hbirk_split : birkhoffSum T (C.badStepObs t M) N x =
            birkhoffSum T (C.badStepObs t M) j x +
              birkhoffSum T (C.badStepObs t M) (N - j) (T^[j] x) := by
          simpa only [hej] using birkhoffSum_add_right_apply T (C.badStepObs t M) j (N - j) x
        have htail_le : (∑ i ∈ Finset.Ico ((N - j) - M) (N - j), C.val 1 (T^[i] (T^[j] x))) ≤
            ∑ k ∈ Finset.Ico (N - M) N, C.val 1 (T^[k] x) := by
          have hshift_eq : (∑ i ∈ Finset.Ico ((N - j) - M) (N - j), C.val 1 (T^[i] (T^[j] x))) =
              ∑ k ∈ Finset.Ico (((N - j) - M) + j) N, C.val 1 (T^[k] x) := by
            refine Finset.sum_bij (fun i _ => i + j) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
            · intro _ _ _ _ h; omega
            · intro k hk; rw [Finset.mem_Ico] at hk
              exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro i _; rw [← Function.iterate_add_apply]
          rw [hshift_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by rw [Finset.mem_Ico] at hk ⊢; exact ⟨by omega, hk.2⟩)
            (fun _ _ _ => C.nonneg 1 _)
        rw [hbirk_split]; change C.val j x ≤ (j : ℝ) * (C.rate x + t) at hj_val
        linarith [hbirk_nn j x]

private lemma integrable_badStepObs (hInt1 : Integrable (C.val 1) μ) (t : ℝ) (M : ℕ) :
    Integrable (C.badStepObs t M) μ :=
  hInt1.mono' (C.measurable_badStepObs t M).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (C.badStepObs_bounds t M x).1]
      exact (C.badStepObs_bounds t M x).2)

private lemma tendsto_integral_badStepObs_zero (hT : MeasurePreserving T μ μ)
    (hInt1 : Integrable (C.val 1) μ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun M : ℕ => ∫ x, C.badStepObs t M x ∂μ) atTop (𝓝 0) := by
  have hae_zero : ∀ᵐ x ∂μ, Tendsto (fun M : ℕ => C.badStepObs t M x) atTop (𝓝 0) := by
    filter_upwards [C.ae_rateENN_lt_top hT hInt1] with x hx
    obtain ⟨j, hj_pos, hj_le⟩ := C.exists_good_block_of_lt_top hx ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with M hM
    symm; apply Set.indicator_of_notMem
    simp only [badBlockSet, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_not]
    exact ⟨j, ⟨hj_pos, hM⟩, hj_le⟩
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ := μ) (C.val 1)
    (fun M => (C.measurable_badStepObs t M).aestronglyMeasurable) hInt1
    (fun M => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (C.badStepObs_bounds t M x).1]
      exact (C.badStepObs_bounds t M x).2) hae_zero

variable [IsFiniteMeasure μ]

/-- **Pointwise `L¹` Kingman Subadditive Ergodic Theorem**: `C.val n x / n → C.rate x` a.e. -/
theorem ae_tendsto_average (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => C.val n x / (n : ℝ)) atTop (𝓝 (C.rate x)) := by
  have hae_inv := C.ae_rate_iterate hT hInt1
  have hae_upper : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂μ,
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (C.val n x / (n : ℝ))) atTop ≤
        ENNReal.ofReal (C.rate x + 2 * t) := by
    intro t ht
    let BadLim : Set X := { x | ENNReal.ofReal (C.rate x + 2 * t) <
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (C.val n x / (n : ℝ))) atTop }
    have hBad_le : ∀ M : ℕ, μ BadLim ≤ ENNReal.ofReal ((∫ x, C.badStepObs t M x ∂μ) / t) := by
      intro M
      have htail0 := ae_tendsto_tail_sum_div_zero hT (C.measurable 1) (C.nonneg 1) hInt1 M
      let GoodAE : Set X := { x | C.rateENN x < ⊤ ∧ (∀ k : ℕ, C.rate (T^[k] x) = C.rate x) ∧
        Tendsto (fun N : ℕ => (∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x)) / (N : ℝ))
          atTop (𝓝 0) }
      have hGood_compl : μ GoodAEᶜ = 0 := ae_iff.mp (by
        filter_upwards [C.ae_rateENN_lt_top hT hInt1, hae_inv, htail0] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩)
      have hsub : BadLim ∩ GoodAE ⊆
          { x | ∃ N : ℕ, (N : ℝ) * t < birkhoffSum T (C.badStepObs t M) N x } := by
        rintro x ⟨hbad, _, hinv_x, htail_x⟩; by_contra hno
        have hno' : ∀ N : ℕ, birkhoffSum T (C.badStepObs t M) N x ≤ (N : ℝ) * t :=
          fun N => le_of_not_gt fun h => hno ⟨N, h⟩
        have htail_enn : Tendsto (fun N : ℕ =>
            ENNReal.ofReal ((∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x)) / (N : ℝ)))
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp htail_x
        have hls_k : ∀ k : ℕ,
            Filter.limsup (fun N : ℕ => ENNReal.ofReal (C.val N x / (N : ℝ))) atTop ≤
              ENNReal.ofReal (C.rate x + 2 * t) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          intro k
          have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
            ENNReal.ofReal_pos.mpr (by positivity)
          refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
          filter_upwards [eventually_ge_atTop 1,
            htail_enn.eventually (gt_mem_nhds hε_pos)] with N _ htail_small
          have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
          have hdiv_le : C.val N x / (N : ℝ) ≤ (C.rate x + 2 * t) +
              (∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x)) / (N : ℝ) := by
            rw [div_le_iff₀ hN_pos]
            calc C.val N x ≤ (N : ℝ) * (C.rate x + t) + (N : ℝ) * t +
                  ∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x) := by
                  linarith [C.block_concat_bound ht.le M N hinv_x, hno' N]
              _ = ((C.rate x + 2 * t) +
                    (∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x)) / (N : ℝ)) * (N : ℝ) := by
                  field_simp [hN_pos.ne']; ring
          calc ENNReal.ofReal (C.val N x / (N : ℝ))
              ≤ ENNReal.ofReal ((C.rate x + 2 * t) +
                  (∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x)) / (N : ℝ)) :=
                ENNReal.ofReal_le_ofReal hdiv_le
            _ = ENNReal.ofReal (C.rate x + 2 * t) +
                  ENNReal.ofReal ((∑ j ∈ Finset.Ico (N - M) N, C.val 1 (T^[j] x)) / (N : ℝ)) :=
                ENNReal.ofReal_add (by linarith [C.rate_nonneg x])
                  (div_nonneg (Finset.sum_nonneg fun _ _ => C.nonneg 1 _) hN_pos.le)
            _ ≤ ENNReal.ofReal (C.rate x + 2 * t) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
                add_le_add le_rfl htail_small.le
        exact hbad.not_ge (ge_of_tendsto' (ennreal_tendsto_const_add_inv_succ _) hls_k)
      calc μ BadLim
          ≤ μ (BadLim ∩ GoodAE) + μ GoodAEᶜ :=
            (measure_mono fun x hx => by
              by_cases hxg : x ∈ GoodAE
              · exact Or.inl ⟨hx, hxg⟩
              · exact Or.inr hxg).trans (measure_union_le _ _)
        _ = μ (BadLim ∩ GoodAE) := by rw [hGood_compl, add_zero]
        _ ≤ ENNReal.ofReal ((∫ x, C.badStepObs t M x ∂μ) / t) :=
            (measure_mono hsub).trans (maximal_measure_bound hT (C.measurable_badStepObs t M)
              (C.integrable_badStepObs hInt1 t M) (fun x => (C.badStepObs_bounds t M x).1) ht)
    have hlim0 : Tendsto (fun M : ℕ => ENNReal.ofReal ((∫ x, C.badStepObs t M x ∂μ) / t))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((C.tendsto_integral_badStepObs_zero hT hInt1 ht).div_const t)
    have hae_not : ∀ᵐ x ∂μ, x ∉ BadLim := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using le_antisymm (ge_of_tendsto' hlim0 hBad_le) zero_le
    filter_upwards [hae_not] with x hx; exact not_lt.mp hx
  have hall_k : ∀ᵐ x ∂μ, ∀ k : ℕ,
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (C.val n x / (n : ℝ))) atTop ≤
        ENNReal.ofReal (C.rate x + 2 * (1 / ((k : ℝ) + 1))) :=
    ae_all_iff.mpr fun _ => hae_upper _ (by positivity)
  filter_upwards [C.ae_rateENN_lt_top hT hInt1, hall_k] with x hfin hxk
  have hls_le_rate : Filter.limsup (fun n : ℕ => ENNReal.ofReal (C.val n x / (n : ℝ))) atTop ≤
      C.rateENN x := by
    have hr : Tendsto (fun k : ℕ => C.rate x + 2 * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 (C.rate x)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    rw [Function.comp_def,
      show ENNReal.ofReal (C.rate x) = C.rateENN x from ENNReal.ofReal_toReal hfin.ne] at henn
    exact ge_of_tendsto' henn hxk
  have hli_eq : Filter.liminf (fun n : ℕ => ENNReal.ofReal (C.val n x / (n : ℝ))) atTop =
      C.rateENN x :=
    (Filter.liminf_nat_add (fun n : ℕ => ENNReal.ofReal (C.val n x / (n : ℝ))) 1).symm
  exact ((ENNReal.tendsto_toReal hfin.ne).comp
    (tendsto_of_le_liminf_of_limsup_le (le_of_eq hli_eq.symm) hls_le_rate)).congr'
    (Eventually.of_forall fun n => ENNReal.toReal_ofReal
      (div_nonneg (C.nonneg n x) (Nat.cast_nonneg n)))

/-- **Mean `L¹` Kingman Convergence**: `(∫ F_{n+1} dμ) / (n + 1) → ∫ rate dμ` and
`∫ |F_{n+1}(x) / (n + 1) - rate x| dμ → 0` (via integrated block bound + Scheffé's identity). -/
theorem tendsto_integral_average (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    Tendsto (fun n : ℕ => (∫ x, C.val (n + 1) x ∂μ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, C.rate x ∂μ)) ∧
    Tendsto (fun n : ℕ => ∫ x, |C.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - C.rate x| ∂μ)
      atTop (𝓝 0) := by
  have hae_inv := C.ae_rate_iterate hT hInt1
  have hae_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => C.val (n + 1) x / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (C.rate x)) :=
    (C.ae_tendsto_average hT hInt1).mono fun _ hx => hx.comp (tendsto_add_atTop_nat 1)
  let avg (n : ℕ) (x : X) : ℝ := C.val (n + 1) x / ((n + 1 : ℕ) : ℝ)
  have havg_nn : ∀ n x, 0 ≤ avg n x := fun _ _ => div_nonneg (C.nonneg _ _) (by positivity)
  have havg_int : ∀ n, Integrable (avg n) μ :=
    fun n => (C.integrable_val hT hInt1 (n + 1)).div_const _
  have hrate_int : Integrable C.rate μ := C.integrable_rate hT hInt1
  have hmin_int : ∀ n, Integrable (fun x => min (avg n x) (C.rate x)) μ :=
    fun n => (havg_int n).inf hrate_int
  have hmin_lim : Tendsto (fun n : ℕ => ∫ x, min (avg n x) (C.rate x) ∂μ)
      atTop (𝓝 (∫ x, C.rate x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence C.rate
      (fun n => (hmin_int n).aestronglyMeasurable) hrate_int
      (fun n => Eventually.of_forall fun x => ?_) (hae_lim.mono fun x hx => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (havg_nn n x) (C.rate_nonneg x))]
      exact min_le_right _ _
    · simpa only [min_self] using hx.min (tendsto_const_nhds (x := C.rate x))
  have hupper_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (∫ x, avg n x ∂μ) ≤ (∫ x, C.rate x ∂μ) + ε := by
    intro ε hε
    let V_tot : ℝ := max 1 (μ Set.univ).toReal
    have hV_pos : 0 < V_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t : ℝ := (ε / 4) / V_tot
    have ht : 0 < t := div_pos (by positivity) hV_pos
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((C.tendsto_integral_badStepObs_zero hT hInt1 ht).eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
    have hM_lt : ∫ x, C.badStepObs t M x ∂μ < ε / 4 := hM M le_rfl
    have htail_lim : Tendsto
        (fun n : ℕ => ((M : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∫ x, C.val 1 x ∂μ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        ((tendsto_const_nhds (x := (M : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const _
    filter_upwards [eventually_ge_atTop M,
      htail_lim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with n hnM hntail
    have hbad_int := C.integrable_badStepObs hInt1 t M
    let f1 : X → ℝ := fun x => C.rate x + t
    let f2 : X → ℝ := fun x => birkhoffSum T (C.badStepObs t M) (n + 1) x / ((n + 1 : ℕ) : ℝ)
    let f3 : X → ℝ :=
      fun x => (∑ j ∈ Finset.Ico ((n + 1) - M) (n + 1), C.val 1 (T^[j] x)) / ((n + 1 : ℕ) : ℝ)
    have hf1_int : Integrable f1 μ := hrate_int.add (integrable_const t)
    have hf2_int : Integrable f2 μ :=
      (integrable_finsetSum (Finset.range (n + 1)) (f := fun k x => C.badStepObs t M (T^[k] x))
        fun k _ => (hT.iterate k).integrable_comp_of_integrable hbad_int).div_const _
    have hf3_int : Integrable f3 μ :=
      (integrable_finsetSum (Finset.Ico ((n + 1) - M) (n + 1)) (f := fun j x => C.val 1 (T^[j] x))
        fun j _ => (hT.iterate j).integrable_comp_of_integrable hInt1).div_const _
    have hae_le : avg n ≤ᵐ[μ] fun x => (f1 x + f2 x) + f3 x := by
      filter_upwards [hae_inv] with x hinv_x
      have hc := C.block_concat_bound ht.le M (n + 1) hinv_x
      dsimp only [avg, f1, f2, f3]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      calc C.val (n + 1) x
          ≤ ((n + 1 : ℕ) : ℝ) * (C.rate x + t) + birkhoffSum T (C.badStepObs t M) (n + 1) x +
              ∑ j ∈ Finset.Ico ((n + 1) - M) (n + 1), C.val 1 (T^[j] x) := hc
        _ = ((C.rate x + t +
              birkhoffSum T (C.badStepObs t M) (n + 1) x / ((n + 1 : ℕ) : ℝ)) +
              (∑ j ∈ Finset.Ico ((n + 1) - M) (n + 1), C.val 1 (T^[j] x)) /
                ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
            have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    have hint_le : ∫ x, avg n x ∂μ ≤ ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ + ∫ x, f3 x ∂μ := by
      have h0 := integral_mono_ae (havg_int n) ((hf1_int.add hf2_int).add hf3_int) hae_le
      have hsum1 := integral_add (hf1_int.add hf2_int) hf3_int
      have hsum2 := integral_add hf1_int hf2_int
      dsimp only [Pi.add_apply] at h0 hsum1 hsum2; linarith
    have hbirk_eq : ∫ x, f2 x ∂μ = ∫ x, C.badStepObs t M x ∂μ := by
      dsimp only [f2]; rw [integral_div]; unfold birkhoffSum
      rw [integral_finsetSum (Finset.range (n + 1)) (f := fun k x => C.badStepObs t M (T^[k] x))
        (fun k _ => (hT.iterate k).integrable_comp_of_integrable hbad_int)]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (∫ x, C.badStepObs t M (T^[k] x) ∂μ) = ∫ x, C.badStepObs t M x ∂μ :=
        fun k _ => integral_comp_measurePreserving (hT.iterate k) hbad_int.aestronglyMeasurable
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity)]
    have htail_eq : ∫ x, f3 x ∂μ = ((M : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∫ x, C.val 1 x ∂μ := by
      dsimp only [f3]; rw [integral_div, integral_finsetSum (Finset.Ico ((n + 1) - M) (n + 1))
        (f := fun j x => C.val 1 (T^[j] x))
        (fun j _ => (hT.iterate j).integrable_comp_of_integrable hInt1)]
      have hterm : ∀ j ∈ Finset.Ico ((n + 1) - M) (n + 1),
          (∫ x, C.val 1 (T^[j] x) ∂μ) = ∫ x, C.val 1 x ∂μ :=
        fun j _ => integral_comp_measurePreserving (hT.iterate j) hInt1.aestronglyMeasurable
      have hcard : (Finset.Ico ((n + 1) - M) (n + 1)).card = M := by rw [Nat.card_Ico]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul, mul_div_right_comm]
    have hrate_t_le : ∫ x, f1 x ∂μ ≤ (∫ x, C.rate x ∂μ) + ε / 4 := by
      dsimp only [f1]
      rw [integral_add hrate_int (integrable_const t), integral_const, Measure.real, smul_eq_mul]
      have htV : (μ Set.univ).toReal * t ≤ V_tot * t :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) ht.le
      linarith [mul_div_cancel₀ (ε / 4) hV_pos.ne']
    linarith
  have hmean_lim : Tendsto (fun n : ℕ => ∫ x, avg n x ∂μ) atTop (𝓝 (∫ x, C.rate x ∂μ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hmin_lim.eventually (Metric.ball_mem_nhds _ hε)).and (hupper_eps (ε / 2) (half_pos hε)))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ n hn
    rw [Real.dist_eq] at h1
    have hmono := integral_mono (hmin_int n) (havg_int n) (fun _ => min_le_left _ _)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(abs_lt.mp h1).1], by linarith⟩
  refine ⟨by simpa only [avg, integral_div] using hmean_lim, ?_⟩
  have hscheffe : ∀ n : ℕ, (∫ x, |avg n x - C.rate x| ∂μ) =
      ((∫ x, avg n x ∂μ) + (∫ x, C.rate x ∂μ)) - 2 * (∫ x, min (avg n x) (C.rate x) ∂μ) := by
    intro n
    have hpt : (fun x => |avg n x - C.rate x|) =
        fun x => (avg n x + C.rate x) - 2 * min (avg n x) (C.rate x) := by
      funext x; rcases le_total (avg n x) (C.rate x) with hle | hge
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
    have hsub_i := integral_sub ((havg_int n).add hrate_int) ((hmin_int n).const_mul 2)
    have hadd_i := integral_add (havg_int n) hrate_int
    have hmul_i := integral_const_mul (μ := μ) (2 : ℝ) (fun x => min (avg n x) (C.rate x))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_i hadd_i
    rw [hpt, hsub_i, hadd_i, hmul_i]
  simp_rw [show ∀ n, (fun x => |C.val (n + 1) x / ((n + 1 : ℕ) : ℝ) - C.rate x|) =
    (fun x => |avg n x - C.rate x|) from fun _ => rfl, hscheffe]
  rw [show (0 : ℝ) = ((∫ x, C.rate x ∂μ) + (∫ x, C.rate x ∂μ)) - 2 * (∫ x, C.rate x ∂μ) by ring]
  exact (hmean_lim.add tendsto_const_nhds).sub (hmin_lim.const_mul 2)

/-- **Fekete Subadditive Infimum Identity**: for every `m : ℕ`,
`∫ rate dμ ≤ (∫ F_{m+1} dμ) / (m + 1)`, and the infimum equals `ENNReal.ofReal (∫ rate dμ)`. -/
theorem inf_average_eq_integral (hT : MeasurePreserving T μ μ) (hInt1 : Integrable (C.val 1) μ) :
    (∀ m : ℕ, ∫ x, C.rate x ∂μ ≤ (∫ x, C.val (m + 1) x ∂μ) / ((m + 1 : ℕ) : ℝ)) ∧
    (⨅ n : ℕ, ENNReal.ofReal ((∫ x, C.val (n + 1) x ∂μ) / ((n + 1 : ℕ) : ℝ))) =
      ENNReal.ofReal (∫ x, C.rate x ∂μ) := by
  have hmean := (C.tendsto_integral_average hT hInt1).1
  have hle_each : ∀ m : ℕ,
      ∫ x, C.rate x ∂μ ≤ (∫ x, C.val (m + 1) x ∂μ) / ((m + 1 : ℕ) : ℝ) := by
    intro m
    have hmult : ∀ k : ℕ,
        (∫ x, C.val ((k + 1) * (m + 1)) x ∂μ) / (((k + 1) * (m + 1) : ℕ) : ℝ) ≤
          (∫ x, C.val (m + 1) x ∂μ) / ((m + 1 : ℕ) : ℝ) := by
      intro k
      have hpt : ∀ r : ℕ, ∀ x : X, C.val ((r + 1) * (m + 1)) x ≤
          ∑ i ∈ Finset.range (r + 1), C.val (m + 1) (T^[i * (m + 1)] x) := by
        intro r; induction r with
        | zero => intro x; simp
        | succ r ih =>
          intro x
          rw [show (r + 1 + 1) * (m + 1) = (r + 1) * (m + 1) + (m + 1) by ring,
            Finset.sum_range_succ]
          exact (C.subadd _ _ x).trans (add_le_add (ih x) le_rfl)
      have hint_lhs := C.integrable_val hT hInt1 ((k + 1) * (m + 1))
      have hint_m := C.integrable_val hT hInt1 (m + 1)
      have hint_rhs : Integrable
          (fun x => ∑ i ∈ Finset.range (k + 1), C.val (m + 1) (T^[i * (m + 1)] x)) μ :=
        integrable_finsetSum (Finset.range (k + 1))
          (f := fun i x => C.val (m + 1) (T^[i * (m + 1)] x))
          fun i _ => (hT.iterate (i * (m + 1))).integrable_comp_of_integrable hint_m
      have hle_int := integral_mono hint_lhs hint_rhs (hpt k)
      rw [integral_finsetSum (Finset.range (k + 1))
        (f := fun i x => C.val (m + 1) (T^[i * (m + 1)] x))
        (fun i _ => (hT.iterate (i * (m + 1))).integrable_comp_of_integrable hint_m)] at hle_int
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (∫ x, C.val (m + 1) (T^[i * (m + 1)] x) ∂μ) = ∫ x, C.val (m + 1) x ∂μ :=
        fun i _ => integral_comp_measurePreserving (hT.iterate (i * (m + 1)))
          hint_m.aestronglyMeasurable
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_int
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Nat.cast_mul, div_le_iff₀ (mul_pos hk_pos hm_pos)]
      calc ∫ x, C.val ((k + 1) * (m + 1)) x ∂μ
          ≤ ((k + 1 : ℕ) : ℝ) * ∫ x, C.val (m + 1) x ∂μ := hle_int
        _ = ((∫ x, C.val (m + 1) x ∂μ) / ((m + 1 : ℕ) : ℝ)) *
              (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by field_simp [hm_pos.ne']
    let idx (k : ℕ) : ℕ := (k + 1) * (m + 1) - 1
    have hidx_succ : ∀ k : ℕ, idx k + 1 = (k + 1) * (m + 1) := fun k => by
      dsimp only [idx]
      have : 1 ≤ (k + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hidx_top : Tendsto idx atTop atTop :=
      tendsto_atTop_atTop_of_monotone
        (fun _ _ _ => Nat.sub_le_sub_right (Nat.mul_le_mul_right (m + 1) (by omega)) 1)
        (fun b => ⟨b, by
          dsimp only [idx]
          have : b + 1 ≤ (b + 1) * (m + 1) := Nat.le_mul_of_pos_right (b + 1) (by omega)
          omega⟩)
    exact le_of_tendsto' (by simpa only [Function.comp_def, hidx_succ] using hmean.comp hidx_top)
      hmult
  refine ⟨hle_each, le_antisymm ?_ (le_iInf fun n => ENNReal.ofReal_le_ofReal (hle_each n))⟩
  exact ge_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmean)
    fun n => iInf_le _ n

end Measure
end SubadditiveCocycle
end SmallParameterStandardMap.TwoPeak.R18
