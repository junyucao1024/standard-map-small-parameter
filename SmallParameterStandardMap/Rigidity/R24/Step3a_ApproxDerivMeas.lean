module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Track 5 (`R24`/`R09`, Stage 3a): Dyadic Lower-Median Measurability & Calculus for Approximate Derivatives

Provides a reusable toolkit shared by `R24/Step3b` and `R09/Step4a`:
1. `HasRelLenLimAt g L x`: convergence of `g` to `L` in relative Lebesgue length on `[x - r, x + r]`
   as `r → 0⁺`, with dyadic scale equivalence (`hasRelLenLimAt_iff_dyadic`) and uniqueness.
2. `dyadicLowerMed` & `approxLimitCand`: Borel-measurable candidate limit extraction via dyadic
   lower medians on `[x - 2⁻ʲ, x + 2⁻ʲ]`, proving `approxLimitCand_eq_of_hasRelLenLimAt`.
3. `approxDerivCand`, `measurable_approxDerivCand`, `measurableSet_exists_hasApproxDerivAt`,
   and `measurableSet_hasApproxLinearExpAt` (Borel measurability of approximate differentiability
   and approximate first-order expandability for any jointly measurable family `F : α → ℝ → ℝ`).
4. Elementary calculus rules for `HasApproxDerivAt` (`unique`, `of_hasDerivAt`, `add`, `sub`,
   `mul_smooth_left`, `comp_scale`, `comp_shift`).
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap

/-! ### 1. Relative-length convergence and dyadic scale equivalence -/

/-- Convergence of `g : ℝ → ℝ` to `L` in relative Lebesgue length on `[x - r, x + r]` as `r → 0⁺`. -/
def HasRelLenLimAt (g : ℝ → ℝ) (L x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L| }).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0)

lemma hasApproxContAt_iff_hasRelLenLimAt (f : ℝ → ℝ) (x : ℝ) :
    HasApproxContAt f x ↔ HasRelLenLimAt f (f x) x := Iff.rfl

lemma hasApproxDerivAt_iff_hasRelLenLimAt (f : ℝ → ℝ) (d x : ℝ) :
    HasApproxDerivAt f d x ↔ HasRelLenLimAt (fun t => (f t - f x) / (t - x)) d x := by
  have hvol : ∀ (ε r : ℝ),
      volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d * (t - x)| } =
      volume { t ∈ Icc (x - r) (x + r) | ε < |(f t - f x) / (t - x) - d| } := fun ε r => by
    have hdiff : ∀ t : ℝ, t ≠ x →
        (ε * |t - x| < |f t - f x - d * (t - x)| ↔ ε < |(f t - f x) / (t - x) - d|) := fun t htx => by
      have hne : t - x ≠ 0 := sub_ne_zero.mpr htx
      have hpos : 0 < |t - x| := abs_pos.mpr hne
      have heq : |(f t - f x) / (t - x) - d| = |f t - f x - d * (t - x)| / |t - x| := by
        rw [← abs_div]; congr 1; field_simp [hne]
      rw [heq, lt_div_iff₀ hpos]
    have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ x :=
      ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
    refine measure_congr ?_
    filter_upwards [hne_ae] with t ht
    change (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |f s - f x - d * (s - x)| }) ↔
      (t ∈ { s ∈ Icc (x - r) (x + r) | ε < |(f s - f x) / (s - x) - d| })
    exact ⟨fun ⟨hm, h1⟩ => ⟨hm, (hdiff t ht).mp h1⟩, fun ⟨hm, h1⟩ => ⟨hm, (hdiff t ht).mpr h1⟩⟩
  unfold HasApproxDerivAt HasRelLenLimAt
  simp_rw [hvol]

private lemma volume_Icc_symm (x r : ℝ) :
    volume (Icc (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
  rw [Real.volume_Icc]; congr 1; ring

private lemma volume_subset_Icc_ne_top (x : ℝ) {r : ℝ} (P : ℝ → Prop) :
    volume { t ∈ Icc (x - r) (x + r) | P t } ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono fun _ h => h.1)

lemma hasRelLenLimAt_iff_dyadic (g : ℝ → ℝ) (L x : ℝ) :
    HasRelLenLimAt g L x ↔
      ∀ k : ℕ, Tendsto (fun j : ℕ =>
        (volume { t ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) |
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| }).toReal / (2 * (2 : ℝ)⁻¹ ^ j)) atTop (𝓝 0) := by
  constructor
  · intro h k
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have hten : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) ?_
      exact Eventually.of_forall fun j => pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) j
    exact (h _ hε).comp hten
  · intro hdyad ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    have hk_le : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ε := by
      have hk1 : ε⁻¹ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      have := (inv_lt_iff_one_lt_mul₀ hε).mp hk1
      linarith
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hlim := Metric.tendsto_atTop.mp (hdyad k) (δ / 2) (half_pos hδ)
    obtain ⟨J, hJ⟩ := hlim
    refine ⟨(2 : ℝ)⁻¹ ^ J, pow_pos (by norm_num) J, fun r hr_pos hr_lt => ?_⟩
    rw [mem_Ioi] at hr_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))]
    -- Find `j ≥ J` with `(2⁻¹)^(j+1) < r ≤ (2⁻¹)^j`
    have hex_j : ∃ j : ℕ, J ≤ j ∧ (2 : ℝ)⁻¹ ^ (j + 1) < r ∧ r ≤ (2 : ℝ)⁻¹ ^ j := by
      have hne : (Set.Ici J ∩ { m : ℕ | (2 : ℝ)⁻¹ ^ (m + 1) < r }).Nonempty := by
        obtain ⟨m, hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).eventually
          (gt_mem_nhds hr_pos) |>.exists_forall_of_atTop
        exact ⟨max J m, Set.mem_Ici.mpr (le_max_left J m), hm (max J m + 1) (by omega)⟩
      let j := Nat.find hne
      have hj_spec := Nat.find_spec hne
      have hjJ : J ≤ j := hj_spec.1
      refine ⟨j, hjJ, hj_spec.2, ?_⟩
      by_cases hJeq : j = J
      · rw [hJeq]; exact hr_lt.le
      · have hprev : J ≤ j - 1 := by omega
        have hnot : ¬ (j - 1 ∈ Set.Ici J ∩ { m : ℕ | (2 : ℝ)⁻¹ ^ (m + 1) < r }) :=
          Nat.find_min hne (by omega)
        have hge : r ≤ (2 : ℝ)⁻¹ ^ ((j - 1) + 1) := not_lt.mp fun hlt => hnot ⟨hprev, hlt⟩
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hge
    obtain ⟨j, hjJ, hj_lo, hj_hi⟩ := hex_j
    have hsub : { t ∈ Icc (x - r) (x + r) | ε < |g t - L| } ⊆
        { t ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| } :=
      fun t ⟨⟨ht1, ht2⟩, hgt⟩ => ⟨⟨by linarith, by linarith⟩, lt_of_le_of_lt hk_le hgt⟩
    have hvol_le : (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L| }).toReal ≤
        (volume { t ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| }).toReal :=
      ENNReal.toReal_mono (volume_subset_Icc_ne_top x _) (measure_mono hsub)
    have hden_ge : (2 : ℝ)⁻¹ ^ j < 2 * r := by
      have : (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ j / 2 := by rw [pow_succ]; ring
      linarith
    have hj_bd := hJ j hjJ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))] at hj_bd
    calc (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L| }).toReal / (2 * r)
        ≤ (volume { t ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| }).toReal /
            ((2 : ℝ)⁻¹ ^ j) := by
          exact div_le_div₀ ENNReal.toReal_nonneg hvol_le (pow_pos (by norm_num) j) hden_ge.le
      _ = 2 * ((volume { t ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) |
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| }).toReal / (2 * (2 : ℝ)⁻¹ ^ j)) := by ring
      _ < 2 * (δ / 2) := mul_lt_mul_of_pos_left hj_bd two_pos
      _ = δ := by ring

lemma hasRelLenLimAt_unique {g : ℝ → ℝ} {L₁ L₂ x : ℝ}
    (h1 : HasRelLenLimAt g L₁ x) (h2 : HasRelLenLimAt g L₂ x) : L₁ = L₂ := by
  by_contra hne
  set ε := |L₁ - L₂| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have ht := (h1 ε hε).add (h2 ε hε)
  rw [add_zero] at ht
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₁| }).toReal / (2 * r) +
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₂| }).toReal / (2 * r) < 1 :=
    ht.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨r, hr_lt, hr_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hcov : Icc (x - r) (x + r) ⊆
      { t ∈ Icc (x - r) (x + r) | ε < |g t - L₁| } ∪ { t ∈ Icc (x - r) (x + r) | ε < |g t - L₂| } := by
    intro t ht
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at hnot
    have htri : |L₁ - L₂| ≤ |g t - L₁| + |g t - L₂| := by
      have : L₁ - L₂ = -(g t - L₁) + (g t - L₂) := by ring
      rw [this]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith [hnot.1 ht, hnot.2 ht, show |L₁ - L₂| = 3 * ε by dsimp only [ε]; ring]
  have hvol_le : volume (Icc (x - r) (x + r)) ≤
      volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₁| } +
      volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₂| } :=
    (measure_mono hcov).trans (measure_union_le _ _)
  have htr : 2 * r ≤
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₁| }).toReal +
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₂| }).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨volume_subset_Icc_ne_top x _, volume_subset_Icc_ne_top x _⟩) hvol_le
    rw [volume_Icc_symm x r, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (volume_subset_Icc_ne_top x _) (volume_subset_Icc_ne_top x _)] at h1
    exact h1
  have hdiv : 1 ≤
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₁| }).toReal / (2 * r) +
      (volume { t ∈ Icc (x - r) (x + r) | ε < |g t - L₂| }).toReal / (2 * r) := by
    rw [← add_div, one_le_div (by positivity : (0 : ℝ) < 2 * r)]; exact htr
  linarith

/-! ### 2. Dyadic lower medians and Borel-measurable candidate limit extraction -/

/-- Lower median of `g : ℝ → ℝ` on `[x - 2⁻ʲ, x + 2⁻ʲ]`. -/
def dyadicLowerMed (g : ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  let r : ℝ := (2 : ℝ)⁻¹ ^ j
  sInf { c : ℝ | ENNReal.ofReal r ≤ volume { t ∈ Icc (x - r) (x + r) | g t ≤ c } }

private lemma dyadicLowerMed_set_nonempty_bddBelow {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) (j : ℕ) :
    let r : ℝ := (2 : ℝ)⁻¹ ^ j
    ({ c : ℝ | ENNReal.ofReal r ≤ volume { t ∈ Icc (x - r) (x + r) | g t ≤ c } }).Nonempty ∧
    BddBelow { c : ℝ | ENNReal.ofReal r ≤ volume { t ∈ Icc (x - r) (x + r) | g t ≤ c } } := by
  set r : ℝ := (2 : ℝ)⁻¹ ^ j
  have hr : 0 < r := pow_pos (by norm_num) j
  constructor
  · have hmono : Monotone (fun n : ℕ => { t ∈ Icc (x - r) (x + r) | g t ≤ (n : ℝ) }) :=
      fun _ _ h _ ⟨hm, hle⟩ => ⟨hm, hle.trans (Nat.cast_le.mpr h)⟩
    have hunion : ⋃ n : ℕ, { t ∈ Icc (x - r) (x + r) | g t ≤ (n : ℝ) } = Icc (x - r) (x + r) := by
      ext t; simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _⟩ => h, fun hm => let ⟨n, hn⟩ := exists_nat_ge (g t); ⟨n, hm, hn⟩⟩
    have hlim : Tendsto (fun n : ℕ => volume { t ∈ Icc (x - r) (x + r) | g t ≤ (n : ℝ) })
        atTop (𝓝 (volume (Icc (x - r) (x + r)))) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hmono
      rwa [hunion] at h1
    rw [volume_Icc_symm x r] at hlim
    have hlt : ENNReal.ofReal r < ENNReal.ofReal (2 * r) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
    exact ⟨(n : ℝ), hn.le⟩
  · have hanti : Antitone (fun n : ℕ => { t ∈ Icc (x - r) (x + r) | g t ≤ -(n : ℝ) }) :=
      fun _ _ h _ ⟨hm, hle⟩ => ⟨hm, hle.trans (neg_le_neg (Nat.cast_le.mpr h))⟩
    have hinter : ⋂ n : ℕ, { t ∈ Icc (x - r) (x + r) | g t ≤ -(n : ℝ) } = ∅ := by
      ext t; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt (-g t)
      exact ⟨n, fun ⟨_, hle⟩ => by linarith⟩
    have hlim : Tendsto (fun n : ℕ => volume { t ∈ Icc (x - r) (x + r) | g t ≤ -(n : ℝ) })
        atTop (𝓝 0) := by
      rw [← measure_empty (μ := (volume : Measure ℝ)), ← hinter]
      exact tendsto_measure_iInter_atTop
        (fun n => (measurableSet_Icc.inter (measurableSet_le hg measurable_const)).nullMeasurableSet)
        hanti ⟨0, volume_subset_Icc_ne_top x _⟩
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    refine ⟨-(n : ℝ), fun c hc => ?_⟩
    by_contra hlt; push Not at hlt
    have hle : volume { t ∈ Icc (x - r) (x + r) | g t ≤ c } ≤
        volume { t ∈ Icc (x - r) (x + r) | g t ≤ -(n : ℝ) } :=
      measure_mono fun t ⟨hm, h⟩ => ⟨hm, h.trans hlt.le⟩
    exact not_lt.mpr (hc.trans hle) hn

lemma dyadicLowerMed_le_iff {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) (j : ℕ) (c₀ : ℝ) :
    dyadicLowerMed g x j ≤ c₀ ↔
      ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) ≤
        volume { t ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) | g t ≤ c₀ + 1 / ((m + 1 : ℕ) : ℝ) } := by
  set r : ℝ := (2 : ℝ)⁻¹ ^ j
  obtain ⟨hne, hbdd⟩ := dyadicLowerMed_set_nonempty_bddBelow hg x j
  constructor
  · intro hle m
    have hlt : dyadicLowerMed g x j < c₀ + 1 / ((m + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨c, hc_mem, hc_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
    have hsub : { t ∈ Icc (x - r) (x + r) | g t ≤ c } ⊆
        { t ∈ Icc (x - r) (x + r) | g t ≤ c₀ + 1 / ((m + 1 : ℕ) : ℝ) } :=
      fun _ ⟨hm, h⟩ => ⟨hm, h.trans hc_lt.le⟩
    exact hc_mem.trans (measure_mono hsub)
  · intro hall
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (dyadicLowerMed g x j - c₀)⁻¹
    have hstep : c₀ + 1 / ((m + 1 : ℕ) : ℝ) < dyadicLowerMed g x j := by
      have hpos : 0 < dyadicLowerMed g x j - c₀ := sub_pos.mpr hgt
      have h1 : (dyadicLowerMed g x j - c₀)⁻¹ < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 := (inv_lt_iff_one_lt_mul₀ hpos).mp h1
      have h3 : 1 / ((m + 1 : ℕ) : ℝ) < dyadicLowerMed g x j - c₀ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]; linarith
      linarith
    exact not_lt.mpr (csInf_le hbdd (hall m)) hstep

lemma tendsto_dyadicLowerMed_of_hasRelLenLimAt {g : ℝ → ℝ} (hg : Measurable g) {L x : ℝ}
    (hlim : HasRelLenLimAt g L x) :
    Tendsto (fun j : ℕ => dyadicLowerMed g x j) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdy := (hasRelLenLimAt_iff_dyadic g L x).mp hlim
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk_lt : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε / 2 := by
    have hk1 : 2 / ε < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hε] at hk1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    linarith
  have hten := Metric.tendsto_atTop.mp (hdy k) (1 / 2) (by norm_num)
  obtain ⟨J, hJ⟩ := hten
  refine ⟨J, fun j hj => ?_⟩
  set r : ℝ := (2 : ℝ)⁻¹ ^ j
  have hr : 0 < r := pow_pos (by norm_num) j
  have hbad_lt : (volume { t ∈ Icc (x - r) (x + r) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| }).toReal < r := by
    have hj_bd := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))] at hj_bd
    change (volume { t ∈ Icc (x - r) (x + r) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| }).toReal / (2 * r) < 1 / 2 at hj_bd
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)] at hj_bd
    linarith
  have hbad_enn : volume { t ∈ Icc (x - r) (x + r) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| } < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (volume_subset_Icc_ne_top x _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hbad_lt
  obtain ⟨hne, hbdd⟩ := dyadicLowerMed_set_nonempty_bddBelow hg x j
  have hupper : dyadicLowerMed g x j ≤ L + ε / 2 := by
    refine csInf_le hbdd ?_
    have hcov : Icc (x - r) (x + r) ⊆
        { t ∈ Icc (x - r) (x + r) | g t ≤ L + ε / 2 } ∪
        { t ∈ Icc (x - r) (x + r) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| } := fun t ht => by
      by_cases hgt : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L|
      · exact Or.inr ⟨ht, hgt⟩
      · left; refine ⟨ht, ?_⟩
        have hab := (abs_le.mp (not_lt.mp hgt)).2; linarith
    have hvol : volume (Icc (x - r) (x + r)) ≤
        volume { t ∈ Icc (x - r) (x + r) | g t ≤ L + ε / 2 } +
        volume { t ∈ Icc (x - r) (x + r) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| } :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [volume_Icc_symm x r] at hvol
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨volume_subset_Icc_ne_top x _, volume_subset_Icc_ne_top x _⟩) hvol
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (volume_subset_Icc_ne_top x _) (volume_subset_Icc_ne_top x _)] at hto
    change ENNReal.ofReal r ≤ volume { t ∈ Icc (x - r) (x + r) | g t ≤ L + ε / 2 }
    rw [← ENNReal.ofReal_toReal (volume_subset_Icc_ne_top x _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlower : L - ε / 2 ≤ dyadicLowerMed g x j := by
    refine le_csInf hne fun c hc => ?_
    by_contra hlt; push Not at hlt
    have hsub : { t ∈ Icc (x - r) (x + r) | g t ≤ c } ⊆
        { t ∈ Icc (x - r) (x + r) | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |g t - L| } := fun t ⟨hm, hle⟩ => by
      refine ⟨hm, ?_⟩
      have : -(g t - L) ≤ |g t - L| := neg_le_abs _
      linarith
    exact not_lt.mpr (hc.trans (measure_mono hsub)) hbad_enn
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma measurable_volume_slice {α : Type*} [MeasurableSpace α]
    {S : Set (α × ℝ)} (hS : MeasurableSet S) :
    Measurable (fun a : α => volume { t : ℝ | (a, t) ∈ S }) := by
  have heq : (fun a : α => volume { t : ℝ | (a, t) ∈ S }) =
      fun a : α => ∫⁻ t : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (a, t) ∂volume := funext fun a => by
    have hslice : (fun t : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (a, t)) =
        ({ t : ℝ | (a, t) ∈ S }).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext t; by_cases h : (a, t) ∈ S <;> simp [h]
    have hmeas_slice : MeasurableSet { t : ℝ | (a, t) ∈ S } :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [hslice, lintegral_indicator hmeas_slice, setLIntegral_one]
  rw [heq]
  exact (measurable_const.indicator hS).lintegral_prod_right'

lemma measurable_dyadicLowerMed {α : Type*} [MeasurableSpace α]
    {G : α → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) (x : ℝ) (j : ℕ) :
    Measurable (fun a : α => dyadicLowerMed (G a) x j) := by
  refine measurable_of_Iic fun c₀ => ?_
  have hGa : ∀ a : α, Measurable (G a) := fun a => hG.comp (measurable_const.prodMk measurable_id)
  have heq : (fun a : α => dyadicLowerMed (G a) x j) ⁻¹' Iic c₀ =
      ⋂ m : ℕ, { a : α | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) ≤
        volume { t : ℝ | (a, t) ∈ { p : α × ℝ | p.2 ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) ∧
          G p.1 p.2 ≤ c₀ + 1 / ((m + 1 : ℕ) : ℝ) } } } := by
    ext a; simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    exact dyadicLowerMed_le_iff (hGa a) x j c₀
  rw [heq]
  refine MeasurableSet.iInter fun m => ?_
  have hS : MeasurableSet { p : α × ℝ | p.2 ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) ∧
      G p.1 p.2 ≤ c₀ + 1 / ((m + 1 : ℕ) : ℝ) } :=
    (measurable_snd measurableSet_Icc).inter (measurableSet_le hG measurable_const)
  exact measurableSet_le measurable_const (measurable_volume_slice hS)

/-- Borel-measurable candidate limit extracted from dyadic lower medians. -/
def approxLimitCand (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Filter.liminf (fun j : ℕ => (dyadicLowerMed g x j : EReal)) atTop).toReal

lemma measurable_approxLimitCand {α : Type*} [MeasurableSpace α]
    {G : α → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) (x : ℝ) :
    Measurable (fun a : α => approxLimitCand (G a) x) := by
  unfold approxLimitCand
  have hE : Measurable (fun a : α => Filter.liminf (fun j : ℕ => (dyadicLowerMed (G a) x j : EReal)) atTop) :=
    Measurable.liminf fun j => measurable_coe_real_ereal.comp (measurable_dyadicLowerMed hG x j)
  exact measurable_ereal_toReal.comp hE

lemma approxLimitCand_eq_of_hasRelLenLimAt {g : ℝ → ℝ} (hg : Measurable g) {L x : ℝ}
    (hlim : HasRelLenLimAt g L x) :
    approxLimitCand g x = L := by
  unfold approxLimitCand
  have ht : Tendsto (fun j : ℕ => (dyadicLowerMed g x j : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp (tendsto_dyadicLowerMed_of_hasRelLenLimAt hg hlim)
  rw [ht.liminf_eq, EReal.toReal_coe]

/-! ### 3. Measurability of `HasRelLenLimAt`, `HasApproxDerivAt`, and `HasApproxLinearExpAt` -/

lemma measurableSet_hasRelLenLimAt {α : Type*} [MeasurableSpace α]
    {G : α → ℝ → ℝ} (hG : Measurable (Function.uncurry G))
    {L : α → ℝ} (hL : Measurable L) (x : ℝ) :
    MeasurableSet { a : α | HasRelLenLimAt (G a) (L a) x } := by
  have heq : { a : α | HasRelLenLimAt (G a) (L a) x } =
      ⋂ k : ℕ, ⋂ m : ℕ, ⋃ J : ℕ, ⋂ j : ℕ, ⋂ (_ : J ≤ j),
        { a : α | (volume { t : ℝ | (a, t) ∈
            { p : α × ℝ | p.2 ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) ∧
              (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |G p.1 p.2 - L p.1| } }).toReal /
            (2 * (2 : ℝ)⁻¹ ^ j) ≤ 1 / ((m + 1 : ℕ) : ℝ) } := by
    ext a
    simp only [mem_ofPred_eq, hasRelLenLimAt_iff_dyadic, mem_iInter, mem_iUnion]
    constructor
    · intro h k m
      have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (h k) _ hpos)
      refine ⟨J, fun j hj => ?_⟩
      have h1 := hJ j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))] at h1
      exact h1.le
    · intro h k
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
      have hm_lt : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < ε := by
        have h1 : ε⁻¹ < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
        have := (inv_lt_iff_one_lt_mul₀ hε).mp h1; linarith
      obtain ⟨J, hJ⟩ := h k m
      refine ⟨J, fun j hj => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))]
      exact lt_of_le_of_lt (hJ j hj) hm_lt
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun J => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  have hS : MeasurableSet { p : α × ℝ | p.2 ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) ∧
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |G p.1 p.2 - L p.1| } :=
    (measurable_snd measurableSet_Icc).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hG.sub (hL.comp measurable_fst))))
  have hmeas_lhs : Measurable (fun a : α =>
      (volume { t : ℝ | (a, t) ∈ { p : α × ℝ | p.2 ∈ Icc (x - (2 : ℝ)⁻¹ ^ j) (x + (2 : ℝ)⁻¹ ^ j) ∧
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < |G p.1 p.2 - L p.1| } }).toReal / (2 * (2 : ℝ)⁻¹ ^ j)) :=
    ((measurable_volume_slice hS).ennreal_toReal).div_const _
  exact measurableSet_le hmeas_lhs measurable_const

/-- Candidate approximate derivative of `f` at `x` extracted via dyadic lower medians. -/
def approxDerivCand (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  approxLimitCand (fun t => (f t - f x) / (t - x)) x

lemma measurable_approxDerivCand {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (x : ℝ) :
    Measurable (fun a : α => approxDerivCand (F a) x) := by
  have hQ : Measurable (Function.uncurry fun a t => (F a t - F a x) / (t - x)) := by
    have hFx : Measurable (fun a : α => F a x) := hF.comp (measurable_id.prodMk measurable_const)
    exact (hF.sub (hFx.comp measurable_fst)).div (measurable_snd.sub measurable_const)
  exact measurable_approxLimitCand hQ x

lemma approxDerivCand_eq_of_hasApproxDerivAt {f : ℝ → ℝ} (hf : Measurable f) {d x : ℝ}
    (hd : HasApproxDerivAt f d x) : approxDerivCand f x = d := by
  have hQ : Measurable (fun t : ℝ => (f t - f x) / (t - x)) :=
    (hf.sub measurable_const).div (measurable_id.sub measurable_const)
  exact approxLimitCand_eq_of_hasRelLenLimAt hQ ((hasApproxDerivAt_iff_hasRelLenLimAt f d x).mp hd)

lemma measurableSet_exists_hasApproxDerivAt {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (x : ℝ) :
    MeasurableSet { a : α | ∃ d : ℝ, HasApproxDerivAt (F a) d x } := by
  have hQ : Measurable (Function.uncurry fun a t => (F a t - F a x) / (t - x)) := by
    have hFx : Measurable (fun a : α => F a x) := hF.comp (measurable_id.prodMk measurable_const)
    exact (hF.sub (hFx.comp measurable_fst)).div (measurable_snd.sub measurable_const)
  have heq : { a : α | ∃ d : ℝ, HasApproxDerivAt (F a) d x } =
      { a : α | HasRelLenLimAt (fun t => (F a t - F a x) / (t - x)) (approxDerivCand (F a) x) x } := by
    ext a; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd⟩
      have hFa : Measurable (F a) := hF.comp (measurable_const.prodMk measurable_id)
      rw [approxDerivCand_eq_of_hasApproxDerivAt hFa hd]
      exact (hasApproxDerivAt_iff_hasRelLenLimAt (F a) d x).mp hd
    · intro h
      exact ⟨approxDerivCand (F a) x, (hasApproxDerivAt_iff_hasRelLenLimAt (F a) _ x).mpr h⟩
  rw [heq]
  exact measurableSet_hasRelLenLimAt hQ (measurable_approxDerivCand hF x) x

lemma measurableSet_hasApproxLinearExpAt {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (x : ℝ) :
    MeasurableSet { a : α | HasApproxLinearExpAt (F a) x } := by
  let c₀ : α → ℝ := fun a => approxLimitCand (F a) x
  have hc₀ : Measurable c₀ := measurable_approxLimitCand hF x
  let Q : α → ℝ → ℝ := fun a t => (F a t - c₀ a) / (t - x)
  have hQ : Measurable (Function.uncurry Q) :=
    (hF.sub (hc₀.comp measurable_fst)).div (measurable_snd.sub measurable_const)
  let c₁ : α → ℝ := fun a => approxLimitCand (Q a) x
  have hc₁ : Measurable c₁ := measurable_approxLimitCand hQ x
  have heq : { a : α | HasApproxLinearExpAt (F a) x } =
      { a : α | HasRelLenLimAt (Q a) (c₁ a) x } := by
    ext a; simp only [mem_ofPred_eq]
    have hFa : Measurable (F a) := hF.comp (measurable_const.prodMk measurable_id)
    have hvol_iff : ∀ (u₀ u₁ : ℝ),
        (∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ =>
          (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |F a t - u₀ - u₁ * (t - x)| }).toReal / (2 * r))
          (𝓝[>] 0) (𝓝 0)) ↔
        HasRelLenLimAt (fun t => (F a t - u₀) / (t - x)) u₁ x := fun u₀ u₁ => by
      have hv : ∀ ε r : ℝ,
          volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |F a t - u₀ - u₁ * (t - x)| } =
          volume { t ∈ Icc (x - r) (x + r) | ε < |(F a t - u₀) / (t - x) - u₁| } := fun ε r => by
        have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ x :=
          ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
        refine measure_congr ?_
        filter_upwards [hne_ae] with t ht
        change (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |F a s - u₀ - u₁ * (s - x)| }) ↔
          (t ∈ { s ∈ Icc (x - r) (x + r) | ε < |(F a s - u₀) / (s - x) - u₁| })
        have hne : t - x ≠ 0 := sub_ne_zero.mpr ht
        have heq' : |(F a t - u₀) / (t - x) - u₁| = |F a t - u₀ - u₁ * (t - x)| / |t - x| := by
          rw [← abs_div]; congr 1; field_simp [hne]
        exact ⟨fun ⟨hm, h1⟩ => ⟨hm, by rw [heq', lt_div_iff₀ (abs_pos.mpr hne)]; exact h1⟩,
          fun ⟨hm, h1⟩ => ⟨hm, by rw [heq', lt_div_iff₀ (abs_pos.mpr hne)] at h1; exact h1⟩⟩
      unfold HasRelLenLimAt; simp_rw [hv]
    constructor
    · rintro ⟨u₀, u₁, hu⟩
      have hcont : HasRelLenLimAt (F a) u₀ x := fun ε hε => by
        have h1 := hu 1 zero_lt_one
        refine squeeze_zero' ?_ ?_ h1
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact div_nonneg ENNReal.toReal_nonneg (by rw [mem_Ioi] at hr; positivity)
        · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (|u₁| + 1) by positivity)] with r ⟨hr_pos, hr_lt⟩
          refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (volume_subset_Icc_ne_top x _) (measure_mono ?_)) (by positivity)
          intro t ⟨⟨ht1, ht2⟩, hgt⟩
          refine ⟨⟨ht1, ht2⟩, ?_⟩
          have htx : |t - x| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
          have hr_mul : (|u₁| + 1) * r < ε := by
            have := (lt_div_iff₀ (show (0 : ℝ) < |u₁| + 1 by positivity)).mp hr_lt; linarith
          have htri : |F a t - u₀| ≤ |F a t - u₀ - u₁ * (t - x)| + |u₁| * |t - x| := by
            have heq' : F a t - u₀ = (F a t - u₀ - u₁ * (t - x)) + u₁ * (t - x) := by ring
            conv_lhs => rw [heq']
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
          nlinarith [htx, hr_mul, htri, abs_nonneg u₁, abs_nonneg (t - x)]
      have hc0_eq : c₀ a = u₀ := approxLimitCand_eq_of_hasRelLenLimAt hFa hcont
      have hQ_lim : HasRelLenLimAt (Q a) u₁ x := by
        have hEqQ : Q a = fun t => (F a t - u₀) / (t - x) := funext fun t => by simp [Q, hc0_eq]
        rw [hEqQ]; exact (hvol_iff u₀ u₁).mp hu
      have hQa_meas : Measurable (Q a) := hQ.comp (measurable_const.prodMk measurable_id)
      have hc1_eq : c₁ a = u₁ := approxLimitCand_eq_of_hasRelLenLimAt hQa_meas hQ_lim
      rwa [hc1_eq]
    · intro h
      exact ⟨c₀ a, c₁ a, (hvol_iff (c₀ a) (c₁ a)).mpr h⟩
  rw [heq]
  exact measurableSet_hasRelLenLimAt hQ hc₁ x

/-! ### 4. Calculus rules for `HasApproxDerivAt` -/

lemma HasApproxDerivAt.unique {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h1 : HasApproxDerivAt f d₁ x) (h2 : HasApproxDerivAt f d₂ x) : d₁ = d₂ :=
  hasRelLenLimAt_unique ((hasApproxDerivAt_iff_hasRelLenLimAt f d₁ x).mp h1)
    ((hasApproxDerivAt_iff_hasRelLenLimAt f d₂ x).mp h2)

lemma HasApproxDerivAt.of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasApproxDerivAt f d x := by
  intro ε hε
  have hev : ∀ᶠ t in 𝓝 x, |f t - f x - d * (t - x)| ≤ ε * |t - x| := by
    have h1 := (hasDerivAt_iff_isLittleO.mp h).bound hε
    filter_upwards [h1] with t ht
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hr_lt⟩
  have hempty : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d * (t - x)| } = ∅ := by
    ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro ⟨ht1, ht2⟩
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [hempty, measure_empty, ENNReal.toReal_zero, zero_div]

lemma HasApproxDerivAt.congr_ae_at {f g : ℝ → ℝ} {d x : ℝ}
    (hfx : f x = g x) (hae : f =ᵐ[volume] g) (hf : HasApproxDerivAt f d x) :
    HasApproxDerivAt g d x := fun ε hε => by
  refine (hf ε hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  have hvol : volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d * (t - x)| } =
      volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - g x - d * (t - x)| } := by
    refine measure_congr ?_
    filter_upwards [hae] with t ht
    change (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |f s - f x - d * (s - x)| }) ↔
      (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |g s - g x - d * (s - x)| })
    simp only [mem_ofPred_eq, ht, hfx]
  rw [hvol]

lemma HasApproxDerivAt.add {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasApproxDerivAt f df x) (hg : HasApproxDerivAt g dg x) :
    HasApproxDerivAt (fun t => f t + g t) (df + dg) x := by
  intro ε hε
  have ht := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by rw [mem_Ioi] at hr; positivity)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mem_Ioi] at hr
    have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t + g t - (f x + g x) - (df + dg) * (t - x)| } ⊆
        { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |f t - f x - df * (t - x)| } ∪
        { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - g x - dg * (t - x)| } := by
      intro t ⟨hm, hgt⟩
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at hnot
      have htri : |f t + g t - (f x + g x) - (df + dg) * (t - x)| ≤
          |f t - f x - df * (t - x)| + |g t - g x - dg * (t - x)| := by
        have heq : f t + g t - (f x + g x) - (df + dg) * (t - x) =
            (f t - f x - df * (t - x)) + (g t - g x - dg * (t - x)) := by ring
        rw [heq]; exact abs_add_le _ _
      linarith [hnot.1 hm, hnot.2 hm]
    have hvol : volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t + g t - (f x + g x) - (df + dg) * (t - x)| } ≤
        volume { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |f t - f x - df * (t - x)| } +
        volume { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - g x - dg * (t - x)| } :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨volume_subset_Icc_ne_top x _, volume_subset_Icc_ne_top x _⟩) hvol
    rw [ENNReal.toReal_add (volume_subset_Icc_ne_top x _) (volume_subset_Icc_ne_top x _)] at hto
    rw [← add_div]; exact div_le_div_of_nonneg_right hto (by positivity)

lemma HasApproxDerivAt.const_mul {f : ℝ → ℝ} {df x : ℝ} (c : ℝ) (hf : HasApproxDerivAt f df x) :
    HasApproxDerivAt (fun t => c * f t) (c * df) x := by
  by_cases hc : c = 0
  · subst hc; simpa using HasApproxDerivAt.of_hasDerivAt (hasDerivAt_const x (0 : ℝ))
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hf (ε / |c|) (div_pos hε hc_pos)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    congr 3; ext t
    have heq : |c * f t - c * f x - c * df * (t - x)| = |c| * |f t - f x - df * (t - x)| := by
      rw [← abs_mul]; congr 1; ring
    simp only [mem_ofPred_eq, heq]
    constructor
    · rintro ⟨hm, h1⟩; exact ⟨hm, by rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos] at h1; linarith⟩
    · rintro ⟨hm, h1⟩; exact ⟨hm, by rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos]; linarith⟩

lemma HasApproxDerivAt.mul_smooth_left {m f : ℝ → ℝ} {dm df x : ℝ}
    (hm : HasDerivAt m dm x) (hf : HasApproxDerivAt f df x) :
    HasApproxDerivAt (fun t => m t * f t) (dm * f x + m x * df) x := by
  intro ε hε
  have hlin_f : HasApproxDerivAt (fun t => m x * f t) (m x * df) x := HasApproxDerivAt.const_mul (m x) hf
  have hlin_m : HasApproxDerivAt (fun t => m t * f x) (dm * f x) x :=
    HasApproxDerivAt.of_hasDerivAt (hm.mul_const (f x))
  have hsum := HasApproxDerivAt.add hlin_m hlin_f
  have hm_lip : ∀ᶠ t in 𝓝 x, |m t - m x| ≤ (|dm| + 1) * |t - x| := by
    have h1 := (hasDerivAt_iff_isLittleO.mp hm).bound zero_lt_one
    filter_upwards [h1] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul, mul_comm (t - x) dm] at ht
    have htri : |m t - m x| ≤ |m t - m x - dm * (t - x)| + |dm| * |t - x| := by
      have : m t - m x = (m t - m x - dm * (t - x)) + dm * (t - x) := by ring
      conv_lhs => rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    linarith
  obtain ⟨δ₁, hδ₁, hball_m⟩ := Metric.eventually_nhds_iff.mp hm_lip
  have ht := (hsum (ε / 2) (half_pos hε)).add (hf 1 zero_lt_one)
  rw [add_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by rw [mem_Ioi] at hr; positivity)
  · set δ₂ : ℝ := min δ₁ (ε / (2 * (|dm| + 1) * (|df| + 1)))
    have hδ₂ : 0 < δ₂ := lt_min hδ₁ (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ₂] with r ⟨hr_pos, hr_lt⟩
    have hr_d1 : r < δ₁ := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_d2 : r < ε / (2 * (|dm| + 1) * (|df| + 1)) := lt_of_lt_of_le hr_lt (min_le_right _ _)
    have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |m t * f t - m x * f x - (dm * f x + m x * df) * (t - x)| } ⊆
        { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |m t * f x + m x * f t - (m x * f x + m x * f x) - (dm * f x + m x * df) * (t - x)| } ∪
        { t ∈ Icc (x - r) (x + r) | 1 * |t - x| < |f t - f x - df * (t - x)| } := by
      intro t ⟨htI, hgt⟩
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at hnot
      have htx_r : |t - x| ≤ r := abs_le.mpr ⟨by linarith [htI.1], by linarith [htI.2]⟩
      have hmt : |m t - m x| ≤ (|dm| + 1) * |t - x| :=
        hball_m (by rw [Real.dist_eq]; exact lt_of_le_of_lt htx_r hr_d1)
      have hft : |f t - f x| ≤ (|df| + 1) * |t - x| := by
        have htri : |f t - f x| ≤ |f t - f x - df * (t - x)| + |df| * |t - x| := by
          have : f t - f x = (f t - f x - df * (t - x)) + df * (t - x) := by ring
          conv_lhs => rw [this]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
        linarith [hnot.2 htI]
      have hprod_le : |(m t - m x) * (f t - f x)| ≤ (ε / 2) * |t - x| := by
        rw [abs_mul]
        have h1 : |m t - m x| * |f t - f x| ≤ ((|dm| + 1) * (|df| + 1) * r) * |t - x| := by
          have ha := mul_le_mul hmt hft (abs_nonneg _) (by positivity)
          have hb : (|dm| + 1) * |t - x| * ((|df| + 1) * |t - x|) ≤
              (|dm| + 1) * r * ((|df| + 1) * |t - x|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htx_r (by positivity)) (by positivity)
          linarith only [ha, hb, show (|dm| + 1) * r * ((|df| + 1) * |t - x|) = ((|dm| + 1) * (|df| + 1) * r) * |t - x| by ring]
        have h2 : (|dm| + 1) * (|df| + 1) * r ≤ ε / 2 := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (|dm| + 1) * (|df| + 1) by positivity)).mp hr_d2
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      have hident : m t * f t - m x * f x - (dm * f x + m x * df) * (t - x) =
          (m t - m x) * (f t - f x) +
          (m t * f x + m x * f t - (m x * f x + m x * f x) - (dm * f x + m x * df) * (t - x)) := by ring
      have htri := abs_add_le ((m t - m x) * (f t - f x))
        (m t * f x + m x * f t - (m x * f x + m x * f x) - (dm * f x + m x * df) * (t - x))
      rw [← hident] at htri
      linarith [hnot.1 htI, hprod_le, htri]
    have hvol : volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |m t * f t - m x * f x - (dm * f x + m x * df) * (t - x)| } ≤
        volume { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |m t * f x + m x * f t - (m x * f x + m x * f x) - (dm * f x + m x * df) * (t - x)| } +
        volume { t ∈ Icc (x - r) (x + r) | 1 * |t - x| < |f t - f x - df * (t - x)| } :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨volume_subset_Icc_ne_top x _, volume_subset_Icc_ne_top x _⟩) hvol
    rw [ENNReal.toReal_add (volume_subset_Icc_ne_top x _) (volume_subset_Icc_ne_top x _)] at hto
    rw [← add_div]; exact div_le_div_of_nonneg_right hto (by positivity)

lemma HasApproxDerivAt.comp_scale {f : ℝ → ℝ} {d : ℝ} (c : ℝ) (hc : c ≠ 0)
    (hf : HasApproxDerivAt f d 0) :
    HasApproxDerivAt (fun s => f (c * s)) (c * d) 0 := by
  intro ε hε
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hten : Tendsto (fun r : ℝ => |c| * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun r : ℝ => |c| * r) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr; rw [mem_Ioi] at hr ⊢; exact mul_pos hc_pos hr
  refine ((hf (ε / |c|) (div_pos hε hc_pos)).comp hten).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [mem_Ioi] at hr
  have hpre : { s ∈ Icc (0 - r) (0 + r) | ε * |s - 0| < |f (c * s) - f (c * 0) - c * d * (s - 0)| } =
      (fun s => c * s) ⁻¹' { t ∈ Icc (0 - |c| * r) (0 + |c| * r) | (ε / |c|) * |t - 0| < |f t - f 0 - d * (t - 0)| } := by
    ext s; simp only [mem_ofPred_eq, mem_preimage, sub_zero, zero_sub, zero_add, mul_zero, mem_Icc]
    have hIcc : (-r ≤ s ∧ s ≤ r) ↔ (-(|c| * r) ≤ c * s ∧ c * s ≤ |c| * r) := by
      rw [← abs_le, ← abs_le, abs_mul]
      exact ⟨fun h => mul_le_mul_of_nonneg_left h hc_pos.le,
        fun h => le_of_mul_le_mul_left h hc_pos⟩
    have hineq : (ε * |s| < |f (c * s) - f 0 - c * d * s|) ↔
        ((ε / |c|) * |c * s| < |f (c * s) - f 0 - d * (c * s)|) := by
      rw [abs_mul, show (ε / |c|) * (|c| * |s|) = ε * |s| by field_simp [hc_pos.ne'],
        show d * (c * s) = c * d * s by ring]
    exact and_congr hIcc hineq
  change (volume { t ∈ Icc (0 - |c| * r) (0 + |c| * r) |
      (ε / |c|) * |t - 0| < |f t - f 0 - d * (t - 0)| }).toReal / (2 * (|c| * r)) =
    (volume { s ∈ Icc (0 - r) (0 + r) | ε * |s - 0| < |f (c * s) - f (c * 0) - c * d * (s - 0)| }).toReal / (2 * r)
  rw [hpre, Real.volume_preimage_mul_left hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
  set v := (volume { t ∈ Icc (0 - |c| * r) (0 + |c| * r) |
      (ε / |c|) * |t - 0| < |f t - f 0 - d * (t - 0)| }).toReal
  field_simp [hc_pos.ne']

lemma HasApproxDerivAt.comp_shift {f : ℝ → ℝ} {d x₀ : ℝ}
    (hf : HasApproxDerivAt f d x₀) :
    HasApproxDerivAt (fun s => f (x₀ + s)) d 0 := by
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  congr 2
  have hpre : { s ∈ Icc (0 - r) (0 + r) | ε * |s - 0| < |f (x₀ + s) - f (x₀ + 0) - d * (s - 0)| } =
      (fun s => x₀ + s) ⁻¹' { t ∈ Icc (x₀ - r) (x₀ + r) | ε * |t - x₀| < |f t - f x₀ - d * (t - x₀)| } := by
    ext s; simp only [mem_ofPred_eq, mem_preimage, mem_Icc, sub_zero, zero_sub, zero_add, add_zero, add_sub_cancel_left]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hpre, measure_preimage_add]

lemma HasApproxDerivAt.comp_shift_iff {f : ℝ → ℝ} {d x₀ : ℝ} :
    HasApproxDerivAt (fun s => f (x₀ + s)) d 0 ↔ HasApproxDerivAt f d x₀ := by
  refine ⟨fun h => ?_, fun h => HasApproxDerivAt.comp_shift h⟩
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  congr 2
  have hpre : { t ∈ Icc (x₀ - r) (x₀ + r) | ε * |t - x₀| < |f t - f x₀ - d * (t - x₀)| } =
      (fun t => -x₀ + t) ⁻¹' { s ∈ Icc (0 - r) (0 + r) | ε * |s - 0| < |f (x₀ + s) - f (x₀ + 0) - d * (s - 0)| } := by
    ext t; simp only [mem_ofPred_eq, mem_preimage, mem_Icc, sub_zero, zero_sub, zero_add, add_zero,
      add_neg_cancel_left]
    rw [show -x₀ + t = t - x₀ by ring]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hpre, measure_preimage_add]

end SmallParameterStandardMap.Rigidity.R24
