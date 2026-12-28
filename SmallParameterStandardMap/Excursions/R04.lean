module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Record `R04` (`a478c34638a66acf`): Stationary Excursion Loss and Crossing Identity

Formalization of `StationaryExcursionLossProp`: for any stationary two-sided `SL(2, ℝ)`
cocycle height process `H : P.Ω → ℤ → ℝ` with shift-recentered heights `H ω 0 = 0`,
`H (T^n ω) i = H ω (i + n) - H ω n`, integrable one-step increment `H (·) 1`, and
two-sided asymptotic speed `v` (`|v| = χ` a.e., `∫ H(·, 1) = ∫ v`), the unpaired forward
and backward excursion widths
`W_+ = max 0 (⨅_{i ≥ 1} H_i)` and `W_- = max 0 (⨅_{i ≥ 1} H_{-i})`
satisfy the exact crossing mass identities:
* `∫ W_+ dμ = ∫ max(0, v) dμ`,
* `∫ W_- dμ = ∫ max(0, -v) dμ`,
* `∫ W_+ dμ + ∫ W_- dμ = ∫ χ dμ`.
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

/-! ### Elementary real-analysis helpers for running extrema and Cesàro averages -/

private lemma finset_range_inf'_succ (f : ℕ → ℝ) (n : ℕ) :
    (Finset.range (n + 2)).inf' Finset.nonempty_range_add_one f =
      min ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one f) (f (n + 1)) := by
  apply le_antisymm
  · refine le_min ?_ (Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))))
    refine Finset.le_inf' _ _ fun j hj => ?_
    exact Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  · refine Finset.le_inf' _ _ fun j hj => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
    · exact (min_le_left _ _).trans (Finset.inf'_le f (Finset.mem_range.mpr hlt))
    · exact min_le_right _ _

private lemma finset_range_sup'_succ (f : ℕ → ℝ) (n : ℕ) :
    (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one f =
      max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f) (f (n + 1)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
    · exact (Finset.le_sup' f (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le ?_ (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))))
    refine Finset.sup'_le _ _ fun j hj => ?_
    exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))

/-- Clamping `x` to `[-M, M]` leaves residual at most `B` whenever `|x| ≤ M / 2 + B` (`M > 0`, `B ≥ 0`). -/
private lemma abs_sub_clamp_le {x M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hx : |x| ≤ M / 2 + B) :
    |x - max (-M) (min M x)| ≤ B := by
  rcases abs_cases x with ⟨hx1, hx0⟩ | ⟨hx1, hx0⟩
  · by_cases hle : x ≤ M
    · have hmin : min M x = x := min_eq_right hle
      have hmax : max (-M) x = x := max_eq_right (by linarith)
      rw [hmin, hmax, sub_self, abs_zero]
      exact hB
    · push Not at hle
      have hmin : min M x = M := min_eq_left hle.le
      have hmax : max (-M) M = M := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_pos (by linarith)]
      linarith
  · by_cases hge : -M ≤ x
    · have hmin : min M x = x := min_eq_right (by linarith)
      have hmax : max (-M) x = x := max_eq_right hge
      rw [hmin, hmax, sub_self, abs_zero]
      exact hB
    · push Not at hge
      have hmin : min M x = x := min_eq_right (by linarith)
      have hmax : max (-M) x = -M := max_eq_left hge.le
      rw [hmin, hmax, abs_of_neg (by linarith)]
      linarith

/-- Cesàro mean of a convergent real sequence converges to the same limit. -/
private lemma tendsto_cesaro_mean {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, u k) / (K : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.range N₀, |u k - L|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max (max N₀ 1) K₁, fun K hK => ?_⟩
  have hKN₀ : N₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hK)
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hK)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKK₁ : (2 * B / ε) < (K : ℝ) := lt_of_lt_of_le hK₁ (by exact_mod_cast (le_max_right _ _ |>.trans hK))
  rw [Real.dist_eq]
  have hrewrite : (∑ k ∈ Finset.range K, u k) / (K : ℝ) - L =
      (∑ k ∈ Finset.range K, (u k - L)) / (K : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hKpos]
  have hsplit : Finset.range K = Finset.range N₀ ∪ Finset.Ico N₀ K := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ K) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  have h1 : |∑ k ∈ Finset.range K, (u k - L)| / (K : ℝ) ≤
      (∑ k ∈ Finset.range K, |u k - L|) / (K : ℝ) :=
    div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hKpos.le
  have h2 : (∑ k ∈ Finset.range K, |u k - L|) / (K : ℝ) =
      (B + ∑ k ∈ Finset.Ico N₀ K, |u k - L|) / (K : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj]
  have h3 : (B + ∑ k ∈ Finset.Ico N₀ K, |u k - L|) / (K : ℝ) ≤
      (B + ∑ _k ∈ Finset.Ico N₀ K, (ε / 2)) / (K : ℝ) := by
    apply div_le_div_of_nonneg_right _ hKpos.le
    have hsum : ∑ k ∈ Finset.Ico N₀ K, |u k - L| ≤ ∑ _k ∈ Finset.Ico N₀ K, (ε / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := hN₀ k (Finset.mem_Ico.mp hk).1
      rw [Real.dist_eq] at hk'
      exact hk'.le
    linarith
  have h4 : (B + ∑ _k ∈ Finset.Ico N₀ K, (ε / 2)) / (K : ℝ) =
      B / (K : ℝ) + ((K - N₀ : ℕ) : ℝ) * (ε / 2) / (K : ℝ) := by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, add_div]
  have h5 : B / (K : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hKpos]
    have := (div_lt_iff₀ hε).mp hKK₁
    linarith
  have h6 : ((K - N₀ : ℕ) : ℝ) * (ε / 2) / (K : ℝ) ≤ ε / 2 := by
    have hle : ((K - N₀ : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K N₀
    calc ((K - N₀ : ℕ) : ℝ) * (ε / 2) / (K : ℝ)
        ≤ (K : ℝ) * (ε / 2) / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hKpos.le
      _ = ε / 2 := mul_div_cancel_left₀ _ hKpos.ne'
  linarith

/-- Running minimum `min_{0 ≤ j ≤ K} a_j / K` converges to `min 0 c` when `a_0 = 0` and `a_n / n → c`. -/
private lemma tendsto_running_min_div {a : ℕ → ℝ} {c : ℝ}
    (ha0 : a 0 = 0) (halim : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto
      (fun K : ℕ => ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one a) / (K : ℝ))
      atTop (𝓝 (min 0 c)) := by
  rw [Metric.tendsto_atTop] at halim ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := halim (ε / 2) (half_pos hε)
  let N₁ := max N₀ 1
  let B : ℝ := ∑ j ∈ Finset.range N₁, |a j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max N₁ K₁, fun K hK => ?_⟩
  have hKN₁ : N₁ ≤ K := le_trans (le_max_left _ _) hK
  have hKN₀ : N₀ ≤ K := le_trans (le_max_left _ _) hKN₁
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hKN₁
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hBK : B / (K : ℝ) < ε / 2 := by
    have hKK₁ : 2 * B / ε < (K : ℝ) := lt_of_lt_of_le hK₁ (by exact_mod_cast (le_max_right _ _ |>.trans hK))
    rw [div_lt_iff₀ hKpos]
    have := (div_lt_iff₀ hε).mp hKK₁
    linarith
  let mK := (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one a
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Lower bound: `min 0 c - ε < mK / K`
    have hlow : -B + min 0 (c - ε / 2) * (K : ℝ) ≤ mK := by
      refine Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj => ?_
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjN : j < N₁
      · have hjB : |a j| ≤ B :=
          Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.mpr hjN)
        have h1 : -B ≤ a j := by linarith [neg_abs_le (a j)]
        have h2 : min 0 (c - ε / 2) * (K : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hKpos.le
        linarith
      · push Not at hjN
        have hjN₀ : N₀ ≤ j := le_trans (le_max_left _ _) hjN
        have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hjN
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hdist := hN₀ j hjN₀
        rw [Real.dist_eq, abs_lt] at hdist
        have hcj : (c - ε / 2) * (j : ℝ) ≤ a j := by
          have := (lt_div_iff₀ hjpos).mp (by linarith [hdist.1] : c - ε / 2 < a j / (j : ℝ))
          linarith
        have hminj : min 0 (c - ε / 2) * (j : ℝ) ≤ (c - ε / 2) * (j : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hjpos.le
        have hjKR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
        have hminK : min 0 (c - ε / 2) * (K : ℝ) ≤ min 0 (c - ε / 2) * (j : ℝ) :=
          mul_le_mul_of_nonpos_left hjKR (min_le_left _ _)
        linarith
    have hdiv : -(B / (K : ℝ)) + min 0 (c - ε / 2) ≤ mK / (K : ℝ) := by
      have := div_le_div_of_nonneg_right hlow hKpos.le
      rwa [add_div, neg_div, mul_div_cancel_right₀ _ hKpos.ne'] at this
    have hmin_sub : min 0 c - ε / 2 ≤ min 0 (c - ε / 2) := by
      rcases le_total 0 c with hc | hc
      · simp only [min_eq_left hc]
        exact le_min (by linarith) (by linarith)
      · simp only [min_eq_right hc, min_eq_right (by linarith : c - ε / 2 ≤ 0)]
        exact le_rfl
    dsimp only [mK] at hdiv
    linarith
  · -- Upper bound: `mK / K < min 0 c + ε`
    have hm0 : mK ≤ 0 := by
      have h0mem : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K)
      exact (Finset.inf'_le a h0mem).trans ha0.le
    have hmK : mK ≤ a K :=
      Finset.inf'_le a (Finset.mem_range.mpr (Nat.lt_succ_self K))
    have hdistK := hN₀ K hKN₀
    rw [Real.dist_eq, abs_lt] at hdistK
    dsimp only [mK] at hm0 hmK
    rcases le_total 0 c with hc | hc
    · rw [min_eq_left hc]
      have : (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one a / (K : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hm0 hKpos.le
      linarith
    · rw [min_eq_right hc]
      have : (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one a / (K : ℝ) ≤
          a K / (K : ℝ) := div_le_div_of_nonneg_right hmK hKpos.le
      linarith [hdistK.2]

/-- Running maximum `max_{0 ≤ j ≤ K} (-a_j) / K` converges to `max 0 (-c)` when `a_0 = 0` and `a_n / n → c`. -/
private lemma tendsto_running_max_neg_div {a : ℕ → ℝ} {c : ℝ}
    (ha0 : a 0 = 0) (halim : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto
      (fun K : ℕ => ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun j => -a j)) / (K : ℝ))
      atTop (𝓝 (max 0 (-c))) := by
  have hb0 : (fun j => a j) 0 = 0 := ha0
  have hmin := tendsto_running_min_div hb0 halim
  have hneg := hmin.neg
  have h_target_eq : -min 0 c = max 0 (-c) := by
    rcases le_total 0 c with hc | hc
    · rw [min_eq_left hc, neg_zero, max_eq_left (by linarith)]
    · rw [min_eq_right hc, max_eq_right (by linarith)]
  rw [h_target_eq] at hneg
  refine hneg.congr fun K => ?_
  have hsup : (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun j => -a j) =
      - (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one a := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj => ?_
      linarith [Finset.inf'_le a hj]
    · rw [neg_le]
      refine Finset.le_inf' _ _ fun j hj => ?_
      have := Finset.le_sup' (fun j => -a j) hj
      linarith
  rw [hsup, neg_div]

/-- For any `f : ℕ → ℝ`, the truncated finite infima `max 0 (min_{0 ≤ i ≤ N} f i)` converge
to `max 0 (⨅ i : ℕ, f i)` in `ℝ` (handling both `BddBelow` and `¬ BddBelow` via `Real.sInf_def`). -/
private lemma tendsto_max_zero_finset_inf {f : ℕ → ℝ} :
    Tendsto
      (fun N : ℕ => max 0 ((Finset.range (N + 1)).inf' Finset.nonempty_range_add_one f))
      atTop (𝓝 (max 0 (⨅ i : ℕ, f i))) := by
  by_cases hB : BddBelow (Set.range f)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : ⨅ i : ℕ, f i < (⨅ i : ℕ, f i) + ε := lt_add_of_pos_right _ hε
    obtain ⟨i₀, hi₀⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨i₀, fun N hN => ?_⟩
    let mN := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one f
    have hlow : (⨅ i : ℕ, f i) ≤ mN :=
      Finset.le_inf' _ _ fun i _ => ciInf_le hB i
    have hhigh : mN < (⨅ i : ℕ, f i) + ε :=
      lt_of_le_of_lt (Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))) hi₀
    rw [Real.dist_eq, abs_lt]
    have h1 : max 0 (⨅ i : ℕ, f i) ≤ max 0 mN := max_le_max_left 0 hlow
    have h2 : max 0 mN < max 0 (⨅ i : ℕ, f i) + ε := by
      refine max_lt ?_ ?_
      · linarith [le_max_left 0 (⨅ i : ℕ, f i)]
      · linarith [le_max_right 0 (⨅ i : ℕ, f i)]
    dsimp only [mN] at h1 h2
    constructor <;> linarith
  · have hsInf : (⨅ i : ℕ, f i) = 0 := by
      change sInf (Set.range f) = 0
      exact Real.sInf_of_not_bddBelow hB
    rw [hsInf, max_self]
    have hnot : ¬ (0 ∈ lowerBounds (Set.range f)) := fun h0 => hB ⟨0, h0⟩
    simp only [mem_lowerBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      not_forall, not_le] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i₀] with N hN
    symm
    apply max_eq_left
    exact (Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))).trans hi₀.le

/-! ### `L^1` convergence under Birkhoff-average domination on a probability space -/

/-- If `g_K → g` a.e. on a probability space with `MeasurePreserving T μ μ` and
`|g_K ω| ≤ (1 / K) ∑_{j < K} φ (T^j ω)` for a nonnegative `Integrable φ μ` and `Integrable g μ`,
then `∫ g_K dμ → ∫ g dμ`. -/
private lemma tendsto_integral_of_birkhoff_dom {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ)
    {φ : Ω → ℝ} (hφ_nn : ∀ ω, 0 ≤ φ ω) (hφ_int : Integrable φ μ)
    {gseq : ℕ → Ω → ℝ} (hgseq_meas : ∀ K, 1 ≤ K → AEStronglyMeasurable (gseq K) μ)
    {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hdom : ∀ K, 1 ≤ K → ∀ ω, |gseq K ω| ≤ (∑ j ∈ Finset.range K, φ (T^[j] ω)) / (K : ℝ))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun K => gseq K ω) atTop (𝓝 (g ω))) :
    Tendsto (fun K => ∫ ω, gseq K ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hBirk_int : ∀ (ψ : Ω → ℝ), Integrable ψ μ → ∀ K : ℕ, 1 ≤ K →
      Integrable (fun ω => (∑ j ∈ Finset.range K, ψ (T^[j] ω)) / (K : ℝ)) μ ∧
      (∫ ω, (∑ j ∈ Finset.range K, ψ (T^[j] ω)) / (K : ℝ) ∂μ) = ∫ ω, ψ ω ∂μ := by
    intro ψ hψ K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hterm : ∀ j ∈ Finset.range K, Integrable (fun ω => ψ (T^[j] ω)) μ :=
      fun j _ => (hT.iterate j).integrable_comp_of_integrable hψ
    have hsum_int : Integrable (fun ω => ∑ j ∈ Finset.range K, ψ (T^[j] ω)) μ :=
      integrable_finsetSum _ hterm
    refine ⟨hsum_int.div_const (K : ℝ), ?_⟩
    rw [integral_div, integral_finsetSum _ hterm]
    have heq : ∀ j ∈ Finset.range K, (∫ ω, ψ (T^[j] ω) ∂μ) = ∫ ω, ψ ω ∂μ := by
      intro j _
      have hmp := hT.iterate j
      have hae : AEStronglyMeasurable ψ (Measure.map (T^[j]) μ) := by
        rw [hmp.map_eq]
        exact hψ.aestronglyMeasurable
      simpa only [hmp.map_eq] using (integral_map hmp.measurable.aemeasurable hae).symm
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hKpos.ne']
  have hgseq_int : ∀ K, 1 ≤ K → Integrable (gseq K) μ := by
    intro K hK
    refine (hBirk_int φ hφ_int K hK).1.mono' (hgseq_meas K hK) ?_
    exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hdom K hK ω
  -- Tail of `φ` above `M / 2` tends to `0` in `L^1` as `M : ℕ → ∞`
  let tail (m : ℕ) (ω : Ω) : ℝ := max 0 (φ ω - ((m + 1 : ℝ) / 2))
  have htail_int : ∀ m, Integrable (tail m) μ := fun m =>
    (integrable_const 0).sup (hφ_int.sub (integrable_const _))
  have htail_tendsto : Tendsto (fun m : ℕ => ∫ ω, tail m ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence φ
      (fun m => (htail_int m).aestronglyMeasurable) hφ_int
      (fun m => Eventually.of_forall fun ω => by
        have hnn : 0 ≤ tail m ω := le_max_left _ _
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact max_le (hφ_nn ω) (by linarith))
      (Eventually.of_forall fun ω => by
        apply tendsto_const_nhds.congr'
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * φ ω)
        filter_upwards [eventually_ge_atTop m₀] with m hm
        have hmR : 2 * φ ω < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast hm)
        symm
        exact max_eq_left (by linarith))
    simpa only [integral_zero] using h
  -- Also `clamp M g → g` in `L^1` as `M → ∞`
  let clamp (M : ℝ) (x : ℝ) : ℝ := max (-M) (min M x)
  have hclamp_cont : ∀ M : ℝ, Continuous (clamp M) := fun M =>
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_le_abs : ∀ M : ℝ, 0 < M → ∀ x : ℝ, |clamp M x| ≤ min M |x| := by
    intro M hM x
    dsimp only [clamp]
    refine le_min ?_ ?_
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rcases abs_cases x with ⟨rfl_abs, hx0⟩ | ⟨hneg_abs, hx0⟩
      · have h0min : 0 ≤ min M x := le_min hM.le hx0
        rw [rfl_abs, abs_of_nonneg (le_trans h0min (le_max_right _ _)),
          max_eq_right (by linarith)]
        exact min_le_right _ _
      · rw [hneg_abs]
        have hmin : min M x = x := min_eq_right (by linarith)
        rw [hmin]
        rcases le_total (-M) x with hMx | hMx
        · rw [max_eq_right hMx, abs_of_nonpos hx0.le]
        · rw [max_eq_left hMx, abs_neg, abs_of_pos hM]
          linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `m` so `∫ tail m dμ < ε / 3` AND `∫ |g - clamp (m+1) g| dμ < ε / 3`
  have hclamp_g_tendsto :
      Tendsto (fun m : ℕ => ∫ ω, |g ω - clamp (m + 1 : ℝ) (g ω)| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun m ω => |g ω - clamp (m + 1 : ℝ) (g ω)|) (f := fun _ : Ω => (0 : ℝ))
      (fun ω => 2 * |g ω|)
      (fun m => AEStronglyMeasurable.norm (f := fun ω => g ω - clamp (m + 1 : ℝ) (g ω))
        (hg_int.aestronglyMeasurable.sub
          ((hclamp_cont _).comp_aestronglyMeasurable hg_int.aestronglyMeasurable)))
      (hg_int.norm.const_mul 2)
      (fun m => Eventually.of_forall fun ω => by
        have hM : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have hc := (hclamp_le_abs (m + 1 : ℝ) hM (g ω)).trans (min_le_right _ _)
        have htri : |g ω - clamp (m + 1 : ℝ) (g ω)| ≤ |g ω| + |clamp (m + 1 : ℝ) (g ω)| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g ω) (-clamp (m + 1 : ℝ) (g ω))
        change |(|g ω - clamp (m + 1 : ℝ) (g ω)|)| ≤ 2 * |g ω|
        rw [abs_abs]
        linarith)
      (Eventually.of_forall fun ω => by
        apply tendsto_const_nhds.congr'
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt |g ω|
        filter_upwards [eventually_ge_atTop m₀] with m hm
        have hmR : |g ω| < (m + 1 : ℝ) := by
          have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hbounds := abs_lt.mp hmR
        symm
        simp only [clamp, min_eq_right hbounds.2.le, max_eq_right hbounds.1.le, sub_self,
          abs_zero])
    simpa only [integral_zero] using h
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := (Metric.tendsto_atTop.mp hclamp_g_tendsto) (ε / 3) (by positivity)
  let m := max m₁ m₂
  let M : ℝ := (m + 1 : ℝ)
  have hM : 0 < M := by positivity
  have htail_small : ∫ ω, tail m ω ∂μ < ε / 3 := by
    have h := hm₁ m (le_max_left _ _)
    have hnn : 0 ≤ ∫ ω, tail m ω ∂μ := integral_nonneg fun _ => le_max_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  have hclamp_g_small : ∫ ω, |g ω - clamp M (g ω)| ∂μ < ε / 3 := by
    have h := hm₂ m (le_max_right _ _)
    have hnn : 0 ≤ ∫ ω, |g ω - clamp M (g ω)| ∂μ := integral_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  -- For fixed `M`, `∫ clamp M (gseq K) dμ → ∫ clamp M g dμ` by bounded dominated convergence
  have hclamp_K_tendsto :
      Tendsto (fun K : ℕ => ∫ ω, clamp M (gseq (K + 1) ω) ∂μ) atTop
        (𝓝 (∫ ω, clamp M (g ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun K => (hclamp_cont M).comp_aestronglyMeasurable (hgseq_meas (K + 1) (by omega)))
      (integrable_const M)
      (fun K => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (hclamp_le_abs M hM _).trans (min_le_left _ _))
      ?_
    filter_upwards [hlim] with ω hω
    exact ((hclamp_cont M).continuousAt.tendsto.comp hω).comp (tendsto_add_atTop_nat 1)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hclamp_K_tendsto) (ε / 3) (by positivity)
  refine ⟨K₀ + 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hKsub : K₀ ≤ K - 1 := by omega
  have hKeq : K - 1 + 1 = K := by omega
  have hmid : |∫ ω, clamp M (gseq K ω) ∂μ - ∫ ω, clamp M (g ω) ∂μ| < ε / 3 := by
    have h := hK₀ (K - 1) hKsub
    rwa [hKeq, Real.dist_eq] at h
  -- Bound `|∫ gseq K - ∫ clamp M (gseq K)| ≤ ∫ tail m < ε / 3`
  have hclampK_int : Integrable (fun ω => clamp M (gseq K ω)) μ :=
    (integrable_const M).mono' ((hclamp_cont M).comp_aestronglyMeasurable (hgseq_meas K hK1))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (hclamp_le_abs M hM _).trans (min_le_left _ _))
  have hclampg_int : Integrable (fun ω => clamp M (g ω)) μ :=
    (integrable_const M).mono' ((hclamp_cont M).comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (hclamp_le_abs M hM _).trans (min_le_left _ _))
  have hK_tail_le : |∫ ω, gseq K ω ∂μ - ∫ ω, clamp M (gseq K ω) ∂μ| ≤ ∫ ω, tail m ω ∂μ := by
    rw [← integral_sub (hgseq_int K hK1) hclampK_int]
    refine (abs_integral_le_integral_abs).trans ?_
    have hBirk_tail := hBirk_int (tail m) (htail_int m) K hK1
    rw [← hBirk_tail.2]
    refine integral_mono ((hgseq_int K hK1).sub hclampK_int).norm hBirk_tail.1 fun ω => ?_
    change |gseq K ω - clamp M (gseq K ω)| ≤ (∑ j ∈ Finset.range K, tail m (T^[j] ω)) / (K : ℝ)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hBnn : 0 ≤ (∑ j ∈ Finset.range K, tail m (T^[j] ω)) / (K : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) hKpos.le
    refine abs_sub_clamp_le hM hBnn ((hdom K hK1 ω).trans ?_)
    have hsum_le : ∑ j ∈ Finset.range K, φ (T^[j] ω) ≤
        ∑ j ∈ Finset.range K, (M / 2 + tail m (T^[j] ω)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [tail, M]
      linarith [le_max_right (0 : ℝ) (φ (T^[j] ω) - (m + 1 : ℝ) / 2)]
    calc (∑ j ∈ Finset.range K, φ (T^[j] ω)) / (K : ℝ)
        ≤ (∑ j ∈ Finset.range K, (M / 2 + tail m (T^[j] ω))) / (K : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hKpos.le
      _ = M / 2 + (∑ j ∈ Finset.range K, tail m (T^[j] ω)) / (K : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hKpos.ne']
  have hg_tail_le : |∫ ω, clamp M (g ω) ∂μ - ∫ ω, g ω ∂μ| ≤ ∫ ω, |g ω - clamp M (g ω)| ∂μ := by
    rw [abs_sub_comm, ← integral_sub hg_int hclampg_int]
    exact abs_integral_le_integral_abs
  rw [Real.dist_eq]
  have htri : |∫ ω, gseq K ω ∂μ - ∫ ω, g ω ∂μ| ≤
      |∫ ω, gseq K ω ∂μ - ∫ ω, clamp M (gseq K ω) ∂μ| +
      |∫ ω, clamp M (gseq K ω) ∂μ - ∫ ω, clamp M (g ω) ∂μ| +
      |∫ ω, clamp M (g ω) ∂μ - ∫ ω, g ω ∂μ| := by
    have h1 := abs_sub_le (∫ ω, gseq K ω ∂μ) (∫ ω, clamp M (gseq K ω) ∂μ) (∫ ω, g ω ∂μ)
    have h2 := abs_sub_le (∫ ω, clamp M (gseq K ω) ∂μ) (∫ ω, clamp M (g ω) ∂μ) (∫ ω, g ω ∂μ)
    linarith
  linarith

/-! ### Main Theorem of `R04`: `stationaryExcursionLoss_proof` -/

/-- **Theorem (`R04`, `a478c34638a66acf`)**: Stationary excursion crossing mass identities. -/
theorem stationaryExcursionLoss_proof : StationaryExcursionLossProp := by
  intro P H χ v hH0 hHcoc _hHstep hIntH1 hIntχ hvχ hTendsto hMeanEq Wp Wm hIntW
  let _ : MeasurableSpace P.Ω := P.mΩ
  have _ : IsProbabilityMeasure P.μ := P.isProb
  obtain ⟨hIntWp, hIntWm⟩ := hIntW
  -- Forward cocycle representation `H ω n = ∑_{j < n} H (T^j ω) 1`
  have hH_birkhoff : ∀ (n : ℕ) (ω : P.Ω),
      H ω (n : ℤ) = ∑ j ∈ Finset.range n, H (P.shift^[j] ω) 1 := by
    intro n
    induction n with
    | zero =>
      intro ω
      simpa using hH0 ω
    | succ n ih =>
      intro ω
      have hstep := hHcoc ω n 1
      have hidx : (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx] at hstep
      rw [Finset.sum_range_succ, ← ih ω]
      linarith
  -- Integrability of `H (·) n` for all `n : ℕ`
  have hIntHn : ∀ n : ℕ, Integrable (fun ω => H ω (n : ℤ)) P.μ := by
    intro n
    have heq : (fun ω => H ω (n : ℤ)) =
        fun ω => ∑ j ∈ Finset.range n, H (P.shift^[j] ω) 1 :=
      funext (hH_birkhoff n)
    rw [heq]
    exact integrable_finsetSum _ fun j _ =>
      (P.shift_mp.iterate j).integrable_comp_of_integrable hIntH1
  -- Integrability of `v`, `max 0 v`, `min 0 v`, and `max 0 (-v)`
  have hv_meas : AEStronglyMeasurable v P.μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n : ℕ => fun ω => H ω ((n + 1 : ℕ) : ℤ) / ((n + 1 : ℕ) : ℝ))
      (fun n => ((hIntHn (n + 1)).div_const _).aestronglyMeasurable) ?_
    filter_upwards [hTendsto] with ω hω
    exact hω.1.comp (tendsto_add_atTop_nat 1)
  have hIntv : Integrable v P.μ := by
    refine hIntχ.mono' hv_meas ?_
    filter_upwards [hvχ] with ω hω
    rw [Real.norm_eq_abs, hω]
  have hInt_max_v : Integrable (fun ω => max 0 (v ω)) P.μ :=
    (integrable_const 0).sup hIntv
  have hInt_min_v : Integrable (fun ω => min 0 (v ω)) P.μ :=
    (integrable_const 0).inf hIntv
  have hInt_max_neg_v : Integrable (fun ω => max 0 (-v ω)) P.μ :=
    (integrable_const 0).sup hIntv.neg
  -- Helper: measure-preserving invariance of integrals
  have hInt_comp : ∀ (k : ℕ) {f : P.Ω → ℝ}, Integrable f P.μ →
      (∫ ω, f (P.shift^[k] ω) ∂P.μ) = ∫ ω, f ω ∂P.μ := by
    intro k f hf
    have hmp := P.shift_mp.iterate k
    have hae : AEStronglyMeasurable f (Measure.map (P.shift^[k]) P.μ) := by
      rw [hmp.map_eq]
      exact hf.aestronglyMeasurable
    simpa only [hmp.map_eq] using (integral_map hmp.measurable.aemeasurable hae).symm
  -- Running minimum `mseq N ω = min_{0 ≤ j ≤ N} H ω j` and truncated positive width `wseq k ω`
  let mseq (N : ℕ) (ω : P.Ω) : ℝ :=
    (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one (fun j => H ω (j : ℤ))
  let wseq (k : ℕ) (ω : P.Ω) : ℝ :=
    max 0 ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      (fun i => H ω ((i + 1 : ℕ) : ℤ)))
  have hInt_mseq : ∀ N : ℕ, Integrable (mseq N) P.μ := by
    intro N
    induction N with
    | zero =>
      have : mseq 0 = fun _ => 0 := by
        ext ω
        simp [mseq, hH0 ω]
      rw [this]
      exact integrable_const 0
    | succ N ih =>
      have heq : mseq (N + 1) = fun ω => min (mseq N ω) (H ω ((N + 1 : ℕ) : ℤ)) := by
        ext ω
        exact finset_range_inf'_succ (fun j : ℕ => H ω (j : ℤ)) N
      rw [heq]
      exact ih.inf (hIntHn (N + 1))
  have hInt_wseq : ∀ k : ℕ, Integrable (wseq k) P.μ := by
    intro k
    have hInt_inf : Integrable
        (fun ω => (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
          (fun i => H ω ((i + 1 : ℕ) : ℤ))) P.μ := by
      induction k with
      | zero =>
        have : (fun ω => (Finset.range 1).inf' Finset.nonempty_range_add_one
            (fun i => H ω ((i + 1 : ℕ) : ℤ))) = fun ω => H ω 1 := by
          ext ω; simp
        rw [this]
        exact hIntH1
      | succ k ih =>
        have heq : (fun ω => (Finset.range (k + 2)).inf' Finset.nonempty_range_add_one
            (fun i => H ω ((i + 1 : ℕ) : ℤ))) =
            fun ω => min ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
              (fun i => H ω ((i + 1 : ℕ) : ℤ))) (H ω ((k + 2 : ℕ) : ℤ)) := by
          ext ω
          exact finset_range_inf'_succ (fun i : ℕ => H ω ((i + 1 : ℕ) : ℤ)) k
        rw [heq]
        exact ih.inf (hIntHn (k + 2))
    exact (integrable_const 0).sup hInt_inf
  -- Pointwise identity `wseq k ω = H ω 1 + mseq k (P.shift ω) - mseq (k + 1) ω`
  have hwseq_id : ∀ (k : ℕ) (ω : P.Ω),
      wseq k ω = H ω 1 + mseq k (P.shift ω) - mseq (k + 1) ω := by
    intro k ω
    let a := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      (fun i : ℕ => H ω ((i + 1 : ℕ) : ℤ))
    have hm_succ : mseq (k + 1) ω = min 0 a := by
      apply le_antisymm
      · refine le_min ?_ ?_
        · have h0 : 0 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
          exact (Finset.inf'_le (fun j : ℕ => H ω (j : ℤ)) h0).trans (hH0 ω).le
        · refine Finset.le_inf' _ _ fun i hi => ?_
          have hi' : i + 1 ∈ Finset.range (k + 2) := by
            simp only [Finset.mem_range] at hi ⊢; omega
          exact Finset.inf'_le (fun j : ℕ => H ω (j : ℤ)) hi'
      · refine Finset.le_inf' _ _ fun j hj => ?_
        cases j with
        | zero => rw [Int.ofNat_zero, hH0 ω]; exact min_le_left _ _
        | succ i =>
          have hi : i ∈ Finset.range (k + 1) := by
            simp only [Finset.mem_range] at hj ⊢; omega
          exact (min_le_right 0 a).trans (Finset.inf'_le (fun i : ℕ => H ω ((i + 1 : ℕ) : ℤ)) hi)
    have ha_eq : a = H ω 1 + mseq k (P.shift ω) := by
      have hshift_eq : ∀ i : ℕ, H ω ((i + 1 : ℕ) : ℤ) = H ω 1 + H (P.shift ω) (i : ℤ) := by
        intro i
        have h := hHcoc ω 1 (i : ℤ)
        simp only [Function.iterate_one, Nat.cast_one] at h
        have hidx : (i : ℤ) + (1 : ℤ) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hidx] at h
        linarith
      apply le_antisymm
      · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf'
          (s := Finset.range (k + 1)) Finset.nonempty_range_add_one
          (fun i : ℕ => H (P.shift ω) (i : ℤ))
        have hle := Finset.inf'_le (fun i : ℕ => H ω ((i + 1 : ℕ) : ℤ)) hi₀
        change a ≤ H ω ((i₀ + 1 : ℕ) : ℤ) at hle
        change mseq k (P.shift ω) = H (P.shift ω) (i₀ : ℤ) at hmin
        linarith [hshift_eq i₀]
      · refine Finset.le_inf' _ _ fun i hi => ?_
        have hle := Finset.inf'_le (fun j : ℕ => H (P.shift ω) (j : ℤ)) hi
        change mseq k (P.shift ω) ≤ H (P.shift ω) (i : ℤ) at hle
        linarith [hshift_eq i]
    have hmax_min : max 0 a + min 0 a = a := by
      rcases le_total 0 a with ha | ha
      · rw [max_eq_right ha, min_eq_left ha, add_zero]
      · rw [max_eq_left ha, min_eq_right ha, zero_add]
    change max 0 a = H ω 1 + mseq k (P.shift ω) - mseq (k + 1) ω
    rw [hm_succ, ← ha_eq]
    linarith
  -- Step 1: Forward width identity `∫ Wp dμ = ∫ max 0 v dμ`
  have hWp_eq : (∫ ω, Wp ω ∂P.μ) = ∫ ω, max 0 (v ω) ∂P.μ := by
    have hwseq_int_eq : ∀ k : ℕ,
        (∫ ω, wseq k ω ∂P.μ) =
          (∫ ω, H ω 1 ∂P.μ) + (∫ ω, mseq k ω ∂P.μ) - (∫ ω, mseq (k + 1) ω ∂P.μ) := by
      intro k
      have heq : ∀ ω, wseq k ω = H ω 1 + mseq k (P.shift ω) - mseq (k + 1) ω := hwseq_id k
      have hInt_mk_shift : Integrable (fun ω => mseq k (P.shift ω)) P.μ :=
        P.shift_mp.integrable_comp_of_integrable (hInt_mseq k)
      have hsub := integral_sub (hIntH1.add hInt_mk_shift) (hInt_mseq (k + 1))
      have hadd := integral_add hIntH1 hInt_mk_shift
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      simp_rw [heq]
      rw [hsub, hadd]
      have hshift_int := hInt_comp 1 (hInt_mseq k)
      simp only [Function.iterate_one] at hshift_int
      rw [hshift_int]
    -- Telescoping sum over `0 ≤ k < K`
    have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K, ∫ ω, wseq k ω ∂P.μ =
        (K : ℝ) * (∫ ω, H ω 1 ∂P.μ) + (∫ ω, mseq 0 ω ∂P.μ) - (∫ ω, mseq K ω ∂P.μ) := by
      intro K
      induction K with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hwseq_int_eq n]
        push_cast
        ring
    have hcesaro_id : ∀ K : ℕ, 1 ≤ K →
        (∑ k ∈ Finset.range K, ∫ ω, wseq k ω ∂P.μ) / (K : ℝ) =
          (∫ ω, H ω 1 ∂P.μ) - (∫ ω, mseq K ω / (K : ℝ) ∂P.μ) := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hm0 : (∫ ω, mseq 0 ω ∂P.μ) = 0 := by
        have : mseq 0 = fun _ => 0 := by ext ω; simp [mseq, hH0 ω]
        rw [this, integral_zero]
      rw [htel K, hm0, add_zero, sub_div, mul_div_cancel_left₀ _ hKpos.ne', integral_div]
    -- LHS of `hcesaro_id` converges to `∫ Wp dμ`
    have hwseq_lim : Tendsto (fun k : ℕ => ∫ ω, wseq k ω ∂P.μ) atTop (𝓝 (∫ ω, Wp ω ∂P.μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => max 0 (H ω 1))
        (fun k => (hInt_wseq k).aestronglyMeasurable)
        ((integrable_const 0).sup hIntH1)
        (fun k => Eventually.of_forall fun ω => by
          have hnn : 0 ≤ wseq k ω := le_max_left _ _
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          refine max_le_max_left 0 ?_
          have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
          have hle := Finset.inf'_le (fun i : ℕ => H ω ((i + 1 : ℕ) : ℤ)) h0
          exact hle)
        (Eventually.of_forall fun ω => ?_)
      have h := tendsto_max_zero_finset_inf (f := fun i : ℕ => H ω ((i + 1 : ℕ) : ℤ))
      convert h using 3
      push_cast; rfl
    have hLHS := tendsto_cesaro_mean hwseq_lim
    -- RHS of `hcesaro_id` converges to `∫ v - ∫ min 0 v = ∫ max 0 v`
    have hm_dom : ∀ K : ℕ, 1 ≤ K → ∀ ω : P.Ω,
        |mseq K ω / (K : ℝ)| ≤ (∑ j ∈ Finset.range K, |H (P.shift^[j] ω) 1|) / (K : ℝ) := by
      intro K hK ω
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      rw [abs_div, abs_of_pos hKpos]
      apply div_le_div_of_nonneg_right _ hKpos.le
      have hm0 : mseq K ω ≤ 0 := by
        have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K)
        exact (Finset.inf'_le (fun j : ℕ => H ω (j : ℤ)) h0).trans (hH0 ω).le
      rw [abs_of_nonpos hm0, neg_le]
      refine Finset.le_inf' _ _ fun j hj => ?_
      rw [hH_birkhoff j ω]
      have hjK : Finset.range j ⊆ Finset.range K :=
        Finset.range_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      calc - ∑ i ∈ Finset.range K, |H (P.shift^[i] ω) 1|
          ≤ - ∑ i ∈ Finset.range j, |H (P.shift^[i] ω) 1| :=
            neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg hjK fun _ _ _ => abs_nonneg _)
        _ ≤ - |∑ i ∈ Finset.range j, H (P.shift^[i] ω) 1| :=
            neg_le_neg (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i ∈ Finset.range j, H (P.shift^[i] ω) 1 := neg_abs_le _
    have hm_lim : Tendsto (fun K : ℕ => ∫ ω, mseq K ω / (K : ℝ) ∂P.μ) atTop
        (𝓝 (∫ ω, min 0 (v ω) ∂P.μ)) := by
      refine tendsto_integral_of_birkhoff_dom P.shift_mp (fun _ => abs_nonneg _) hIntH1.norm
        (fun K _ => ((hInt_mseq K).div_const _).aestronglyMeasurable)
        hInt_min_v hm_dom ?_
      filter_upwards [hTendsto] with ω hω
      exact tendsto_running_min_div (hH0 ω) hω.1
    have hRHS : Tendsto
        (fun K : ℕ => (∫ ω, H ω 1 ∂P.μ) - (∫ ω, mseq K ω / (K : ℝ) ∂P.μ))
        atTop (𝓝 (∫ ω, max 0 (v ω) ∂P.μ)) := by
      have hsub := (tendsto_const_nhds (x := ∫ ω, H ω 1 ∂P.μ)).sub hm_lim
      have htarget : (∫ ω, H ω 1 ∂P.μ) - (∫ ω, min 0 (v ω) ∂P.μ) = ∫ ω, max 0 (v ω) ∂P.μ := by
        rw [hMeanEq, ← integral_sub hIntv hInt_min_v]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        change v ω - min 0 (v ω) = max 0 (v ω)
        rcases le_total 0 (v ω) with hv | hv
        · rw [min_eq_left hv, max_eq_right hv, sub_zero]
        · rw [min_eq_right hv, max_eq_left hv, sub_self]
      rwa [htarget] at hsub
    have hRHS' : Tendsto
        (fun K : ℕ => (∑ k ∈ Finset.range K, ∫ ω, wseq k ω ∂P.μ) / (K : ℝ))
        atTop (𝓝 (∫ ω, max 0 (v ω) ∂P.μ)) := by
      refine hRHS.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      exact (hcesaro_id K hK).symm
    exact tendsto_nhds_unique hLHS hRHS'
  -- Step 2: Backward width identity `∫ Wm dμ = ∫ max 0 (-v) dμ`
  have hWm_eq : (∫ ω, Wm ω ∂P.μ) = ∫ ω, max 0 (-v ω) ∂P.μ := by
    let Sseq (N : ℕ) (ω : P.Ω) : ℝ :=
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => -H ω (j : ℤ))
    let useq (k : ℕ) (ω : P.Ω) : ℝ :=
      max 0 (-H ω ((k + 1 : ℕ) : ℤ) - Sseq k ω)
    have hInt_Sseq : ∀ N : ℕ, Integrable (Sseq N) P.μ := by
      intro N
      induction N with
      | zero =>
        have : Sseq 0 = fun _ => 0 := by ext ω; simp [Sseq, hH0 ω]
        rw [this]; exact integrable_const 0
      | succ N ih =>
        have heq : Sseq (N + 1) = fun ω => max (Sseq N ω) (-H ω ((N + 1 : ℕ) : ℤ)) := by
          ext ω
          exact finset_range_sup'_succ (fun j : ℕ => -H ω (j : ℤ)) N
        rw [heq]
        exact ih.sup (hIntHn (N + 1)).neg
    have huseq_step : ∀ (k : ℕ) (ω : P.Ω), useq k ω = Sseq (k + 1) ω - Sseq k ω := by
      intro k ω
      have hS_succ : Sseq (k + 1) ω = max (Sseq k ω) (-H ω ((k + 1 : ℕ) : ℤ)) :=
        finset_range_sup'_succ (fun j : ℕ => -H ω (j : ℤ)) k
      rw [hS_succ]
      dsimp only [useq]
      rcases le_total (Sseq k ω) (-H ω ((k + 1 : ℕ) : ℤ)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (by linarith)]
      · rw [max_eq_left hle, max_eq_left (by linarith), sub_self]
    have huseq_sum : ∀ (K : ℕ) (ω : P.Ω),
        ∑ k ∈ Finset.range K, useq k ω = Sseq K ω := by
      intro K ω
      induction K with
      | zero => simp [Sseq, hH0 ω]
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, huseq_step K ω]
        ring
    -- Pointwise domination `Wm (T^{k+1} ω) ≤ useq k ω`
    have hWm_le_useq : ∀ (k : ℕ) (ω : P.Ω), Wm (P.shift^[k + 1] ω) ≤ useq k ω := by
      intro k ω
      dsimp only [Wm, useq]
      by_cases hB : BddBelow (Set.range fun i : ℕ => H (P.shift^[k + 1] ω) (-(i + 1 : ℤ)))
      · refine max_le_max_left 0 ?_
        have hS_eq : -H ω ((k + 1 : ℕ) : ℤ) - Sseq k ω =
            (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
              (fun j : ℕ => H ω (j : ℤ) - H ω ((k + 1 : ℕ) : ℤ)) := by
          apply le_antisymm
          · refine Finset.le_inf' _ _ fun j hj => ?_
            have := Finset.le_sup' (fun j : ℕ => -H ω (j : ℤ)) hj
            change -H ω (j : ℤ) ≤ Sseq k ω at this
            linarith
          · obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup'
              (s := Finset.range (k + 1)) Finset.nonempty_range_add_one
              (fun j : ℕ => -H ω (j : ℤ))
            have hinf := Finset.inf'_le (fun j : ℕ => H ω (j : ℤ) - H ω ((k + 1 : ℕ) : ℤ)) hj₀
            change Sseq k ω = -H ω (j₀ : ℤ) at hsup
            linarith
        rw [hS_eq]
        refine Finset.le_inf' _ _ fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        let i : ℕ := k - j
        have hcoc := hHcoc ω (k + 1) (-(i + 1 : ℤ))
        have hidx : -(i + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (j : ℤ) := by omega
        rw [hidx] at hcoc
        rw [← hcoc]
        exact ciInf_le hB i
      · have hsInf : (⨅ i : ℕ, H (P.shift^[k + 1] ω) (-(i + 1 : ℤ))) = 0 := by
          change sInf (Set.range _) = 0
          exact Real.sInf_of_not_bddBelow hB
        rw [hsInf, max_self]
        exact le_max_left 0 _
    -- Integrability and domination of `Sseq K / K` and residual `dseq K`
    have hInt_useq : ∀ k : ℕ, Integrable (useq k) P.μ := by
      intro k
      have : useq k = fun ω => Sseq (k + 1) ω - Sseq k ω := funext (huseq_step k)
      rw [this]
      exact (hInt_Sseq (k + 1)).sub (hInt_Sseq k)
    have hS_nonneg : ∀ (K : ℕ) (ω : P.Ω), 0 ≤ Sseq K ω := by
      intro K ω
      have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K)
      have hle := Finset.le_sup' (fun j : ℕ => -H ω (j : ℤ)) h0
      simpa [hH0 ω] using hle
    have hS_dom : ∀ K : ℕ, 1 ≤ K → ∀ ω : P.Ω,
        |Sseq K ω / (K : ℝ)| ≤ (∑ j ∈ Finset.range K, |H (P.shift^[j] ω) 1|) / (K : ℝ) := by
      intro K hK ω
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      rw [abs_div, abs_of_pos hKpos, abs_of_nonneg (hS_nonneg K ω)]
      apply div_le_div_of_nonneg_right _ hKpos.le
      refine Finset.sup'_le _ _ fun j hj => ?_
      rw [hH_birkhoff j ω]
      have hjK : Finset.range j ⊆ Finset.range K :=
        Finset.range_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      calc - ∑ i ∈ Finset.range j, H (P.shift^[i] ω) 1
          ≤ |∑ i ∈ Finset.range j, H (P.shift^[i] ω) 1| := neg_le_abs _
        _ ≤ ∑ i ∈ Finset.range j, |H (P.shift^[i] ω) 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range K, |H (P.shift^[i] ω) 1| :=
            Finset.sum_le_sum_of_subset_of_nonneg hjK fun _ _ _ => abs_nonneg _
    have hS_lim : Tendsto (fun K : ℕ => ∫ ω, Sseq K ω / (K : ℝ) ∂P.μ) atTop
        (𝓝 (∫ ω, max 0 (-v ω) ∂P.μ)) := by
      refine tendsto_integral_of_birkhoff_dom P.shift_mp (fun _ => abs_nonneg _) hIntH1.norm
        (fun K _ => ((hInt_Sseq K).div_const _).aestronglyMeasurable)
        hInt_max_neg_v hS_dom ?_
      filter_upwards [hTendsto] with ω hω
      exact tendsto_running_max_neg_div (hH0 ω) hω.1
    let dseq (K : ℕ) (ω : P.Ω) : ℝ :=
      (∑ k ∈ Finset.range K, (useq k ω - Wm (P.shift^[k + 1] ω))) / (K : ℝ)
    have hInt_dseq : ∀ K : ℕ, Integrable (dseq K) P.μ := by
      intro K
      refine (integrable_finsetSum _ fun k _ => ?_).div_const _
      exact (hInt_useq k).sub ((P.shift_mp.iterate (k + 1)).integrable_comp_of_integrable hIntWm)
    have hd_nonneg : ∀ (K : ℕ) (ω : P.Ω), 0 ≤ dseq K ω := by
      intro K ω
      refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (Nat.cast_nonneg K)
      linarith [hWm_le_useq k ω]
    have hd_le_S : ∀ (K : ℕ) (ω : P.Ω), dseq K ω ≤ Sseq K ω / (K : ℝ) := by
      intro K ω
      rw [← huseq_sum K ω]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg K)
      have hWnn : 0 ≤ Wm (P.shift^[k + 1] ω) := le_max_left 0 _
      linarith
    have hd_dom : ∀ K : ℕ, 1 ≤ K → ∀ ω : P.Ω,
        |dseq K ω| ≤ (∑ j ∈ Finset.range K, |H (P.shift^[j] ω) 1|) / (K : ℝ) := by
      intro K hK ω
      rw [abs_of_nonneg (hd_nonneg K ω)]
      exact (hd_le_S K ω).trans ((le_abs_self _).trans (hS_dom K hK ω))
    -- Pointwise a.e. convergence `dseq K ω → 0`
    have hd_ae_zero : ∀ᵐ ω ∂P.μ, Tendsto (fun K : ℕ => dseq K ω) atTop (𝓝 0) := by
      filter_upwards [hTendsto] with ω hω
      have hSlim_ω := tendsto_running_max_neg_div (hH0 ω) hω.1
      rcases le_or_gt 0 (v ω) with hv0 | hvneg
      · have hmax0 : max 0 (-v ω) = 0 := max_eq_left (by linarith)
        rw [hmax0] at hSlim_ω
        exact squeeze_zero (fun K => hd_nonneg K ω) (fun K => hd_le_S K ω) hSlim_ω
      · -- Case `v ω < 0`: `H ω (-n) → +∞` and `Sseq k ω → +∞`, so eventually `useq k ω = Wm (T^{k+1} ω)`
        have hback := hω.2
        have hv_half : v ω < v ω / 2 := by linarith
        have hev_neg : ∀ᶠ n : ℕ in atTop, H ω (-(n : ℤ)) / (-(n : ℝ)) < v ω / 2 :=
          hback.eventually (gt_mem_nhds hv_half)
        obtain ⟨N_neg, hN_neg⟩ := eventually_atTop.mp hev_neg
        let N₁ := max N_neg 1
        let C_ω : ℝ := ∑ m ∈ Finset.range N₁, |H ω (-((m + 1 : ℕ) : ℤ))|
        have hC_lower : ∀ m : ℕ, -C_ω ≤ H ω (-((m + 1 : ℕ) : ℤ)) := by
          intro m
          by_cases hm : m < N₁
          · have hle : |H ω (-((m + 1 : ℕ) : ℤ))| ≤ C_ω :=
              Finset.single_le_sum (f := fun n => |H ω (-((n + 1 : ℕ) : ℤ))|)
                (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hm)
            linarith [neg_abs_le (H ω (-((m + 1 : ℕ) : ℤ)))]
          · push Not at hm
            have hmN : N_neg ≤ m + 1 := le_trans (le_max_left _ _) (hm.trans (Nat.le_succ m))
            have hdiv := hN_neg (m + 1) hmN
            have hpos_denom : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hpos_val : 0 < H ω (-((m + 1 : ℕ) : ℤ)) := by
              rw [div_neg] at hdiv
              by_contra hnp
              have hnonpos : H ω (-((m + 1 : ℕ) : ℤ)) / ((m + 1 : ℕ) : ℝ) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) hpos_denom.le
              linarith
            have hCnn : 0 ≤ C_ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
        -- Eventually `C_ω ≤ Sseq k ω` since `Sseq k ω / k → -v ω > 0`
        have hα_pos : 0 < -v ω := by linarith
        have hmax_pos : max 0 (-v ω) = -v ω := max_eq_right hα_pos.le
        rw [hmax_pos] at hSlim_ω
        have hev_S : ∀ᶠ k : ℕ in atTop, (-v ω) / 2 < Sseq k ω / (k : ℝ) :=
          hSlim_ω.eventually (lt_mem_nhds (by linarith))
        obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hev_S
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 * C_ω / (-v ω))
        let k₀ := max (max k₁ 1) k₂
        have heq_after : ∀ k : ℕ, k₀ ≤ k → useq k ω = Wm (P.shift^[k + 1] ω) := by
          intro k hk
          have hkk₁ : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hk)
          have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hk)
          have hkk₂ : 2 * C_ω / (-v ω) < (k : ℝ) :=
            lt_of_lt_of_le hk₂ (by exact_mod_cast (le_max_right _ _ |>.trans hk))
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
          have hCS : C_ω ≤ Sseq k ω := by
            have h1 := (lt_div_iff₀ hkpos).mp (hk₁ k hkk₁)
            have h2 := (div_lt_iff₀ hα_pos).mp hkk₂
            nlinarith
          let Lk : ℝ := -H ω ((k + 1 : ℕ) : ℤ) - Sseq k ω
          let f : ℕ → ℝ := fun i => H (P.shift^[k + 1] ω) (-(i + 1 : ℤ))
          have hLk_le : ∀ i : ℕ, Lk ≤ f i := by
            intro i
            by_cases hik : i ≤ k
            · let j : ℕ := k - i
              have hj : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
              have hcoc := hHcoc ω (k + 1) (-(i + 1 : ℤ))
              have hidx : -(i + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (j : ℤ) := by omega
              rw [hidx] at hcoc
              have hSj : -H ω (j : ℤ) ≤ Sseq k ω :=
                Finset.le_sup' (fun j : ℕ => -H ω (j : ℤ)) hj
              dsimp only [f, Lk]
              linarith
            · push Not at hik
              let m : ℕ := i - k - 1
              have hcoc := hHcoc ω (k + 1) (-(i + 1 : ℤ))
              have hidx : -(i + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
              rw [hidx] at hcoc
              have hm_low := hC_lower m
              dsimp only [f, Lk]
              linarith
          have hBdd : BddBelow (Set.range f) := by
            refine ⟨Lk, ?_⟩
            rintro _ ⟨i, rfl⟩
            exact hLk_le i
          have hinf_ge : Lk ≤ ⨅ i : ℕ, f i := le_ciInf hLk_le
          obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup'
            (s := Finset.range (k + 1)) Finset.nonempty_range_add_one
            (fun j : ℕ => -H ω (j : ℤ))
          have hj₀k : j₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀)
          let i₀ : ℕ := k - j₀
          have hfi₀ : f i₀ = Lk := by
            have hcoc := hHcoc ω (k + 1) (-(i₀ + 1 : ℤ))
            have hidx : -(i₀ + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (j₀ : ℤ) := by omega
            rw [hidx] at hcoc
            change Sseq k ω = -H ω (j₀ : ℤ) at hsup
            dsimp only [f, Lk]
            linarith
          have hinf_le : ⨅ i : ℕ, f i ≤ Lk := (ciInf_le hBdd i₀).trans hfi₀.le
          have hinf_eq : (⨅ i : ℕ, f i) = Lk := le_antisymm hinf_le hinf_ge
          dsimp only [useq, Wm]
          change max 0 Lk = max 0 (⨅ i : ℕ, f i)
          rw [hinf_eq]
        -- Therefore `∑_{k < K} (useq k ω - Wm (T^{k+1} ω))` is eventually constant `C₀`
        let C₀ : ℝ := ∑ k ∈ Finset.range k₀, (useq k ω - Wm (P.shift^[k + 1] ω))
        have hconst_div : Tendsto (fun K : ℕ => C₀ / (K : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine hconst_div.congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with K hK
        dsimp only [dseq]
        congr 1
        have hsplit : Finset.range K = Finset.range k₀ ∪ Finset.Ico k₀ K := by
          ext x
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range k₀) (Finset.Ico k₀ K) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have htail_zero : ∑ k ∈ Finset.Ico k₀ K, (useq k ω - Wm (P.shift^[k + 1] ω)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [heq_after k (Finset.mem_Ico.mp hk).1, sub_self]
        rw [htail_zero, add_zero]
    have hd_int_lim : Tendsto (fun K : ℕ => ∫ ω, dseq K ω ∂P.μ) atTop (𝓝 0) := by
      have h := tendsto_integral_of_birkhoff_dom P.shift_mp (fun _ => abs_nonneg _) hIntH1.norm
        (fun K _ => (hInt_dseq K).aestronglyMeasurable)
        (integrable_const (0 : ℝ)) hd_dom hd_ae_zero
      simpa only [integral_zero] using h
    have hd_int_id : ∀ K : ℕ, 1 ≤ K →
        (∫ ω, dseq K ω ∂P.μ) = (∫ ω, Sseq K ω / (K : ℝ) ∂P.μ) - (∫ ω, Wm ω ∂P.μ) := by
      intro K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      dsimp only [dseq]
      have hsum_int_eq := integral_finsetSum (Finset.range K) (μ := P.μ)
        (f := fun k ω => useq k ω - Wm (P.shift^[k + 1] ω))
        (fun k _ => (hInt_useq k).sub
          ((P.shift_mp.iterate (k + 1)).integrable_comp_of_integrable hIntWm))
      rw [integral_div, hsum_int_eq]
      have hterm_eq : ∀ k ∈ Finset.range K,
          (∫ ω, (useq k ω - Wm (P.shift^[k + 1] ω)) ∂P.μ) =
            (∫ ω, useq k ω ∂P.μ) - (∫ ω, Wm ω ∂P.μ) := by
        intro k _
        have hsub := integral_sub (hInt_useq k)
          ((P.shift_mp.iterate (k + 1)).integrable_comp_of_integrable hIntWm)
        dsimp only [Function.comp_apply] at hsub
        rw [hsub, hInt_comp (k + 1) hIntWm]
      have hsum_u_int := integral_finsetSum (Finset.range K) (μ := P.μ)
        (f := fun k ω => useq k ω) (fun k _ => hInt_useq k)
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, ← hsum_u_int]
      simp_rw [huseq_sum K]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hKpos.ne', integral_div]
    have hd_int_lim2 : Tendsto (fun K : ℕ => ∫ ω, dseq K ω ∂P.μ) atTop
        (𝓝 ((∫ ω, max 0 (-v ω) ∂P.μ) - (∫ ω, Wm ω ∂P.μ))) := by
      refine (hS_lim.sub tendsto_const_nhds).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      exact (hd_int_id K hK).symm
    have hdiff_zero := tendsto_nhds_unique hd_int_lim2 hd_int_lim
    linarith
  -- Step 3: Total crossing mass `∫ Wp dμ + ∫ Wm dμ = ∫ χ dμ`
  have hTotal_eq : (∫ ω, Wp ω ∂P.μ) + (∫ ω, Wm ω ∂P.μ) = ∫ ω, χ ω ∂P.μ := by
    rw [hWp_eq, hWm_eq, ← integral_add hInt_max_v hInt_max_neg_v]
    refine integral_congr_ae ?_
    filter_upwards [hvχ] with ω hω
    rw [← hω]
    rcases le_total 0 (v ω) with hv | hv
    · rw [max_eq_right hv, max_eq_left (by linarith), add_zero, abs_of_nonneg hv]
    · rw [max_eq_left hv, max_eq_right (by linarith), zero_add, abs_of_nonpos hv]
  exact ⟨hWp_eq, hWm_eq, hTotal_eq⟩

end SmallParameterStandardMap.Excursions
