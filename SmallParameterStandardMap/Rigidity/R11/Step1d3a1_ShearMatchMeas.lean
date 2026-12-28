module

public import SmallParameterStandardMap.Rigidity.R11.Step1d2_StableShiftMeasurable
public import SmallParameterStandardMap.Rigidity.R24.Step3a_ApproxDerivMeas
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3a1): Borel-Measurable Analytic Shear Match Predicate

Implements the measurable analytic-germ test of `R11` L41:
1. `orthShear`, `orthShearDiff`: jointly measurable orthogonal shear `(E(t) · Y(t)) / ‖Y(t)‖²`.
2. `shearTaylorPrefix`, `shearTaylorCoeff`, `shearSeriesVal`, `HasAnalyticShearMatch`:
   structural-recursion dyadic-median Taylor coefficients and Borel measurability
   (`measurableSet_hasAnalyticShearMatch`).
3. Equivalence with scalar `AnalyticAt ℝ β 0`: `hasAnalyticShearMatch_of_ae_eq_analyticAt` and
   `analyticAt_of_hasAnalyticShearMatch`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. Orthogonal shear profile and Borel-measurable analytic match predicate -/

/-- Orthogonal shear `(E_t · Y_t) / ‖Y_t‖²` along the canonical stable curve of `c : CrossingCode`. -/
def orthShear (γ : ℝ) (c : CrossingCode) (t : ℝ) : ℝ :=
  let s := stableShiftRaw γ t c
  (s.2.2.2.2.2.1.1 * s.2.2.2.2.2.2.1 + s.2.2.2.2.2.1.2 * s.2.2.2.2.2.2.2) /
    normSq2 s.2.2.2.2.2.2

/-- Difference of orthogonal shear profiles on a pair of crossing codes. -/
def orthShearDiff (γ : ℝ) (p : CrossingCode × CrossingCode) (t : ℝ) : ℝ :=
  orthShear γ p.2 t - orthShear γ p.1 t

/-- Structural-recursion prefix of dyadic-median Taylor coefficients of `orthShearDiff γ p` at `0`. -/
def shearTaylorPrefix (γ : ℝ) (p : CrossingCode × CrossingCode) : (n : ℕ) → (Fin (n + 1) → ℝ)
  | 0 => fun _ => orthShearDiff γ p 0
  | n + 1 =>
    let prev := shearTaylorPrefix γ p n
    let next := approxLimitCand (fun t =>
      (orthShearDiff γ p t - ∑ j : Fin (n + 1), prev j * t ^ j.val) / t ^ (n + 1)) 0
    Fin.snoc prev next

/-- `k`-th extracted Taylor coefficient of `orthShearDiff γ p` at `0`. -/
def shearTaylorCoeff (γ : ℝ) (k : ℕ) (p : CrossingCode × CrossingCode) : ℝ :=
  shearTaylorPrefix γ p k (Fin.last k)

lemma shearTaylorPrefix_eq_coeff (γ : ℝ) (p : CrossingCode × CrossingCode) :
    ∀ (n : ℕ) (j : Fin (n + 1)), shearTaylorPrefix γ p n j = shearTaylorCoeff γ j.val p := by
  intro n
  induction n with
  | zero =>
    intro j
    have hj : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj; rfl
  | succ n ih =>
    intro j
    refine Fin.lastCases ?_ ?_ j
    · rfl
    · intro i
      simp only [shearTaylorPrefix, Fin.snoc_castSucc]
      exact ih i

lemma shearTaylorCoeff_zero (γ : ℝ) (p : CrossingCode × CrossingCode) :
    shearTaylorCoeff γ 0 p = orthShearDiff γ p 0 := rfl

lemma shearTaylorCoeff_succ (γ : ℝ) (n : ℕ) (p : CrossingCode × CrossingCode) :
    shearTaylorCoeff γ (n + 1) p =
      approxLimitCand (fun t =>
        (orthShearDiff γ p t - ∑ j ∈ Finset.range (n + 1), shearTaylorCoeff γ j p * t ^ j) /
          t ^ (n + 1)) 0 := by
  change shearTaylorPrefix γ p (n + 1) (Fin.last (n + 1)) = _
  simp only [shearTaylorPrefix, Fin.snoc_last]
  congr 1; funext t; congr 1; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => shearTaylorCoeff γ j p * t ^ j) (n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shearTaylorPrefix_eq_coeff]

/-- Power series sum reconstructed via `limMetric` for joint measurability. -/
def shearSeriesVal (γ : ℝ) (p : CrossingCode × CrossingCode) (t : ℝ) : ℝ :=
  limMetric (fun K : ℕ => ∑ k ∈ Finset.range K, shearTaylorCoeff γ k p * t ^ k)

/-- Borel-measurable predicate asserting `orthShearDiff γ p` agrees at `0` and a.e. on `(-1/N, 1/N)`
with its convergent real-analytic Taylor series. -/
def HasAnalyticShearMatch (γ : ℝ) (p : CrossingCode × CrossingCode) : Prop :=
  ∃ M R N : ℕ, 0 < R ∧ 0 < N ∧ (2 * (R : ℝ) < (N : ℝ)) ∧
    (∀ k : ℕ, |shearTaylorCoeff γ k p| ≤ (M : ℝ) * (R : ℝ) ^ k) ∧
    ∫⁻ t in Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹),
      ENNReal.ofReal |orthShearDiff γ p t - shearSeriesVal γ p t| ∂volume = 0

lemma measurable_orthShear (γ : ℝ) : Measurable (Function.uncurry (orthShear γ)) := by
  have hraw := (measurable_stableShiftRaw γ).comp (measurable_swap (α := CrossingCode) (β := ℝ))
  have hc1 := measurable_snd.comp hraw
  have hc2 := measurable_snd.comp hc1
  have hc3 := measurable_snd.comp hc2
  have hc4 := measurable_snd.comp hc3
  have hvec := measurable_snd.comp hc4
  have hE := measurable_fst.comp hvec
  have hY := measurable_snd.comp hvec
  have hnum := (hE.fst.mul hY.fst).add (hE.snd.mul hY.snd)
  have hden := (hY.fst.pow_const 2).add (hY.snd.pow_const 2)
  have hdiv := hnum.div hden
  convert hdiv using 1
  funext ⟨c, t⟩; rfl

lemma measurable_orthShearDiff (γ : ℝ) : Measurable (Function.uncurry (orthShearDiff γ)) := by
  have hp1 : Measurable (fun x : (CrossingCode × CrossingCode) × ℝ => (x.1.1, x.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hp2 : Measurable (fun x : (CrossingCode × CrossingCode) × ℝ => (x.1.2, x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hres := ((measurable_orthShear γ).comp hp2).sub ((measurable_orthShear γ).comp hp1)
  convert hres using 1
  funext ⟨p, t⟩; rfl

lemma measurable_shearTaylorCoeff (γ : ℝ) (k : ℕ) : Measurable (shearTaylorCoeff γ k) := by
  refine Nat.strongRecOn k fun n ih => ?_
  cases n with
  | zero =>
    have h0 := (measurable_orthShearDiff γ).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    convert h0 using 1
    funext p; rfl
  | succ m =>
    have hsum : Measurable (fun x : (CrossingCode × CrossingCode) × ℝ =>
        ∑ j ∈ Finset.range (m + 1), shearTaylorCoeff γ j x.1 * x.2 ^ j) :=
      Finset.measurable_sum _ fun j hj =>
        ((ih j (Finset.mem_range.mp hj)).comp measurable_fst).mul (measurable_snd.pow_const j)
    have hquot : Measurable (Function.uncurry fun (p : CrossingCode × CrossingCode) (t : ℝ) =>
        (orthShearDiff γ p t - ∑ j ∈ Finset.range (m + 1), shearTaylorCoeff γ j p * t ^ j) /
          t ^ (m + 1)) :=
      ((measurable_orthShearDiff γ).sub hsum).div (measurable_snd.pow_const (m + 1))
    have hres := measurable_approxLimitCand hquot 0
    convert hres using 1
    funext p; exact shearTaylorCoeff_succ γ m p

lemma measurable_shearSeriesVal (γ : ℝ) : Measurable (Function.uncurry (shearSeriesVal γ)) := by
  refine measurable_limMetric fun K => ?_
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_shearTaylorCoeff γ k).comp measurable_fst).mul (measurable_snd.pow_const k)

lemma measurableSet_hasAnalyticShearMatch (γ : ℝ) :
    MeasurableSet { p : CrossingCode × CrossingCode | HasAnalyticShearMatch γ p } := by
  have heq : { p : CrossingCode × CrossingCode | HasAnalyticShearMatch γ p } =
      ⋃ M : ℕ, ⋃ R : ℕ, ⋃ N : ℕ, ⋃ (_ : 0 < R ∧ 0 < N ∧ (2 * (R : ℝ) < (N : ℝ))),
        (⋂ k : ℕ, { p : CrossingCode × CrossingCode | |shearTaylorCoeff γ k p| ≤ (M : ℝ) * (R : ℝ) ^ k }) ∩
        { p : CrossingCode × CrossingCode |
          ∫⁻ t in Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹),
            ENNReal.ofReal |orthShearDiff γ p t - shearSeriesVal γ p t| ∂volume = 0 } := by
    ext p
    simp only [mem_ofPred_eq, HasAnalyticShearMatch, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨M, R, N, hR, hN, hRN, hbd, hint⟩
      exact ⟨M, R, N, ⟨hR, hN, hRN⟩, hbd, hint⟩
    · rintro ⟨M, R, N, ⟨hR, hN, hRN⟩, hbd, hint⟩
      exact ⟨M, R, N, hR, hN, hRN, hbd, hint⟩
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun R => MeasurableSet.iUnion fun N =>
    MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun k =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_shearTaylorCoeff γ k)) measurable_const
  · have hf : Measurable (fun x : (CrossingCode × CrossingCode) × ℝ =>
        ENNReal.ofReal |orthShearDiff γ x.1 x.2 - shearSeriesVal γ x.1 x.2|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((measurable_orthShearDiff γ).sub (measurable_shearSeriesVal γ)))
    have hint_m : Measurable (fun p : CrossingCode × CrossingCode =>
        ∫⁻ t in Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹),
          ENNReal.ofReal |orthShearDiff γ p t - shearSeriesVal γ p t| ∂volume) :=
      hf.lintegral_prod_right' (ν := volume.restrict (Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹)))
    exact hint_m (measurableSet_singleton 0)

/-! ### 2. Scalar analytic germ ↔ `HasAnalyticShearMatch` -/

private lemma hasRelLenLimAt_of_ae_tendsto {f g : ℝ → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), f t = g t)
    (hg : Tendsto g (𝓝 0) (𝓝 L)) :
    HasRelLenLimAt f L 0 := by
  intro ε hε
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.tendsto_nhds_nhds.mp hg ε hε
  set r₀ : ℝ := min (r₁ / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (half_pos hδ)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (volume { t ∈ Icc ((0 : ℝ) - r) ((0 : ℝ) + r) | ε < |f t - L| }).toReal / (2 * r) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    have hr_r1 : r < r₁ := lt_of_lt_of_le hr.2 ((min_le_left _ _).trans (half_lt_self hr₁_pos).le)
    have hr_δ : r < δ := lt_of_lt_of_le hr.2 ((min_le_right _ _).trans (half_lt_self hδ).le)
    have hsub : { t ∈ Icc ((0 : ℝ) - r) ((0 : ℝ) + r) | ε < |f t - L| } ⊆
        { t : ℝ | f t ≠ g t } ∩ Ioo (-δ) δ := fun t ⟨ht_Icc, ht_gt⟩ => by
      have ht_abs : |t| ≤ r := abs_le.mpr ⟨by linarith [ht_Icc.1], by linarith [ht_Icc.2]⟩
      refine ⟨fun hEq => ?_, ⟨by linarith [(abs_le.mp ht_abs).1], by linarith [(abs_le.mp ht_abs).2]⟩⟩
      have hgt : |g t - L| < ε := by
        have hdist : dist t 0 < r₁ := by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt ht_abs hr_r1
        simpa [Real.dist_eq] using hr₁ hdist
      rw [hEq] at ht_gt; linarith
    have hnull : volume ({ t : ℝ | f t ≠ g t } ∩ Ioo (-δ) δ) = 0 := by
      have h1 : (volume.restrict (Ioo (-δ) δ)) { t | f t ≠ g t } = 0 := ae_iff.mp hfg
      rwa [Measure.restrict_apply' measurableSet_Ioo] at h1
    have h0 : volume { t ∈ Icc ((0 : ℝ) - r) ((0 : ℝ) + r) | ε < |f t - L| } = 0 :=
      measure_mono_null hsub hnull
    rw [h0]; simp
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

private lemma summable_power_series_of_bound {c : ℕ → ℝ} {M R : ℕ} {t : ℝ}
    (hR : 0 < R) (hbd : ∀ k, |c k| ≤ (M : ℝ) * (R : ℝ) ^ k) (ht : |t| < (2 * (R : ℝ))⁻¹) :
    Summable (fun k : ℕ => c k * t ^ k) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hRt_lt : (R : ℝ) * |t| < 1 / 2 := by
    have h1 := mul_lt_mul_of_pos_left ht hR_pos
    have h2 : (R : ℝ) * (2 * (R : ℝ))⁻¹ = 1 / 2 := by field_simp [hR_pos.ne']
    linarith
  refine Summable.of_norm_bounded (g := fun k : ℕ => (M : ℝ) * (1 / 2 : ℝ) ^ k)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (M : ℝ)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c k| * |t| ^ k ≤ ((M : ℝ) * (R : ℝ) ^ k) * |t| ^ k :=
        mul_le_mul_of_nonneg_right (hbd k) (pow_nonneg (abs_nonneg t) k)
    _ = (M : ℝ) * ((R : ℝ) * |t|) ^ k := by rw [mul_assoc, ← mul_pow]
    _ ≤ (M : ℝ) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hR_pos.le (abs_nonneg t)) hRt_lt.le k) (Nat.cast_nonneg M)

lemma hasAnalyticShearMatch_of_ae_eq_analyticAt {γ : ℝ} {p : CrossingCode × CrossingCode}
    {β : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hβ : AnalyticAt ℝ β 0)
    (h0 : orthShearDiff γ p 0 = β 0)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), orthShearDiff γ p t = β t) :
    HasAnalyticShearMatch γ p := by
  obtain ⟨ps, r_ball, hps⟩ := hβ
  have hr_pos : 0 < ps.radius := hps.radius_pos
  have hmin_pos : 0 < min r_ball ps.radius := lt_min hps.r_pos hr_pos
  obtain ⟨r0_enn, hr0_pos_e, hr0_lt⟩ := exists_between hmin_pos
  have hr0_ne_top : r0_enn ≠ ⊤ := ne_top_of_lt hr0_lt
  set r0 : ℝ≥0 := r0_enn.toNNReal
  have hr0_coe : (r0 : ℝ≥0∞) = r0_enn := ENNReal.coe_toNNReal hr0_ne_top
  have hr0_pos : (0 : ℝ≥0) < r0 := by
    rw [← ENNReal.coe_lt_coe, hr0_coe]; exact hr0_pos_e
  have hr0_lt_rad : (r0 : ℝ≥0∞) < ps.radius := by
    rw [hr0_coe]; exact lt_of_lt_of_le hr0_lt (min_le_right _ _)
  have hr0_lt_ball : (r0 : ℝ≥0∞) < r_ball := by
    rw [hr0_coe]; exact lt_of_lt_of_le hr0_lt (min_le_left _ _)
  obtain ⟨C, hC_pos, hC⟩ := ps.norm_le_div_pow_of_pos_of_lt_radius hr0_pos hr0_lt_rad
  let b : ℕ → ℝ := fun k => ps.coeff k
  have hb_norm : ∀ k : ℕ, |b k| ≤ C / (r0 : ℝ) ^ k := fun k => by
    have h1 : |b k| = ‖ps k (fun _ => (1 : ℝ))‖ := by rw [Real.norm_eq_abs]; rfl
    rw [h1]
    calc ‖ps k (fun _ => (1 : ℝ))‖ ≤ ‖ps k‖ * ∏ _i : Fin k, ‖(1 : ℝ)‖ := (ps k).le_opNorm _
      _ = ‖ps k‖ := by simp
      _ ≤ C / (r0 : ℝ) ^ k := hC k
  obtain ⟨M, hM⟩ := exists_nat_ge C
  obtain ⟨R, hR⟩ := exists_nat_ge (max ((r0 : ℝ)⁻¹) 1)
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ (R : ℝ) := (le_max_right _ _).trans hR
    exact Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one this)
  have hinv_le_R : (r0 : ℝ)⁻¹ ≤ (R : ℝ) := (le_max_left _ _).trans hR
  have hb_bd : ∀ k : ℕ, |b k| ≤ (M : ℝ) * (R : ℝ) ^ k := fun k => by
    calc |b k| ≤ C / (r0 : ℝ) ^ k := hb_norm k
      _ = C * ((r0 : ℝ)⁻¹) ^ k := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M : ℝ) * (R : ℝ) ^ k :=
          mul_le_mul hM (pow_le_pow_left₀ (by positivity) hinv_le_R k) (by positivity) (Nat.cast_nonneg M)
  have hβ_sum : ∀ t : ℝ, |t| < (r0 : ℝ) → HasSum (fun k : ℕ => b k * t ^ k) (β t) := fun t ht => by
    have hmem : t ∈ Metric.eball (0 : ℝ) r_ball := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hnn : (‖t‖₊ : ℝ≥0∞) < (r0 : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; simpa [Real.norm_eq_abs] using ht
      exact lt_trans hnn hr0_lt_ball
    have hhas := hps.hasSum hmem
    simp only [zero_add] at hhas
    refine hhas.congr_fun fun k => ?_
    have heq : ps k (fun _ : Fin k => t) = (∏ _i : Fin k, t) • ps k (fun _ : Fin k => (1 : ℝ)) := by
      have h := (ps k).map_smul_univ (fun _ : Fin k => t) (fun _ : Fin k => (1 : ℝ))
      simp only [smul_eq_mul, mul_one] at h
      exact h
    rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rfl
  have hcoeff_eq : ∀ k : ℕ, shearTaylorCoeff γ k p = b k := fun k => by
    refine Nat.strongRecOn k fun n ih => ?_
    cases n with
    | zero =>
      rw [shearTaylorCoeff_zero, h0]
      have hsum0 := hβ_sum 0 (by simp [NNReal.coe_pos.mpr hr0_pos])
      have hval : (∑' j : ℕ, b j * (0 : ℝ) ^ j) = b 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro j hj; simp [zero_pow hj]
      rw [← hsum0.tsum_eq, hval]
    | succ m =>
      rw [shearTaylorCoeff_succ]
      set δ' : ℝ := min δ ((2 * (R : ℝ))⁻¹)
      have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
      have hδ'_le_r0 : δ' < (r0 : ℝ) := by
        have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
        have h1 : (2 * (R : ℝ))⁻¹ < (R : ℝ)⁻¹ := by
          rw [inv_lt_inv₀ (by positivity) hR_pos']; linarith
        have h2 : (R : ℝ)⁻¹ ≤ (r0 : ℝ) := by
          rw [← inv_inv (r0 : ℝ)]; exact inv_anti₀ (by positivity) hinv_le_R
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le h1 h2)
      let g : ℝ → ℝ := fun t => ∑' j : ℕ, b (m + 1 + j) * t ^ j
      have hg_tendsto : Tendsto g (𝓝 0) (𝓝 (b (m + 1))) := by
        have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
        have hbound : ∀ t : ℝ, |t| < (2 * (R : ℝ))⁻¹ →
            |g t - b (m + 1)| ≤ (2 * (M : ℝ) * (R : ℝ) ^ (m + 2)) * |t| := fun t ht => by
          have hRt : (R : ℝ) * |t| < 1 / 2 := by
            have h1 := mul_lt_mul_of_pos_left ht hR_pos'
            have h2 : (R : ℝ) * (2 * (R : ℝ))⁻¹ = 1 / 2 := by field_simp [hR_pos'.ne']
            linarith
          have hsum_g : Summable (fun j : ℕ => b (m + 1 + j) * t ^ j) := by
            refine Summable.of_norm_bounded (g := fun j : ℕ => ((M : ℝ) * (R : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ j)
              ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _) fun j => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            calc |b (m + 1 + j)| * |t| ^ j
                ≤ ((M : ℝ) * (R : ℝ) ^ (m + 1 + j)) * |t| ^ j :=
                  mul_le_mul_of_nonneg_right (hb_bd _) (pow_nonneg (abs_nonneg t) j)
              _ = ((M : ℝ) * (R : ℝ) ^ (m + 1)) * ((R : ℝ) * |t|) ^ j := by rw [pow_add, mul_pow]; ring
              _ ≤ ((M : ℝ) * (R : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRt.le j) (by positivity)
          have hsplit := hsum_g.sum_add_tsum_nat_add 1
          simp only [Finset.sum_range_one, add_zero, pow_zero, mul_one] at hsplit
          have hsub : g t - b (m + 1) = ∑' j : ℕ, b (m + 1 + (j + 1)) * t ^ (j + 1) := by
            dsimp only [g]; linarith
          rw [hsub]
          have htail : Summable (fun j : ℕ => b (m + 1 + (j + 1)) * t ^ (j + 1)) :=
            (summable_nat_add_iff 1).mpr hsum_g
          have hdom : Summable (fun j : ℕ => ((M : ℝ) * (R : ℝ) ^ (m + 2) * |t|) * (1 / 2 : ℝ) ^ j) :=
            (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          have hle_term : ∀ j : ℕ, ‖b (m + 1 + (j + 1)) * t ^ (j + 1)‖ ≤
              ((M : ℝ) * (R : ℝ) ^ (m + 2) * |t|) * (1 / 2 : ℝ) ^ j := fun j => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            calc |b (m + 1 + (j + 1))| * |t| ^ (j + 1)
                ≤ ((M : ℝ) * (R : ℝ) ^ (m + 1 + (j + 1))) * |t| ^ (j + 1) :=
                  mul_le_mul_of_nonneg_right (hb_bd _) (pow_nonneg (abs_nonneg t) _)
              _ = ((M : ℝ) * (R : ℝ) ^ (m + 2) * |t|) * ((R : ℝ) * |t|) ^ j := by
                  rw [show m + 1 + (j + 1) = (m + 2) + j by omega, pow_add, pow_succ, mul_pow]; ring
              _ ≤ ((M : ℝ) * (R : ℝ) ^ (m + 2) * |t|) * (1 / 2 : ℝ) ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRt.le j) (by positivity)
          have hnorm := norm_tsum_le_tsum_norm htail.norm
          rw [Real.norm_eq_abs] at hnorm
          calc |∑' j, b (m + 1 + (j + 1)) * t ^ (j + 1)|
              ≤ ∑' j, ‖b (m + 1 + (j + 1)) * t ^ (j + 1)‖ := hnorm
            _ ≤ ∑' j, ((M : ℝ) * (R : ℝ) ^ (m + 2) * |t|) * (1 / 2 : ℝ) ^ j :=
                htail.norm.tsum_le_tsum hle_term hdom
            _ = ((M : ℝ) * (R : ℝ) ^ (m + 2) * |t|) * (1 - 1 / 2 : ℝ)⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            _ = (2 * (M : ℝ) * (R : ℝ) ^ (m + 2)) * |t| := by ring
        rw [Metric.tendsto_nhds_nhds]
        intro ε hε
        set K : ℝ := 2 * (M : ℝ) * (R : ℝ) ^ (m + 2) + 1
        have hK_pos : 0 < K := by positivity
        refine ⟨min ((2 * (R : ℝ))⁻¹) (ε / K), lt_min (by positivity) (div_pos hε hK_pos), fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero] at ht
        have ht1 : |t| < (2 * (R : ℝ))⁻¹ := lt_of_lt_of_le ht (min_le_left _ _)
        have ht2 : |t| < ε / K := lt_of_lt_of_le ht (min_le_right _ _)
        rw [Real.dist_eq]
        calc |g t - b (m + 1)| ≤ (2 * (M : ℝ) * (R : ℝ) ^ (m + 2)) * |t| := hbound t ht1
          _ ≤ K * |t| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg t)
          _ < K * (ε / K) := mul_lt_mul_of_pos_left ht2 hK_pos
          _ = ε := mul_div_cancel₀ ε hK_pos.ne'
      have hquot_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ') δ')),
          (orthShearDiff γ p t - ∑ j ∈ Finset.range (m + 1), shearTaylorCoeff γ j p * t ^ j) /
            t ^ (m + 1) = g t := by
        have hsub_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ') δ')), orthShearDiff γ p t = β t :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) hae
        have hne0_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ') δ')), t ≠ 0 := by
          refine ae_restrict_of_ae ?_
          rw [ae_iff]; simp only [not_not]; exact Real.volume_singleton
        have hmem_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ') δ')), t ∈ Ioo (-δ') δ' :=
          ae_restrict_mem measurableSet_Ioo
        filter_upwards [hsub_ae, hne0_ae, hmem_ae] with t ht_eq ht_ne ht_mem
        have ht_abs : |t| < δ' := abs_lt.mpr ht_mem
        have hsum_full := hβ_sum t (lt_trans ht_abs hδ'_le_r0)
        have hsum_all : Summable (fun j : ℕ => b j * t ^ j) := hsum_full.summable
        have hsplit := hsum_all.sum_add_tsum_nat_add (m + 1)
        rw [hsum_full.tsum_eq] at hsplit
        have hfin_eq : ∑ j ∈ Finset.range (m + 1), shearTaylorCoeff γ j p * t ^ j =
            ∑ j ∈ Finset.range (m + 1), b j * t ^ j :=
          Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
        rw [ht_eq, hfin_eq]
        have hrem : β t - ∑ j ∈ Finset.range (m + 1), b j * t ^ j =
            (∑' j : ℕ, b (m + 1 + j) * t ^ j) * t ^ (m + 1) := by
          rw [← hsplit, add_sub_cancel_left, ← tsum_mul_right]
          congr 1; ext j; rw [Nat.add_comm j (m + 1), pow_add]; ring
        rw [hrem, mul_div_cancel_right₀ _ (pow_ne_zero _ ht_ne)]
      have hrel := hasRelLenLimAt_of_ae_tendsto hδ'_pos hquot_ae hg_tendsto
      have hmeas_q : Measurable (fun t : ℝ =>
          (orthShearDiff γ p t - ∑ j ∈ Finset.range (m + 1), shearTaylorCoeff γ j p * t ^ j) /
            t ^ (m + 1)) :=
        (((measurable_orthShearDiff γ).comp (measurable_const.prodMk measurable_id)).sub
          (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_id.pow_const j))).div
          (measurable_id.pow_const (m + 1))
      exact approxLimitCand_eq_of_hasRelLenLimAt hmeas_q hrel
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (R : ℝ)) δ⁻¹)
  have hN_gt_2R : 2 * (R : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_pos : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity : (0 : ℝ) < 2 * (R : ℝ)) hN_gt_2R)
  have hinvN_lt_δ : ((N : ℝ)⁻¹) < δ := by
    have h1 : δ⁻¹ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    rw [← inv_inv δ]; exact inv_strictAnti₀ (by positivity) h1
  have hinvN_lt_2R : ((N : ℝ)⁻¹) < (2 * (R : ℝ))⁻¹ :=
    inv_strictAnti₀ (by positivity) hN_gt_2R
  have hinvN_lt_r0 : ((N : ℝ)⁻¹) < (r0 : ℝ) := by
    have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
    have h1 : (2 * (R : ℝ))⁻¹ < (R : ℝ)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hR_pos']; linarith
    have h2 : (R : ℝ)⁻¹ ≤ (r0 : ℝ) := by
      rw [← inv_inv (r0 : ℝ)]; exact inv_anti₀ (by positivity) hinv_le_R
    exact lt_trans hinvN_lt_2R (lt_of_lt_of_le h1 h2)
  refine ⟨M, R, N, hR_pos, hN_pos, hN_gt_2R, fun k => by rw [hcoeff_eq k]; exact hb_bd k, ?_⟩
  refine (lintegral_eq_zero_iff' ?_).mpr ?_
  · exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (((measurable_orthShearDiff γ).comp (measurable_const.prodMk measurable_id)).sub
        ((measurable_shearSeriesVal γ).comp (measurable_const.prodMk measurable_id))))).aemeasurable
  · have hae_sub : ∀ᵐ t ∂(volume.restrict (Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹))), orthShearDiff γ p t = β t :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (neg_le_neg hinvN_lt_δ.le) hinvN_lt_δ.le) hae
    have hmem : ∀ᵐ t ∂(volume.restrict (Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹))),
        t ∈ Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_sub, hmem] with t ht_eq ht_mem
    have ht_abs : |t| < (N : ℝ)⁻¹ := abs_lt.mpr ht_mem
    have hsum := hβ_sum t (lt_trans ht_abs hinvN_lt_r0)
    have hser : shearSeriesVal γ p t = β t := by
      unfold shearSeriesVal
      refine limMetric_eq_of_tendsto ?_
      have hcongr : (fun K : ℕ => ∑ k ∈ Finset.range K, shearTaylorCoeff γ k p * t ^ k) =
          fun K : ℕ => ∑ k ∈ Finset.range K, b k * t ^ k :=
        funext fun K => Finset.sum_congr rfl fun k _ => by rw [hcoeff_eq k]
      rw [hcongr]
      exact hsum.tendsto_sum_nat
    simp [ht_eq, hser]

lemma analyticAt_of_hasAnalyticShearMatch {γ : ℝ} {p : CrossingCode × CrossingCode}
    (h : HasAnalyticShearMatch γ p) :
    ∃ (β : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ AnalyticAt ℝ β 0 ∧
      orthShearDiff γ p 0 = β 0 ∧
      ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), orthShearDiff γ p t = β t := by
  obtain ⟨M, R, N, hR, hN, hRN, hbd, hint⟩ := h
  let c : ℕ → ℝ := fun k => shearTaylorCoeff γ k p
  let ps : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  set r_nn : ℝ≥0 := ⟨(2 * (R : ℝ))⁻¹, by positivity⟩
  have hr_pos : (0 : ℝ≥0) < r_nn := by
    change (0 : ℝ) < (2 * (R : ℝ))⁻¹; positivity
  have hrad : (r_nn : ℝ≥0∞) ≤ ps.radius := by
    refine ps.le_radius_of_bound (M : ℝ) fun k => ?_
    have hnorm_ps : ‖ps k‖ ≤ |c k| := by
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
      change ‖c k * (List.ofFn v).prod‖ ≤ |c k| * ∏ i : Fin k, ‖v i‖
      rw [Real.norm_eq_abs, abs_mul, List.prod_ofFn, Finset.abs_prod]
      rfl
    calc ‖ps k‖ * (r_nn : ℝ) ^ k ≤ ((M : ℝ) * (R : ℝ) ^ k) * ((2 * (R : ℝ))⁻¹) ^ k :=
          mul_le_mul (hnorm_ps.trans (hbd k)) le_rfl (by positivity) (by positivity)
      _ = (M : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hR_pos.ne']
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) (Nat.cast_nonneg M)
      _ = (M : ℝ) := mul_one _
  let β : ℝ → ℝ := fun t => ∑' k : ℕ, c k * t ^ k
  have hfps : HasFPowerSeriesOnBall β ps 0 r_nn :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr hr_pos
      hasSum := fun {y} hy => by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hy
        have hy_abs : |y| < (2 * (R : ℝ))⁻¹ := by
          change ‖y‖ < (2 * (R : ℝ))⁻¹ at hy
          rwa [Real.norm_eq_abs] at hy
        have hsum := summable_power_series_of_bound hR hbd hy_abs
        rw [zero_add]
        refine hsum.hasSum.congr_fun fun k => ?_
        simp [ps, FormalMultilinearSeries.ofScalars, smul_eq_mul, c] }
  have hβ_an : AnalyticAt ℝ β 0 := ⟨ps, r_nn, hfps⟩
  have hβ_0 : orthShearDiff γ p 0 = β 0 := by
    have hval : β 0 = c 0 := by
      dsimp only [β]
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [zero_pow hk]
    rw [hval]; rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨β, (N : ℝ)⁻¹, inv_pos.mpr hN_pos, hβ_an, hβ_0, ?_⟩
  have hmeas_int : AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal |orthShearDiff γ p t - shearSeriesVal γ p t|)
      (volume.restrict (Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹))) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (((measurable_orthShearDiff γ).comp (measurable_const.prodMk measurable_id)).sub
        ((measurable_shearSeriesVal γ).comp (measurable_const.prodMk measurable_id))))).aemeasurable
  have hae0 := (lintegral_eq_zero_iff' hmeas_int).mp hint
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹)) measurableSet_Ioo
  filter_upwards [hae0, hmem] with t ht0 ht_mem
  have ht_abs : |t| < (2 * (R : ℝ))⁻¹ := lt_trans (abs_lt.mpr ht_mem) (inv_strictAnti₀ (by positivity) hRN)
  have hsum := summable_power_series_of_bound hR hbd ht_abs
  have hser : shearSeriesVal γ p t = β t := limMetric_eq_of_tendsto hsum.hasSum.tendsto_sum_nat
  have habs0 : |orthShearDiff γ p t - shearSeriesVal γ p t| ≤ 0 := ENNReal.ofReal_eq_zero.mp ht0
  have hdiff0 : orthShearDiff γ p t - β t = 0 := by
    rw [← hser]; exact abs_nonpos_iff.mp habs0
  linarith

end SmallParameterStandardMap.Rigidity.R11
