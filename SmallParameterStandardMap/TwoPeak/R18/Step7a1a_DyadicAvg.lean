module

public import SmallParameterStandardMap.Excursions.R05
public import SmallParameterStandardMap.TwoPeak.R14
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# `R18` Step 7a1a: 1D Dyadic Cell Averaging, Translation Stability & `Ψ(u, w)` (`R05` L65–95)

Core 1D dyadic averaging operator `dyadicAvg m f` (`P_m f`) and elementary estimates for `R05`:
1. `dyadicIco`, `dyadicIdx`, disjointness, two-scale subdivision `dyadicIco_eq_biUnion`;
2. `dyadicAvg`, support containment `dyadicAvg_zero_outside`, joint measurability on `Y × ℝ`,
   integral preservation `integral_dyadicAvg_of_supp`, and tower property `dyadicAvg_comp_le`;
3. Translation `L¹` stability `integral_abs_dyadicAvg_translate_le`:
   `∫ |P_m f (x - h) - P_m f x| ≤ 2 |h| 2^m ∫ f`;
4. Two-scale finite-sum evaluation `integral_dyadicAvg_two_scale_eq` and perspective function
   `perspPsi u w = w^2 / u` with Lipschitz bound `|Ψ(u', w') - Ψ(u, w)| ≤ |u' - u| + 2 |w' - w|`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology

/-! ## 1. Dyadic Cells & Averaging Operator `dyadicAvg` -/

/-- The `k`-th dyadic interval `[k * 2^{-m}, (k + 1) * 2^{-m})` at resolution `m : ℕ`. -/
noncomputable def dyadicIco (m : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)))

/-- Dyadic cell index `⌊x * 2^m⌋` containing `x : ℝ`. -/
noncomputable def dyadicIdx (m : ℕ) (x : ℝ) : ℤ := ⌊x * (2 : ℝ) ^ m⌋

lemma dyadicIco_measurableSet (m : ℕ) (k : ℤ) : MeasurableSet (dyadicIco m k) :=
  measurableSet_Ico

lemma volume_dyadicIco (m : ℕ) (k : ℤ) :
    (volume : Measure ℝ) (dyadicIco m k) = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := by
  unfold dyadicIco; rw [Real.volume_Ico]; congr 1; ring

lemma mem_dyadicIco_iff (m : ℕ) (k : ℤ) (x : ℝ) :
    x ∈ dyadicIco m k ↔ dyadicIdx m x = k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
  simp only [dyadicIco, dyadicIdx, mem_Ico, hinv, Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_inv_le_iff₀ hpos).mp h1, (lt_mul_inv_iff₀ hpos).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_inv_le_iff₀ hpos).mpr h1, (lt_mul_inv_iff₀ hpos).mpr h2⟩

lemma mem_dyadicIco_self (m : ℕ) (x : ℝ) : x ∈ dyadicIco m (dyadicIdx m x) :=
  (mem_dyadicIco_iff m (dyadicIdx m x) x).mpr rfl

lemma dyadicIco_disjoint (m : ℕ) : Pairwise fun k₁ k₂ : ℤ => Disjoint (dyadicIco m k₁) (dyadicIco m k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_dyadicIco_iff] at hx1 hx2; exact hne (hx1.symm.trans hx2)

/-- Each coarse cell `dyadicIco m₁ k` (`m₁ ≤ m₂`) is the disjoint union of `2^(m₂ - m₁)` fine cells. -/
lemma dyadicIco_eq_biUnion {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (k : ℤ) :
    dyadicIco m₁ k = ⋃ j ∈ Finset.range (2 ^ (m₂ - m₁)),
      dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ)) := by
  set q : ℕ := 2 ^ (m₂ - m₁)
  have hq_pos_n : 0 < q := Nat.pow_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (q : ℝ) := by
    dsimp only [q]; push_cast; rw [← pow_add, Nat.add_sub_of_le hm]
  ext x; simp only [mem_iUnion, Finset.mem_range, mem_dyadicIco_iff]
  constructor
  · intro hk
    have h1 := Int.floor_eq_iff.mp hk
    have h2 : (k : ℝ) * (q : ℝ) ≤ x * (2 : ℝ) ^ m₂ ∧ x * (2 : ℝ) ^ m₂ < ((k : ℝ) + 1) * (q : ℝ) := by
      rw [hpow, ← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_right h1.1 hq_pos.le, mul_lt_mul_of_pos_right h1.2 hq_pos⟩
    have hfl_ge : k * (q : ℤ) ≤ dyadicIdx m₂ x := by
      refine Int.le_floor.mpr ?_; push_cast; exact h2.1
    have hfl_lt : dyadicIdx m₂ x < (k + 1) * (q : ℤ) := by
      refine Int.floor_lt.mpr ?_; push_cast; exact h2.2
    have hq_z : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq_pos_n
    refine ⟨(dyadicIdx m₂ x - k * (q : ℤ)).toNat, ?_, ?_⟩
    · have hsub : dyadicIdx m₂ x - k * (q : ℤ) < (q : ℤ) := by linarith
      omega
    · omega
  · rintro ⟨j, hj, h2⟩
    have hfl := Int.floor_eq_iff.mp h2
    have hmul : (k : ℝ) * (q : ℝ) ≤ x * (2 : ℝ) ^ m₁ * (q : ℝ) ∧
        x * (2 : ℝ) ^ m₁ * (q : ℝ) < ((k : ℝ) + 1) * (q : ℝ) := by
      rw [mul_assoc, ← hpow]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj1_le : ((j : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ q)
      constructor
      · refine le_trans ?_ hfl.1; push_cast; nlinarith
      · refine lt_of_lt_of_le hfl.2 ?_; push_cast; nlinarith
    exact Int.floor_eq_iff.mpr
      ⟨le_of_mul_le_mul_right hmul.1 hq_pos, lt_of_mul_lt_mul_right hmul.2 hq_pos.le⟩

/-- 1D dyadic averaging operator `P_m f(x)` on cells of length `2^{-m}`. -/
noncomputable def dyadicAvg (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ m * ∫ t in dyadicIco m (dyadicIdx m x), f t

lemma dyadicAvg_eq_on_cell (m : ℕ) (f : ℝ → ℝ) {k : ℤ} {x : ℝ} (hx : x ∈ dyadicIco m k) :
    dyadicAvg m f x = (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f t := by
  unfold dyadicAvg; rw [(mem_dyadicIco_iff m k x).mp hx]

lemma dyadicAvg_nonneg {m : ℕ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ dyadicAvg m f x :=
  mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m _) fun t _ => hf t)

lemma dyadicAvg_le_const {m : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, f x ≤ C) (hint : Integrable f volume) (x : ℝ) :
    dyadicAvg m f x ≤ C := by
  unfold dyadicAvg
  have hle : (∫ t in dyadicIco m (dyadicIdx m x), f t) ≤
      ∫ _ in dyadicIco m (dyadicIdx m x), C :=
    setIntegral_mono_on hint.integrableOn
      (integrableOn_const (by rw [volume_dyadicIco]; exact ENNReal.ofReal_ne_top))
      (dyadicIco_measurableSet m _) fun t _ => hf t
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_dyadicIco,
    ENNReal.toReal_ofReal (by positivity)] at hle
  calc (2 : ℝ) ^ m * ∫ t in dyadicIco m (dyadicIdx m x), f t
      ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (-(m : ℤ)) * C) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C := by
        rw [zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma dyadicAvg_mono {m : ℕ} {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hle : ∀ x, f x ≤ g x) (x : ℝ) : dyadicAvg m f x ≤ dyadicAvg m g x :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hf.integrableOn hg.integrableOn (dyadicIco_measurableSet m _) fun t _ => hle t)
    (by positivity)

/-- Support cell-index bound `⌈R * 2^m⌉₊ + 1` for functions supported in `[-R, R]`. -/
noncomputable def dyadicSuppBound (m : ℕ) (R : ℝ) : ℕ := Nat.ceil (R * (2 : ℝ) ^ m) + 1

lemma dyadicAvg_eq_zero_of_cell_out {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(dyadicSuppBound m R : ℤ)) (dyadicSuppBound m R : ℤ)) :
    ∫ t in dyadicIco m k, f t = 0 := by
  have hzero : ∀ t ∈ dyadicIco m k, f t = 0 := fun t ht => by
    apply hsupp t
    have hfl := Int.floor_eq_iff.mp ((mem_dyadicIco_iff m k t).mp ht)
    rw [Finset.mem_Icc] at hk
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hK_ge : R * (2 : ℝ) ^ m + 1 ≤ (dyadicSuppBound m R : ℝ) := by
      dsimp only [dyadicSuppBound]; push_cast; linarith [Nat.le_ceil (R * (2 : ℝ) ^ m)]
    rcases not_and_or.mp hk with hlt | hgt
    · push Not at hlt
      have hk_le : (k : ℝ) + 1 ≤ -(dyadicSuppBound m R : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ -(dyadicSuppBound m R : ℤ))
      have : t * (2 : ℝ) ^ m < -(R * (2 : ℝ) ^ m) := by linarith
      have ht_neg : t < -R := lt_of_mul_lt_mul_right (by linarith) hpow.le
      rw [abs_of_neg (by linarith)]; linarith
    · push Not at hgt
      have hk_ge : (dyadicSuppBound m R : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : (dyadicSuppBound m R : ℤ) ≤ k)
      have : R * (2 : ℝ) ^ m < t * (2 : ℝ) ^ m := by linarith
      have ht_pos : R < t := lt_of_mul_lt_mul_right this hpow.le
      rw [abs_of_pos (by linarith)]; exact ht_pos
  exact setIntegral_eq_zero_of_forall_eq_zero hzero

lemma dyadicAvg_zero_outside {m : ℕ} {R : ℝ} {f : ℝ → ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) {x : ℝ} (hx : R + 1 < |x|) :
    dyadicAvg m f x = 0 := by
  unfold dyadicAvg
  have hzero : ∀ t ∈ dyadicIco m (dyadicIdx m x), f t = 0 := fun t ht => by
    apply hsupp t
    have h1 := mem_dyadicIco_self m x
    have h2 : |t - x| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [dyadicIco, mem_Ico] at ht h1
      rw [abs_le]; constructor <;> linarith
    have h2_le1 : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have htri : |x| - |t| ≤ |t - x| := by
      have := abs_sub_abs_le_abs_sub x t; rwa [abs_sub_comm] at this
    linarith
  rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]

/-- On `f` supported in `[-R, R]`, `dyadicAvg m f` equals a finite sum of indicator functions. -/
lemma dyadicAvg_eq_finset_sum {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) (x : ℝ) :
    dyadicAvg m f x = ∑ k ∈ Finset.Icc (-(dyadicSuppBound m R : ℤ)) (dyadicSuppBound m R : ℤ),
      (dyadicIco m k).indicator (fun _ => (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f t) x := by
  by_cases hmem : dyadicIdx m x ∈ Finset.Icc (-(dyadicSuppBound m R : ℤ)) (dyadicSuppBound m R : ℤ)
  · rw [Finset.sum_eq_single (dyadicIdx m x)]
    · rw [Set.indicator_of_mem (mem_dyadicIco_self m x)]; rfl
    · intro k _ hne; exact Set.indicator_of_notMem (fun hx => hne ((mem_dyadicIco_iff m k x).mp hx).symm) _
    · intro hno; exact absurd hmem hno
  · rw [Finset.sum_eq_zero]
    · unfold dyadicAvg; rw [dyadicAvg_eq_zero_of_cell_out hR hsupp hmem, mul_zero]
    · intro k hk; exact Set.indicator_of_notMem (fun hx => hmem (((mem_dyadicIco_iff m k x).mp hx) ▸ hk)) _

lemma measurable_dyadicAvg_prod {Y : Type*} [MeasurableSpace Y] (m : ℕ)
    {f : Y × ℝ → ℝ} (hfm : Measurable f) :
    Measurable fun p : Y × ℝ => dyadicAvg m (fun x => f (p.1, x)) p.2 := by
  have hcell : ∀ k : ℤ, Measurable fun y : Y => (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f (y, t) := fun k =>
    measurable_const.mul
      ((show StronglyMeasurable (Function.uncurry fun y t => f (y, t)) from hfm.stronglyMeasurable).integral_prod_right).measurable
  have hidx_m : Measurable fun x : ℝ => dyadicIdx m x :=
    Int.measurable_floor.comp (measurable_id.mul_const _)
  have heq : (fun p : Y × ℝ => dyadicAvg m (fun x => f (p.1, x)) p.2) =
      (fun z : ℤ × Y => (2 : ℝ) ^ m * ∫ t in dyadicIco m z.1, f (z.2, t)) ∘
        fun p : Y × ℝ => (dyadicIdx m p.2, p.1) := rfl
  rw [heq]
  exact (measurable_from_prod_countable_right hcell).comp ((hidx_m.comp measurable_snd).prodMk measurable_fst)

private lemma integrable_indicator_const_vol {E : Set ℝ} (hEm : MeasurableSet E)
    (hfin : volume E < ⊤) (c : ℝ) : Integrable (E.indicator fun _ => c) volume :=
  (integrable_indicator_iff hEm).mpr (integrableOn_const hfin.ne)

lemma integral_dyadicAvg_of_supp {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : Integrable f volume) (hsupp : ∀ x, R < |x| → f x = 0) :
    Integrable (dyadicAvg m f) volume ∧ (∫ x, dyadicAvg m f x) = ∫ x, f x := by
  let S := Finset.Icc (-(dyadicSuppBound m R : ℤ)) (dyadicSuppBound m R : ℤ)
  have hterm_int : ∀ k ∈ S, Integrable
      ((dyadicIco m k).indicator (fun _ => (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f t)) volume := fun k _ =>
    integrable_indicator_const_vol (dyadicIco_measurableSet m k)
      (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top) _
  have hsum_eq : dyadicAvg m f = fun x => ∑ k ∈ S,
      (dyadicIco m k).indicator (fun _ => (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f t) x :=
    funext (dyadicAvg_eq_finset_sum hR hsupp)
  have hint : Integrable (dyadicAvg m f) volume := by
    rw [hsum_eq]; exact integrable_finsetSum S hterm_int
  refine ⟨hint, ?_⟩
  rw [hsum_eq, integral_finsetSum S hterm_int]
  have hcalc : ∀ k ∈ S, ∫ x, (dyadicIco m k).indicator (fun _ => (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f t) x =
      ∫ t in dyadicIco m k, f t := fun k _ => by
    rw [integral_indicator_const _ (dyadicIco_measurableSet m k), smul_eq_mul, Measure.real,
      volume_dyadicIco, ENNReal.toReal_ofReal (by positivity), ← mul_assoc, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [Finset.sum_congr rfl hcalc]
  have hdisj : (S : Set ℤ).PairwiseDisjoint (dyadicIco m) := fun k₁ _ k₂ _ hne => dyadicIco_disjoint m hne
  rw [← integral_biUnion_finset S (fun k _ => dyadicIco_measurableSet m k) hdisj (fun k _ => hf.integrableOn)]
  have hsub_supp : ∀ x, x ∉ ⋃ k ∈ S, dyadicIco m k → f x = 0 := fun x hx => by
    apply hsupp x
    by_contra hle; push Not at hle
    apply hx; refine mem_iUnion₂.mpr ⟨dyadicIdx m x, ?_, mem_dyadicIco_self m x⟩
    dsimp only [S]; rw [Finset.mem_Icc]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hle1 := abs_le.mp hle
    have hK_ge : R * (2 : ℝ) ^ m + 1 ≤ (dyadicSuppBound m R : ℝ) := by
      dsimp only [dyadicSuppBound]; push_cast; linarith [Nat.le_ceil (R * (2 : ℝ) ^ m)]
    constructor
    · have : -(dyadicSuppBound m R : ℝ) ≤ x * (2 : ℝ) ^ m := by nlinarith
      exact Int.le_floor.mpr (by exact_mod_cast this)
    · have : x * (2 : ℝ) ^ m < (dyadicSuppBound m R : ℝ) := by nlinarith
      exact le_of_lt (Int.floor_lt.mpr (by exact_mod_cast this))
  rw [← integral_indicator (Finset.measurableSet_biUnion S fun k _ => dyadicIco_measurableSet m k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ⋃ k ∈ S, dyadicIco m k
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hsub_supp x hx]

lemma dyadicAvg_comp_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : ℝ → ℝ} (hf : Integrable f volume) :
    dyadicAvg m₁ (dyadicAvg m₂ f) = dyadicAvg m₁ f := by
  funext x
  set k := dyadicIdx m₁ x
  change (2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ k, dyadicAvg m₂ f t = (2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ k, f t
  congr 1
  let J := Finset.range (2 ^ (m₂ - m₁))
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j => dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ))) :=
    fun j₁ _ j₂ _ hne => dyadicIco_disjoint m₂ (by omega)
  have hU : dyadicIco m₁ k = ⋃ j ∈ J, dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ)) :=
    dyadicIco_eq_biUnion hm k
  have hint_j : ∀ j ∈ J, IntegrableOn (dyadicAvg m₂ f) (dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ))) volume := fun j _ =>
    (integrableOn_const (C := (2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ)), f t)
      (by rw [volume_dyadicIco]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun t ht => (dyadicAvg_eq_on_cell m₂ f ht).symm) (dyadicIco_measurableSet m₂ _)
  rw [hU, integral_biUnion_finset J (fun j _ => dyadicIco_measurableSet m₂ _) hdisj hint_j,
    integral_biUnion_finset J (fun j _ => dyadicIco_measurableSet m₂ _) hdisj (fun j _ => hf.integrableOn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_congr_fun (dyadicIco_measurableSet m₂ _) (fun t ht => dyadicAvg_eq_on_cell m₂ f ht),
    setIntegral_const, smul_eq_mul, Measure.real, volume_dyadicIco, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]

/-- Translation `L¹` stability of `dyadicAvg m f`: `∫ |P_m f (x - h) - P_m f x| ≤ 2 |h| 2^m ∫ f` (`R05` L94–95). -/
lemma integral_abs_dyadicAvg_translate_le {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : Integrable f volume) (hsupp : ∀ x, R < |x| → f x = 0) (h : ℝ) :
    ∫ x, |dyadicAvg m f (x - h) - dyadicAvg m f x| ≤ 2 * |h| * (2 : ℝ) ^ m * ∫ x, f x := by
  let S := Finset.Icc (-(dyadicSuppBound m R : ℤ)) (dyadicSuppBound m R : ℤ)
  have hcell_tr : ∀ a b : ℝ,
      ∫ x : ℝ, |(Ico a b).indicator (fun _ => (1 : ℝ)) (x - h) - (Ico a b).indicator (fun _ => (1 : ℝ)) x| ≤ 2 * |h| := by
    intro a b
    let E : Set ℝ := Ico (min a (a + h)) (max a (a + h)) ∪ Ico (min b (b + h)) (max b (b + h))
    have hEm : MeasurableSet E := measurableSet_Ico.union measurableSet_Ico
    have hpt : ∀ x : ℝ, |(Ico a b).indicator (fun _ => (1 : ℝ)) (x - h) - (Ico a b).indicator (fun _ => (1 : ℝ)) x| ≤
        E.indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        by_cases h1 : x - h ∈ Ico a b <;> by_cases h2 : x ∈ Ico a b <;> simp [h1, h2]
      · rw [Set.indicator_of_notMem hx]
        have hnot1 : x ∉ Ico (min a (a + h)) (max a (a + h)) := fun h1 => hx (Or.inl h1)
        have hnot2 : x ∉ Ico (min b (b + h)) (max b (b + h)) := fun h2 => hx (Or.inr h2)
        have hiff : x - h ∈ Ico a b ↔ x ∈ Ico a b := by
          simp only [mem_Ico] at hnot1 hnot2 ⊢
          rcases le_total 0 h with hh | hh
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hnot1 hnot2
            rcases not_and_or.mp hnot1 with hn1 | hn1 <;> rcases not_and_or.mp hnot2 with hn2 | hn2 <;>
              constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hnot1 hnot2
            rcases not_and_or.mp hnot1 with hn1 | hn1 <;> rcases not_and_or.mp hnot2 with hn2 | hn2 <;>
              constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases h2 : x ∈ Ico a b
        · simp [hiff.mpr h2, h2]
        · simp [mt hiff.mp h2, h2]
    have hfinI : volume (Ico a b) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hfinE : volume E < ⊤ := lt_of_le_of_lt (measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top,
        by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩)
    have hI2 : Integrable (fun x => (Ico a b).indicator (fun _ => (1 : ℝ)) x) volume :=
      integrable_indicator_const_vol measurableSet_Ico hfinI 1
    have hI1 : Integrable (fun x => (Ico a b).indicator (fun _ => (1 : ℝ)) (x - h)) volume :=
      hI2.comp_sub_right h
    have hmono := integral_mono (hI1.sub hI2).abs (integrable_indicator_const_vol hEm hfinE 1) hpt
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one, Measure.real] at hmono
    refine hmono.trans ?_
    have h1 : volume E ≤ ENNReal.ofReal |h| + ENNReal.ofReal |h| := by
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by rcases le_total 0 h with hh | hh <;>
          simp [abs_of_nonneg, abs_of_nonpos, hh])
      · rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by rcases le_total 0 h with hh | hh <;>
          simp [abs_of_nonneg, abs_of_nonpos, hh])
    rw [← ENNReal.ofReal_add (abs_nonneg h) (abs_nonneg h)] at h1
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans_eq (by ring)
  let c (k : ℤ) : ℝ := (2 : ℝ) ^ m * ∫ t in dyadicIco m k, f t
  have hc_nn : ∀ k, 0 ≤ c k := fun k =>
    mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m k) fun t _ => hf_nn t)
  have hpt_sum : ∀ x : ℝ, |dyadicAvg m f (x - h) - dyadicAvg m f x| ≤
      ∑ k ∈ S, c k * |(dyadicIco m k).indicator (fun _ => (1 : ℝ)) (x - h) -
        (dyadicIco m k).indicator (fun _ => (1 : ℝ)) x| := fun x => by
    rw [dyadicAvg_eq_finset_sum hR hsupp (x - h), dyadicAvg_eq_finset_sum hR hsupp x, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hfac : ∀ y, (dyadicIco m k).indicator (fun _ => c k) y = c k * (dyadicIco m k).indicator (fun _ => (1 : ℝ)) y := fun y => by
      by_cases hy : y ∈ dyadicIco m k <;> simp [hy]
    rw [hfac (x - h), hfac x, ← mul_sub, abs_mul, abs_of_nonneg (hc_nn k)]
  have hint_avg := (integral_dyadicAvg_of_supp (m := m) hR hf hsupp).1
  have hint_lhs : Integrable (fun x => |dyadicAvg m f (x - h) - dyadicAvg m f x|) volume :=
    ((hint_avg.comp_sub_right h).sub hint_avg).abs
  have hint_term : ∀ k ∈ S, Integrable (fun x => c k * |(dyadicIco m k).indicator (fun _ => (1 : ℝ)) (x - h) -
      (dyadicIco m k).indicator (fun _ => (1 : ℝ)) x|) volume := fun k _ => by
    have hIk : Integrable ((dyadicIco m k).indicator (fun _ => (1 : ℝ))) volume :=
      integrable_indicator_const_vol (dyadicIco_measurableSet m k)
        (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top) 1
    exact ((hIk.comp_sub_right h).sub hIk).abs.const_mul (c k)
  calc ∫ x, |dyadicAvg m f (x - h) - dyadicAvg m f x|
      ≤ ∫ x, ∑ k ∈ S, c k * |(dyadicIco m k).indicator (fun _ => (1 : ℝ)) (x - h) -
          (dyadicIco m k).indicator (fun _ => (1 : ℝ)) x| :=
        integral_mono hint_lhs (integrable_finsetSum S hint_term) hpt_sum
    _ = ∑ k ∈ S, c k * ∫ x, |(dyadicIco m k).indicator (fun _ => (1 : ℝ)) (x - h) -
          (dyadicIco m k).indicator (fun _ => (1 : ℝ)) x| := by
        rw [integral_finsetSum S hint_term]; refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∑ k ∈ S, c k * (2 * |h|) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hcell_tr _ _) (hc_nn k)
    _ = 2 * |h| * (2 : ℝ) ^ m * ∑ k ∈ S, ∫ t in dyadicIco m k, f t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [c]; ring
    _ = 2 * |h| * (2 : ℝ) ^ m * ∫ x, f x := by
        congr 1
        rw [← (integral_dyadicAvg_of_supp hR hf hsupp).2]
        have hsum_eq : dyadicAvg m f = fun x => ∑ k ∈ S, (dyadicIco m k).indicator (fun _ => c k) x :=
          funext (dyadicAvg_eq_finset_sum hR hsupp)
        rw [hsum_eq, integral_finsetSum S (fun k _ => integrable_indicator_const_vol (dyadicIco_measurableSet m k)
          (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top) (c k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator_const _ (dyadicIco_measurableSet m k), smul_eq_mul, Measure.real,
          volume_dyadicIco, ENNReal.toReal_ofReal (by positivity)]; dsimp only [c]
        rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]

/-! ## 2. Two-Scale Finite-Sum Evaluation & Perspective Function `Ψ(u, w)` -/

/-- Exact finite-sum evaluation of `∫ φ(P_{m₂} f, P_{m₁} f, P_{m₂} g, P_{m₁} g)` over `S × J`
when `0 ≤ g ≤ f` are supported in `[-R, R]` and `m₁ ≤ m₂`. -/
lemma integral_dyadicAvg_two_scale_eq {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x) (hf : Integrable f volume) (hg : Integrable g volume)
    (hsupp : ∀ x, R < |x| → f x = 0) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (hφ0 : φ 0 0 0 0 = 0) :
    let S := Finset.Icc (-(dyadicSuppBound m₁ R : ℤ)) (dyadicSuppBound m₁ R : ℤ)
    let J := Finset.range (2 ^ (m₂ - m₁))
    (∫ x, φ (dyadicAvg m₂ f x) (dyadicAvg m₁ f x) (dyadicAvg m₂ g x) (dyadicAvg m₁ g x)) =
      ∑ p ∈ S ×ˢ J, (2 : ℝ) ^ (-(m₂ : ℤ)) *
        φ ((2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (p.1 * (2 ^ (m₂ - m₁) : ℕ) + (p.2 : ℤ)), f t)
          ((2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ p.1, f t)
          ((2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (p.1 * (2 ^ (m₂ - m₁) : ℕ) + (p.2 : ℤ)), g t)
          ((2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ p.1, g t) := by
  intro S J
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hg0 x).trans (hgf x)
  have hgsupp : ∀ x, R < |x| → g x = 0 := fun x hx => le_antisymm ((hgf x).trans_eq (hsupp x hx)) (hg0 x)
  let U : Set ℝ := ⋃ k ∈ S, dyadicIco m₁ k
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion S fun k _ => dyadicIco_measurableSet m₁ k
  have hout : ∀ x ∉ U, φ (dyadicAvg m₂ f x) (dyadicAvg m₁ f x) (dyadicAvg m₂ g x) (dyadicAvg m₁ g x) = 0 := fun x hx => by
    have hk_out : dyadicIdx m₁ x ∉ S := fun hmem => hx (mem_iUnion₂.mpr ⟨_, hmem, mem_dyadicIco_self m₁ x⟩)
    have hu1 : dyadicAvg m₁ f x = 0 := by unfold dyadicAvg; rw [dyadicAvg_eq_zero_of_cell_out hR hsupp hk_out, mul_zero]
    have hw1 : dyadicAvg m₁ g x = 0 := by unfold dyadicAvg; rw [dyadicAvg_eq_zero_of_cell_out hR hgsupp hk_out, mul_zero]
    have hu2 : dyadicAvg m₂ f x = 0 := by
      have hsub : dyadicIco m₂ (dyadicIdx m₂ x) ⊆ dyadicIco m₁ (dyadicIdx m₁ x) := by
        have hmem := mem_dyadicIco_self m₁ x; rw [dyadicIco_eq_biUnion hm (dyadicIdx m₁ x)] at hmem ⊢
        obtain ⟨j, hj, hx2⟩ := mem_iUnion₂.mp hmem
        rw [(mem_dyadicIco_iff m₂ _ x).mp hx2]; exact fun t ht => mem_iUnion₂.mpr ⟨j, hj, ht⟩
      have h0 : ∫ t in dyadicIco m₂ (dyadicIdx m₂ x), f t = 0 :=
        le_antisymm ((setIntegral_mono_set hf.integrableOn (Eventually.of_forall hf0) hsub.eventuallySubset).trans_eq
          (dyadicAvg_eq_zero_of_cell_out hR hsupp hk_out))
          (setIntegral_nonneg (dyadicIco_measurableSet m₂ _) fun _ _ => hf0 _)
      unfold dyadicAvg; rw [h0, mul_zero]
    have hw2 : dyadicAvg m₂ g x = 0 := le_antisymm ((dyadicAvg_mono hg hf hgf x).trans_eq hu2) (dyadicAvg_nonneg hg0 x)
    rw [hu1, hw1, hu2, hw2, hφ0]
  have hind : (fun x => φ (dyadicAvg m₂ f x) (dyadicAvg m₁ f x) (dyadicAvg m₂ g x) (dyadicAvg m₁ g x)) =
      U.indicator (fun x => φ (dyadicAvg m₂ f x) (dyadicAvg m₁ f x) (dyadicAvg m₂ g x) (dyadicAvg m₁ g x)) :=
    funext fun x => by by_cases hx : x ∈ U <;> simp [hx, hout]
  rw [hind, integral_indicator hUm, Finset.sum_product]
  have hdisjS : (S : Set ℤ).PairwiseDisjoint (dyadicIco m₁) := fun k₁ _ k₂ _ hne => dyadicIco_disjoint m₁ hne
  have hcell_int : ∀ k ∈ S, ∀ j ∈ J,
      EqOn (fun x => φ (dyadicAvg m₂ f x) (dyadicAvg m₁ f x) (dyadicAvg m₂ g x) (dyadicAvg m₁ g x))
        (fun _ => φ ((2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ)), f t)
          ((2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ k, f t)
          ((2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ)), g t)
          ((2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ k, g t))
        (dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ))) := fun k _ j hj t ht => by
    have ht1 : t ∈ dyadicIco m₁ k := by rw [dyadicIco_eq_biUnion hm k]; exact mem_iUnion₂.mpr ⟨j, hj, ht⟩
    dsimp only; rw [dyadicAvg_eq_on_cell m₂ f ht, dyadicAvg_eq_on_cell m₁ f ht1,
      dyadicAvg_eq_on_cell m₂ g ht, dyadicAvg_eq_on_cell m₁ g ht1]
  rw [integral_biUnion_finset S (fun k _ => dyadicIco_measurableSet m₁ k) hdisjS (fun k hk => by
    rw [dyadicIco_eq_biUnion hm k]; refine integrableOn_finset_iUnion.mpr fun j hj =>
      (integrableOn_const (by rw [volume_dyadicIco]; exact ENNReal.ofReal_ne_top)).congr_fun
        (hcell_int k hk j hj).symm (dyadicIco_measurableSet m₂ _))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdisjJ : (J : Set ℕ).PairwiseDisjoint (fun j => dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ))) :=
    fun j₁ _ j₂ _ hne => dyadicIco_disjoint m₂ (by omega)
  rw [dyadicIco_eq_biUnion hm k, integral_biUnion_finset J (fun j _ => dyadicIco_measurableSet m₂ _) hdisjJ
    (fun j hj => (integrableOn_const (by rw [volume_dyadicIco]; exact ENNReal.ofReal_ne_top)).congr_fun
      (hcell_int k hk j hj).symm (dyadicIco_measurableSet m₂ _))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [setIntegral_congr_fun (dyadicIco_measurableSet m₂ _) (hcell_int k hk j hj),
    setIntegral_const, smul_eq_mul, Measure.real, volume_dyadicIco, ENNReal.toReal_ofReal (by positivity)]

/-- Perspective function `Ψ(u, w) = w² / u` (`0` at `u = 0`) (`R05` L86). -/
noncomputable def perspPsi (u w : ℝ) : ℝ := if u = 0 then 0 else w ^ 2 / u

lemma perspPsi_bounds {u w : ℝ} (hw0 : 0 ≤ w) (hwu : w ≤ u) :
    0 ≤ perspPsi u w ∧ perspPsi u w ≤ u := by
  unfold perspPsi; split_ifs with hu
  · subst hu; exact ⟨le_rfl, le_rfl⟩
  · have hu_pos : 0 < u := lt_of_le_of_ne (hw0.trans hwu) (Ne.symm hu)
    refine ⟨by positivity, (div_le_iff₀ hu_pos).mpr (by nlinarith)⟩

/-- Lipschitz bound `|Ψ(u', w') - Ψ(u, w)| ≤ |u' - u| + 2 |w' - w|` on `0 ≤ w ≤ u` (`R05` L86). -/
lemma abs_perspPsi_sub_le {u u' w w' : ℝ} (hw0 : 0 ≤ w) (hwu : w ≤ u) (hw'0 : 0 ≤ w') (hw'u' : w' ≤ u') :
    |perspPsi u' w' - perspPsi u w| ≤ |u' - u| + 2 * |w' - w| := by
  have h00 : perspPsi 0 0 = 0 := by simp [perspPsi]
  by_cases hu : u = 0
  · subst hu
    have hw_eq : w = 0 := le_antisymm hwu hw0
    subst hw_eq; rw [h00, sub_zero, sub_zero, sub_zero]
    have hb := perspPsi_bounds hw'0 hw'u'
    rw [abs_of_nonneg hb.1, abs_of_nonneg (hw'0.trans hw'u')]; linarith [abs_nonneg w']
  · by_cases hu' : u' = 0
    · subst hu'
      have hw'_eq : w' = 0 := le_antisymm hw'u' hw'0
      subst hw'_eq; rw [h00, zero_sub, abs_neg, zero_sub, abs_neg, zero_sub, abs_neg]
      have hb := perspPsi_bounds hw0 hwu
      rw [abs_of_nonneg hb.1, abs_of_nonneg (hw0.trans hwu)]; linarith [abs_nonneg w]
    · have hu_pos : 0 < u := lt_of_le_of_ne (hw0.trans hwu) (Ne.symm hu)
      have hu'_pos : 0 < u' := lt_of_le_of_ne (hw'0.trans hw'u') (Ne.symm hu')
      simp only [perspPsi, hu', hu, ↓reduceIte]
      have hid : w' ^ 2 / u' - w ^ 2 / u =
          (w' - w) * (w' / u' + w / u) - (u' - u) * ((w' / u') * (w / u)) := by
        field_simp [hu_pos.ne', hu'_pos.ne']; ring
      rw [hid]
      have hr1 : 0 ≤ w' / u' ∧ w' / u' ≤ 1 := ⟨by positivity, (div_le_one hu'_pos).mpr hw'u'⟩
      have hr2 : 0 ≤ w / u ∧ w / u ≤ 1 := ⟨by positivity, (div_le_one hu_pos).mpr hwu⟩
      have h1 : |(w' - w) * (w' / u' + w / u)| ≤ 2 * |w' - w| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hr1.1 hr2.1)]; nlinarith [abs_nonneg (w' - w)]
      have h2 : |(u' - u) * ((w' / u') * (w / u))| ≤ |u' - u| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hr1.1 hr2.1)]
        exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul hr1.2 hr2.2 hr2.1 zero_le_one).trans_eq (mul_one 1))
      linarith [abs_sub ((w' - w) * (w' / u' + w / u)) ((u' - u) * ((w' / u') * (w / u)))]

end SmallParameterStandardMap.TwoPeak.R18
