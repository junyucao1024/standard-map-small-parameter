module

public import SmallParameterStandardMap.TwoPeak.R14
public import SmallParameterStandardMap.TwoPeak.R18.Step8c2a2_BLAndSymm

@[expose] public section

/-!
# `R18` Step 8c3a1: Integer-Rectangle Area Measure, Dyadic Axis Averaging & `axisEnt` Basics

Builds Part 1 of the `R14` (`213be80ddf508f7d`, L58–65) axis-cell entropy engine on an
integer-endpoint rectangle `[Y_lo, Y_hi) × [W_lo, W_hi)` equipped with scaled planar area
`rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens`:
1. `dyadicFloor`, `dyadicFloorSub`, `axisDyadicIco`, `dyadicFloor_add_eq`.
2. `axisAvg n g`, `axisEnt lam n g`, `measurable_axisAvg`, `axisAvg_bounds`, `axisAvg_mono`,
   `axisAvg_eq_subcell_avg`, `integral_rectAreaMeas_dyadicCells`, `integral_axisAvg_eq`.
3. `axisEnt_bounds`: `M log (M / C) ≤ axisEnt lam n g ≤ 0`.
4. `axisEnt_mono`: `n ≤ n' → axisEnt lam n g ≤ axisEnt lam n' g`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Scaled planar area measure on `[Y_lo, Y_hi) × [W_lo, W_hi)` with density `c_dens > 0`. -/
def rectAreaMeas (Y_lo Y_hi W_lo W_hi : ℤ) (c_dens : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal c_dens •
    ((volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))).prod (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))))

instance isFiniteMeasure_rectAreaMeas (Y_lo Y_hi W_lo W_hi : ℤ) (c_dens : ℝ) :
    IsFiniteMeasure (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) := by
  have _h1 : IsFiniteMeasure (volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have _h2 : IsFiniteMeasure (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  exact ⟨by
    unfold rectAreaMeas
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Depth-`n` dyadic cell index `M_n(y) = ⌊2^n y⌋ : ℤ` (`R14` L21). -/
def dyadicFloor (n : ℕ) (y : ℝ) : ℤ := ⌊(2 : ℝ) ^ n * y⌋

lemma measurable_dyadicFloor (n : ℕ) : Measurable (dyadicFloor n) :=
  Int.measurable_floor.comp (measurable_const.mul measurable_id)

/-- Sub-cell index in `Fin (2 ^ d)` for `⌊2^{n+d} y⌋` inside `⌊2^n y⌋`. -/
def dyadicFloorSub (n d : ℕ) (y : ℝ) : Fin (2 ^ d) :=
  ⟨min (2 ^ d - 1) (dyadicFloor (n + d) y - (2 ^ d : ℤ) * dyadicFloor n y).toNat,
    Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos d) Nat.zero_lt_one)⟩

lemma measurable_dyadicFloorSub (n d : ℕ) : Measurable (dyadicFloorSub n d) := by
  have hm_int : Measurable fun y : ℝ => dyadicFloor (n + d) y - (2 ^ d : ℤ) * dyadicFloor n y :=
    (measurable_dyadicFloor (n + d)).sub (measurable_const.mul (measurable_dyadicFloor n))
  let g : ℤ → Fin (2 ^ d) := fun z =>
    ⟨min (2 ^ d - 1) z.toNat, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos d) Nat.zero_lt_one)⟩
  exact (measurable_of_countable g).comp hm_int

/-- Depth-`n` dyadic interval `[k / 2^n, (k + 1) / 2^n)` for cell index `k : ℤ`. -/
def axisDyadicIco (n : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)

lemma axisDyadicIco_vol (n : ℕ) (k : ℤ) :
    volume (axisDyadicIco n k) = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [axisDyadicIco, Real.volume_Ico]
  congr 1; push_cast; field_simp [h2pos.ne']; ring

lemma measurableSet_axisDyadicIco (n : ℕ) (k : ℤ) : MeasurableSet (axisDyadicIco n k) :=
  measurableSet_Ico

lemma dyadicFloor_eq_iff {n : ℕ} {k : ℤ} {y : ℝ} :
    dyadicFloor n y = k ↔ y ∈ axisDyadicIco n k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  unfold dyadicFloor axisDyadicIco
  rw [Int.floor_eq_iff, mem_Ico, div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
  push_cast; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma dyadicFloor_add_eq (n d : ℕ) (y : ℝ) :
    dyadicFloor (n + d) y = (2 ^ d : ℤ) * dyadicFloor n y + ((dyadicFloorSub n d y).val : ℤ) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hlo : (dyadicFloor n y : ℝ) ≤ (2 : ℝ) ^ n * y := Int.floor_le _
  have hhi : (2 : ℝ) ^ n * y < (dyadicFloor n y : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul_lo : (((2 ^ d : ℤ) * dyadicFloor n y : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * y := by
    push_cast; rw [pow_add]; nlinarith
  have hmul_hi : (2 : ℝ) ^ (n + d) * y < (((2 ^ d : ℤ) * dyadicFloor n y + (2 ^ d : ℤ) : ℤ) : ℝ) := by
    push_cast; rw [pow_add]; nlinarith
  have hge : (2 ^ d : ℤ) * dyadicFloor n y ≤ dyadicFloor (n + d) y := Int.le_floor.mpr hmul_lo
  have hlt : dyadicFloor (n + d) y < (2 ^ d : ℤ) * dyadicFloor n y + (2 ^ d : ℤ) := Int.floor_lt.mpr hmul_hi
  set diff : ℤ := dyadicFloor (n + d) y - (2 ^ d : ℤ) * dyadicFloor n y
  have hdiff_nn : 0 ≤ diff := by omega
  have hdiff_lt_nat : diff.toNat < 2 ^ d := by
    have hlt_cast : diff < ((2 ^ d : ℕ) : ℤ) := by
      have : ((2 ^ d : ℕ) : ℤ) = (2 ^ d : ℤ) := by push_cast; rfl
      omega
    exact Int.toNat_lt hdiff_nn |>.mpr hlt_cast
  have hdiff_le : diff.toNat ≤ 2 ^ d - 1 := Nat.le_sub_one_of_lt hdiff_lt_nat
  simp only [dyadicFloorSub]
  change dyadicFloor (n + d) y = (2 ^ d : ℤ) * dyadicFloor n y + ((min (2 ^ d - 1) diff.toNat : ℕ) : ℤ)
  rw [min_eq_right hdiff_le, Int.toNat_of_nonneg hdiff_nn]; omega

/-- Depth-`n` dyadic cell average of `g : ℝ × ℝ → ℝ` along the first coordinate (`R14` L60). -/
def axisAvg (n : ℕ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 : ℝ) ^ n * ∫ t in axisDyadicIco n (dyadicFloor n p.1), g (t, p.2)

/-- Axis-cell entropy functional `E_n(g) = ∫ (P_n g) log (P_n g) dλ` (`R14` L62). -/
def axisEnt (lam : Measure (ℝ × ℝ)) (n : ℕ) (g : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, axisAvg n g p * Real.log (axisAvg n g p) ∂lam

lemma measurable_axisAvg {n : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (axisAvg n g) := by
  have hgen : ∀ (Φ : ℤ → ℝ → ℝ), (∀ k, Measurable (Φ k)) →
      Measurable fun p : ℝ × ℝ => Φ (dyadicFloor n p.1) p.2 := fun Φ hΦ => by
    have hdecomp : Measurable fun p : ℤ × ℝ => Φ p.1 p.2 := by
      intro s hs
      have heq : (fun p : ℤ × ℝ => Φ p.1 p.2) ⁻¹' s = ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ (Φ k ⁻¹' s) := by
        ext ⟨k, w⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (hΦ k hs)
    exact hdecomp.comp (((measurable_dyadicFloor n).comp measurable_fst).prodMk measurable_snd)
  exact hgen (fun k w => (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w)) fun k =>
    measurable_const.mul
      ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (axisDyadicIco n k))).measurable

lemma axisAvg_bounds {n : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (p : ℝ × ℝ) :
    0 ≤ axisAvg n g p ∧ axisAvg n g p ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have _hF : IsFiniteMeasure (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
    ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun t => g (t, p.2)) (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
    Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
  constructor
  · exact mul_nonneg h2pos.le (integral_nonneg fun t => hg0 _)
  · calc axisAvg n g p
        ≤ (2 : ℝ) ^ n * ∫ _t in axisDyadicIco n (dyadicFloor n p.1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (integral_mono hint (integrable_const 1) fun t => hg1 _) h2pos.le
      _ = (2 : ℝ) ^ n * (volume (axisDyadicIco n (dyadicFloor n p.1))).toReal := by
          simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
          rw [axisDyadicIco_vol, ENNReal.toReal_ofReal (inv_nonneg.mpr h2pos.le)]
      _ = 1 := mul_inv_cancel₀ h2pos.ne'

lemma axisAvg_mono {n : ℕ} {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁0 : ∀ p, 0 ≤ g₁ p) (hg₁1 : ∀ p, g₁ p ≤ 1) (hg₂0 : ∀ p, 0 ≤ g₂ p) (hg₂1 : ∀ p, g₂ p ≤ 1)
    (hle : ∀ p, g₁ p ≤ g₂ p) (p : ℝ × ℝ) :
    axisAvg n g₁ p ≤ axisAvg n g₂ p := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have _hF : IsFiniteMeasure (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
    ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
  have hi1 : Integrable (fun t => g₁ (t, p.2)) (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
    Integrable.of_bound (hg₁.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg₁0 _)]; exact hg₁1 _)
  have hi2 : Integrable (fun t => g₂ (t, p.2)) (volume.restrict (axisDyadicIco n (dyadicFloor n p.1))) :=
    Integrable.of_bound (hg₂.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg₂0 _)]; exact hg₂1 _)
  exact mul_le_mul_of_nonneg_left (integral_mono hi1 hi2 fun t => hle _) h2pos.le

/-- `axisAvg` decomposes over `2^d` equal-length subcells. -/
lemma axisAvg_eq_subcell_avg {n d : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (k : ℤ) (w : ℝ) :
    (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w) =
      ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (2 ^ d),
        ((2 : ℝ) ^ (n + d) * ∫ t in axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)), g (t, w)) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hpart : axisDyadicIco n k =
      ⋃ j ∈ (Finset.univ : Finset (Fin (2 ^ d))), axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)) := by
    ext t; simp only [mem_iUnion, Finset.mem_univ, iUnion_true, ← dyadicFloor_eq_iff]
    constructor
    · intro hk
      refine ⟨dyadicFloorSub n d t, ?_⟩
      rw [← hk]; exact dyadicFloor_add_eq n d t
    · rintro ⟨j, hj⟩
      have hlo : (((2 ^ d : ℤ) * k : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * t := by
        have h1 : (((2 ^ d : ℤ) * k + (j.val : ℤ) : ℤ) : ℝ) ≤ (2 : ℝ) ^ (n + d) * t := by
          rw [← hj]; exact Int.floor_le _
        push_cast at h1 ⊢; linarith [Nat.cast_nonneg (α := ℝ) j.val]
      have hhi : (2 : ℝ) ^ (n + d) * t < (((2 ^ d : ℤ) * k + (2 ^ d : ℤ) : ℤ) : ℝ) := by
        have h1 : (2 : ℝ) ^ (n + d) * t < (((2 ^ d : ℤ) * k + (j.val : ℤ) : ℤ) : ℝ) + 1 := by
          rw [← hj]; exact Int.lt_floor_add_one _
        have hjlt : (j.val : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.succ_le_of_lt j.isLt
        push_cast at h1 ⊢; linarith
      rw [dyadicFloor, Int.floor_eq_iff]; constructor
      · push_cast at hlo; rw [pow_add] at hlo; nlinarith
      · push_cast at hhi; rw [pow_add] at hhi; nlinarith
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (2 ^ d))) : Set (Fin (2 ^ d)))
      (fun j => axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ))) := by
    intro j₁ _ j₂ _ hne
    refine Set.disjoint_left.mpr fun t ht1 ht2 => hne ?_
    rw [← dyadicFloor_eq_iff] at ht1 ht2
    have heq : (2 ^ d : ℤ) * k + (j₁.val : ℤ) = (2 ^ d : ℤ) * k + (j₂.val : ℤ) := ht1.symm.trans ht2
    exact Fin.ext (by omega)
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ d))),
      IntegrableOn (fun t => g (t, w)) (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ))) volume := fun j _ => by
    have _hF : IsFiniteMeasure (volume.restrict (axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)))) :=
      ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
  rw [hpart, integral_biUnion_finset Finset.univ
      (fun j _ => measurableSet_axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ))) hdisj hint_j,
    ← Finset.mul_sum, ← mul_assoc, pow_add]
  congr 1; field_simp [h2d.ne']

/-- On an integer-endpoint rectangle `[Y_lo, Y_hi) × [W_lo, W_hi)`, integrating any function of
`(dyadicFloor n y, w)` reduces to a finite sum over `k ∈ Finset.Ico (Y_lo * 2^n) (Y_hi * 2^n)`. -/
lemma integral_rectAreaMeas_dyadicCells {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    (n : ℕ) (Φ : ℤ → ℝ → ℝ) (hΦ_meas : ∀ k, Measurable (Φ k))
    (hΦ_bdd : ∃ B : ℝ, ∀ k w, |Φ k w| ≤ B) :
    ∫ p, Φ (dyadicFloor n p.1) p.2 ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) =
      c_dens * ((2 : ℝ) ^ n)⁻¹ *
        ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
          ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ k w := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases hΦ_bdd with ⟨B, hB⟩
  have hΦ_pair : Measurable fun p : ℤ × ℝ => Φ p.1 p.2 := by
    intro s hs
    have heq : (fun p : ℤ × ℝ => Φ p.1 p.2) ⁻¹' s = ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ (Φ k ⁻¹' s) := by
      ext ⟨k, w⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (hΦ_meas k hs)
  have hΦ_m : Measurable fun p : ℝ × ℝ => Φ (dyadicFloor n p.1) p.2 :=
    hΦ_pair.comp (((measurable_dyadicFloor n).comp measurable_fst).prodMk measurable_snd)
  unfold rectAreaMeas
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  have _hF1 : IsFiniteMeasure (volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have _hF2 : IsFiniteMeasure (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ => Φ (dyadicFloor n p.1) p.2)
      ((volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))).prod (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ)))) :=
    Integrable.of_bound hΦ_m.aestronglyMeasurable B (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hB _ _)
  rw [integral_prod_symm _ hint_prod]
  have hpart : Ico (Y_lo : ℝ) (Y_hi : ℝ) =
      ⋃ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), axisDyadicIco n k := by
    ext y; simp only [mem_Ico, mem_iUnion, Finset.mem_Ico, ← dyadicFloor_eq_iff]
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨dyadicFloor n y, ⟨Int.le_floor.mpr (by push_cast; nlinarith), Int.floor_lt.mpr (by push_cast; nlinarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, hk_eq⟩
      have hlo : (k : ℝ) ≤ (2 : ℝ) ^ n * y := by rw [← hk_eq]; exact Int.floor_le _
      have hhi : (2 : ℝ) ^ n * y < (k : ℝ) + 1 := by rw [← hk_eq]; exact Int.lt_floor_add_one _
      have hk1R : (Y_lo : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk2R : (k : ℝ) + 1 ≤ (Y_hi : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast Int.add_one_le_of_lt hk2
      constructor <;> nlinarith
  have hdisj : Set.PairwiseDisjoint (Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)) : Set ℤ)
      (fun k => axisDyadicIco n k) := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun t ht1 ht2 => hne ?_
    rw [← dyadicFloor_eq_iff] at ht1 ht2; exact ht1.symm.trans ht2
  have hinner : ∀ w : ℝ, ∫ y in Ico (Y_lo : ℝ) (Y_hi : ℝ), Φ (dyadicFloor n y) w =
      ((2 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), Φ k w := fun w => by
    have hint_k : ∀ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
        IntegrableOn (fun y => Φ (dyadicFloor n y) w) (axisDyadicIco n k) volume := fun k _ => by
      have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco n k)) :=
        ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
      exact Integrable.of_bound ((hΦ_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) B
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hB _ _)
    rw [hpart, integral_biUnion_finset _ (fun k _ => measurableSet_axisDyadicIco n k) hdisj hint_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∫ y in axisDyadicIco n k, Φ (dyadicFloor n y) w = ∫ _y in axisDyadicIco n k, Φ k w :=
      setIntegral_congr_fun measurableSet_Ico fun y hy => by rw [dyadicFloor_eq_iff.mpr hy]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, axisDyadicIco_vol,
      ENNReal.toReal_ofReal (inv_nonneg.mpr h2n.le)]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ fun k _ =>
    Integrable.of_bound (hΦ_meas k).aestronglyMeasurable B (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hB _ _)]
  ring

/-- `axisAvg n` preserves the total integral on `rectAreaMeas`: `∫ axisAvg n g dλ = ∫ g dλ`. -/
lemma integral_axisAvg_eq {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    (n : ℕ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    ∫ p, axisAvg n g p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) =
      ∫ p, g p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let Φ : ℤ → ℝ → ℝ := fun k w => (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w)
  have hΦ_m : ∀ k, Measurable (Φ k) := fun k =>
    measurable_const.mul
      ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (axisDyadicIco n k))).measurable
  have hΦ_bdd : ∃ B : ℝ, ∀ k w, |Φ k w| ≤ B := ⟨1, fun k w => by
    have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco n k)) :=
      ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
    have hint : Integrable (fun t => g (t, w)) (volume.restrict (axisDyadicIco n k)) :=
      Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
    have hnn : 0 ≤ Φ k w := mul_nonneg h2n.le (integral_nonneg fun t => hg0 _)
    rw [abs_of_nonneg hnn]
    calc Φ k w ≤ (2 : ℝ) ^ n * ∫ _t in axisDyadicIco n k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (integral_mono hint (integrable_const 1) fun t => hg1 _) h2n.le
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
          simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
            axisDyadicIco_vol, ENNReal.toReal_ofReal (inv_nonneg.mpr h2n.le)]
      _ = 1 := mul_inv_cancel₀ h2n.ne'⟩
  have hlhs := integral_rectAreaMeas_dyadicCells (Y_lo := Y_lo) (Y_hi := Y_hi) (W_lo := W_lo) (W_hi := W_hi)
    hc n Φ hΦ_m hΦ_bdd
  have h_eq : ∫ p, axisAvg n g p ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) =
      ∫ p, Φ (dyadicFloor n p.1) p.2 ∂(rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) := rfl
  rw [h_eq, hlhs]
  unfold rectAreaMeas
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  have _hF1 : IsFiniteMeasure (volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have _hF2 : IsFiniteMeasure (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable g
      ((volume.restrict (Ico (Y_lo : ℝ) (Y_hi : ℝ))).prod (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ)))) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
  rw [integral_prod_symm _ hint_prod]
  have hpart : Ico (Y_lo : ℝ) (Y_hi : ℝ) =
      ⋃ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), axisDyadicIco n k := by
    ext y; simp only [mem_Ico, mem_iUnion, Finset.mem_Ico, ← dyadicFloor_eq_iff]
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨dyadicFloor n y, ⟨Int.le_floor.mpr (by push_cast; nlinarith), Int.floor_lt.mpr (by push_cast; nlinarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, hk_eq⟩
      have hlo : (k : ℝ) ≤ (2 : ℝ) ^ n * y := by rw [← hk_eq]; exact Int.floor_le _
      have hhi : (2 : ℝ) ^ n * y < (k : ℝ) + 1 := by rw [← hk_eq]; exact Int.lt_floor_add_one _
      have hk1R : (Y_lo : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk2R : (k : ℝ) + 1 ≤ (Y_hi : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast Int.add_one_le_of_lt hk2
      constructor <;> nlinarith
  have hdisj : Set.PairwiseDisjoint (Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)) : Set ℤ)
      (fun k => axisDyadicIco n k) := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun t ht1 ht2 => hne ?_
    rw [← dyadicFloor_eq_iff] at ht1 ht2; exact ht1.symm.trans ht2
  have hrhs_in : ∀ w : ℝ, ∫ y in Ico (Y_lo : ℝ) (Y_hi : ℝ), g (y, w) =
      ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)), ∫ t in axisDyadicIco n k, g (t, w) := fun w => by
    rw [hpart, integral_biUnion_finset _ (fun k _ => measurableSet_axisDyadicIco n k) hdisj fun k _ => by
      have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco n k)) :=
        ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
      exact Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)]
  simp_rw [hrhs_in]
  rw [integral_finsetSum _ fun k _ => by
    have hm1 : Measurable fun w => ∫ t in axisDyadicIco n k, g (t, w) :=
      ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (axisDyadicIco n k))).measurable
    exact Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun w => by
      have _hFk : IsFiniteMeasure (volume.restrict (axisDyadicIco n k)) :=
        ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
      have hint : Integrable (fun t => g (t, w)) (volume.restrict (axisDyadicIco n k)) :=
        Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
      have hnn : 0 ≤ ∫ t in axisDyadicIco n k, g (t, w) := integral_nonneg fun t => hg0 _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ∫ t in axisDyadicIco n k, g (t, w) ≤ ∫ _t in axisDyadicIco n k, (1 : ℝ) :=
            integral_mono hint (integrable_const 1) fun t => hg1 _
        _ = ((2 : ℝ) ^ n)⁻¹ := by
            simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
              axisDyadicIco_vol, ENNReal.toReal_ofReal (inv_nonneg.mpr h2n.le)]
        _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))]
  simp_rw [Φ, integral_const_mul, ← Finset.mul_sum]
  field_simp [h2n.ne']

lemma mul_log_abs_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |x * Real.log x| ≤ 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  have hnp : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
  rw [abs_of_nonpos hnp]
  have hlog : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx0
  have hrew : x * (x⁻¹ - 1) = 1 - x := by field_simp [hpos.ne']
  linarith

/-- **Bounds on `axisEnt` (`R14` L64)**: for `0 ≤ g ≤ 1` of mass `M = ∫ g dλ` and `λ(univ) ≤ C`,
`M log (M / C) ≤ axisEnt λ n g ≤ 0`. -/
lemma axisEnt_bounds {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens C : ℝ} (hc : 0 < c_dens) (hC : 0 < C)
    (hlamC : (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens univ).toReal ≤ C)
    (n : ℕ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    let lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
    let M := ∫ p, g p ∂lam
    M * Real.log (M / C) ≤ axisEnt lam n g ∧ axisEnt lam n g ≤ 0 := by
  intro lam M
  have havg_m : Measurable (axisAvg n g) := measurable_axisAvg hg
  have havg_bd : ∀ p, 0 ≤ axisAvg n g p ∧ axisAvg n g p ≤ 1 := axisAvg_bounds hg hg0 hg1
  have hint_E : Integrable (fun p => axisAvg n g p * Real.log (axisAvg n g p)) lam :=
    Integrable.of_bound (havg_m.mul (Real.measurable_log.comp havg_m)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (havg_bd p).1 (havg_bd p).2)
  have hint_A : Integrable (axisAvg n g) lam :=
    Integrable.of_bound havg_m.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (havg_bd p).1]; exact (havg_bd p).2)
  have hM_eq : ∫ p, axisAvg n g p ∂lam = M := integral_axisAvg_eq hc n hg hg0 hg1
  have hM_nn : 0 ≤ M := integral_nonneg hg0
  constructor
  · rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hae0 : ∀ᵐ p ∂lam, axisAvg n g p = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun p => (havg_bd p).1) hint_A).mp (hM_eq.trans hM0.symm)
      have hE0 : axisEnt lam n g = 0 := by
        unfold axisEnt
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun p hp => by dsimp only; rw [hp, zero_mul]),
          integral_zero]
      rw [← hM0, zero_mul, hE0]
    · set y := M / C
      have hy_pos : 0 < y := div_pos hM_pos hC
      have hpt : ∀ p, (Real.log y + 1) * axisAvg n g p - y ≤ axisAvg n g p * Real.log (axisAvg n g p) := fun p => by
        rcases eq_or_lt_of_le (havg_bd p).1 with hx0 | hx_pos
        · rw [← hx0]; simp; linarith
        · have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
          rw [Real.log_div hy_pos.ne' hx_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
          have hrew : axisAvg n g p * (y / axisAvg n g p - 1) = y - axisAvg n g p := by field_simp [hx_pos.ne']
          linarith
      have hint_lhs : Integrable (fun p => (Real.log y + 1) * axisAvg n g p - y) lam :=
        (hint_A.const_mul _).sub (integrable_const _)
      have hmono := integral_mono hint_lhs hint_E hpt
      rw [integral_sub (hint_A.const_mul _) (integrable_const _), integral_const_mul, hM_eq,
        integral_const, smul_eq_mul, Measure.real] at hmono
      have hyL : (lam univ).toReal * y ≤ M := by
        calc (lam univ).toReal * y ≤ C * y := mul_le_mul_of_nonneg_right hlamC hy_pos.le
          _ = M := mul_div_cancel₀ M hC.ne'
      unfold axisEnt; linarith
  · unfold axisEnt
    exact integral_nonpos fun p => mul_nonpos_of_nonneg_of_nonpos (havg_bd p).1
      (Real.log_nonpos (havg_bd p).1 (havg_bd p).2)

/-- **Monotonicity of `axisEnt` under refinement (`R14` L64)**: `n ≤ n' → axisEnt λ n g ≤ axisEnt λ n' g`. -/
lemma axisEnt_mono {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    {n n' : ℕ} (hnn' : n ≤ n') {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    axisEnt (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) n g ≤
      axisEnt (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) n' g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnn'
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  let Φ₁ : ℤ → ℝ → ℝ := fun k w =>
    let x := (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w)
    x * Real.log x
  let Φ₂ : ℤ → ℝ → ℝ := fun k w =>
    let x := (2 : ℝ) ^ (n + d) * ∫ t in axisDyadicIco (n + d) k, g (t, w)
    x * Real.log x
  have havg_bd_cell : ∀ (m : ℕ) (k : ℤ) (w : ℝ),
      0 ≤ (2 : ℝ) ^ m * ∫ t in axisDyadicIco m k, g (t, w) ∧
      (2 : ℝ) ^ m * ∫ t in axisDyadicIco m k, g (t, w) ≤ 1 := fun m k w => by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have _hFm : IsFiniteMeasure (volume.restrict (axisDyadicIco m k)) :=
      ⟨by rw [Measure.restrict_apply_univ, axisDyadicIco_vol]; exact ENNReal.ofReal_lt_top⟩
    have hint : Integrable (fun t => g (t, w)) (volume.restrict (axisDyadicIco m k)) :=
      Integrable.of_bound (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
    refine ⟨mul_nonneg h2m.le (integral_nonneg fun t => hg0 _), ?_⟩
    calc (2 : ℝ) ^ m * ∫ t in axisDyadicIco m k, g (t, w)
        ≤ (2 : ℝ) ^ m * ∫ _t in axisDyadicIco m k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (integral_mono hint (integrable_const 1) fun t => hg1 _) h2m.le
      _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ := by
          simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
            axisDyadicIco_vol, ENNReal.toReal_ofReal (inv_nonneg.mpr h2m.le)]
      _ = 1 := mul_inv_cancel₀ h2m.ne'
  have hΦ₁_m : ∀ k, Measurable (Φ₁ k) := fun k => by
    have hm : Measurable fun w => (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w) :=
      measurable_const.mul
        ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (axisDyadicIco n k))).measurable
    exact hm.mul (Real.measurable_log.comp hm)
  have hΦ₂_m : ∀ k, Measurable (Φ₂ k) := fun k => by
    have hm : Measurable fun w => (2 : ℝ) ^ (n + d) * ∫ t in axisDyadicIco (n + d) k, g (t, w) :=
      measurable_const.mul
        ((hg.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (axisDyadicIco (n + d) k))).measurable
    exact hm.mul (Real.measurable_log.comp hm)
  have hE1 : axisEnt (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) n g =
      c_dens * ((2 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
        ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₁ k w :=
    integral_rectAreaMeas_dyadicCells hc n Φ₁ hΦ₁_m
      ⟨1, fun k w => mul_log_abs_le_one (havg_bd_cell n k w).1 (havg_bd_cell n k w).2⟩
  have hE2 : axisEnt (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) (n + d) g =
      c_dens * ((2 : ℝ) ^ (n + d))⁻¹ * ∑ k' ∈ Finset.Ico (Y_lo * (2 ^ (n + d) : ℤ)) (Y_hi * (2 ^ (n + d) : ℤ)),
        ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₂ k' w :=
    integral_rectAreaMeas_dyadicCells hc (n + d) Φ₂ hΦ₂_m
      ⟨1, fun k w => mul_log_abs_le_one (havg_bd_cell (n + d) k w).1 (havg_bd_cell (n + d) k w).2⟩
  have hjensen : ∀ (k : ℤ) (w : ℝ),
      Φ₁ k w ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (2 ^ d), Φ₂ ((2 ^ d : ℤ) * k + (j.val : ℤ)) w := fun k w => by
    let x_j : Fin (2 ^ d) → ℝ := fun j =>
      (2 : ℝ) ^ (n + d) * ∫ t in axisDyadicIco (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)), g (t, w)
    let x_avg : ℝ := (2 : ℝ) ^ n * ∫ t in axisDyadicIco n k, g (t, w)
    have havg : x_avg = ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (2 ^ d), x_j j := axisAvg_eq_subcell_avg hg hg0 hg1 k w
    have hsum_x : ∑ j : Fin (2 ^ d), x_j j = (2 : ℝ) ^ d * x_avg := by
      rw [havg, ← mul_assoc, mul_inv_cancel₀ h2d.ne', one_mul]
    have hls := finset_log_sum_ineq (Finset.univ : Finset (Fin (2 ^ d))) x_j (fun _ => ((2 : ℝ) ^ d)⁻¹)
      (fun j _ => (havg_bd_cell (n + d) _ w).1) (fun _ _ => inv_pos.mpr h2d)
    have hq_sum : ∑ _j : Fin (2 ^ d), ((2 : ℝ) ^ d)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact mul_inv_cancel₀ h2d.ne'
    rw [hsum_x, hq_sum, div_one] at hls
    have hterm_eq : ∀ j : Fin (2 ^ d), x_j j * Real.log (x_j j / ((2 : ℝ) ^ d)⁻¹) =
        x_j j * Real.log (x_j j) + x_j j * Real.log ((2 : ℝ) ^ d) := fun j => by
      rcases eq_or_lt_of_le (havg_bd_cell (n + d) ((2 ^ d : ℤ) * k + (j.val : ℤ)) w).1 with hx0 | hx_pos
      · have : x_j j = 0 := hx0.symm; simp [this]
      · rw [div_inv_eq_mul, Real.log_mul hx_pos.ne' h2d.ne']; ring
    simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_x] at hls
    rcases eq_or_lt_of_le (havg_bd_cell n k w).1 with h0 | hpos
    · have hxa0 : x_avg = 0 := h0.symm
      have hall0 : ∀ j : Fin (2 ^ d), x_j j = 0 := fun j => by
        by_contra hne
        have hpos_j : 0 < x_j j := lt_of_le_of_ne (havg_bd_cell (n + d) _ w).1 (Ne.symm hne)
        have hsum_pos : 0 < ∑ i : Fin (2 ^ d), x_j i :=
          lt_of_lt_of_le hpos_j (Finset.single_le_sum (f := x_j)
            (fun i _ => (havg_bd_cell (n + d) ((2 ^ d : ℤ) * k + (i.val : ℤ)) w).1) (Finset.mem_univ j))
        rw [hsum_x, hxa0, mul_zero] at hsum_pos; exact lt_irrefl 0 hsum_pos
      change x_avg * Real.log x_avg ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ j, x_j j * Real.log (x_j j)
      simp [hxa0, hall0]
    · rw [Real.log_mul h2d.ne' hpos.ne'] at hls
      have hmul : (2 : ℝ) ^ d * (x_avg * Real.log x_avg) ≤ ∑ j : Fin (2 ^ d), x_j j * Real.log (x_j j) := by linarith
      have h1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h2d.le)
      rw [← mul_assoc, inv_mul_cancel₀ h2d.ne', one_mul] at h1
      exact h1
  have hsum_bi : ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
      ∑ j : Fin (2 ^ d), ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₂ ((2 ^ d : ℤ) * k + (j.val : ℤ)) w =
      ∑ k' ∈ Finset.Ico (Y_lo * (2 ^ (n + d) : ℤ)) (Y_hi * (2 ^ (n + d) : ℤ)),
        ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₂ k' w := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (2 ^ d : ℤ) * p.1 + (p.2.val : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨k, j⟩ hp
      have hk := Finset.mem_Ico.mp (Finset.mem_product.mp hp).1
      rw [Finset.mem_Ico, pow_add]
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      have hj_lt : (j.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j.isLt
      have hj_nn : (0 : ℤ) ≤ (j.val : ℤ) := Nat.cast_nonneg _
      constructor <;> nlinarith
    · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
      dsimp only at heq
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      have h1 : (j₁.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j₁.isLt
      have h2 : (j₂.val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast j₂.isLt
      have hk : k₁ = k₂ := by nlinarith
      subst hk
      have hj_eq : (j₁.val : ℤ) = (j₂.val : ℤ) := by linarith
      exact Prod.ext rfl (Fin.ext (Int.ofNat.inj hj_eq))
    · intro k' hk'
      rw [Finset.mem_Ico] at hk'
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      let q : ℤ := k' / (2 ^ d : ℤ)
      let r_int : ℤ := k' % (2 ^ d : ℤ)
      have hr_nn : 0 ≤ r_int := Int.emod_nonneg k' h2d_pos.ne'
      have hr_lt : r_int < ((2 ^ d : ℕ) : ℤ) := by
        have h1 : r_int < (2 ^ d : ℤ) := Int.emod_lt_of_pos k' h2d_pos
        simpa using h1
      have hdiv_eq : (2 ^ d : ℤ) * q + r_int = k' := Int.mul_ediv_add_emod k' (2 ^ d : ℤ)
      refine ⟨(q, ⟨r_int.toNat, Int.toNat_lt hr_nn |>.mpr hr_lt⟩),
        Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, Finset.mem_univ _⟩, ?_⟩
      · rw [pow_add] at hk'
        have hr_lt' : r_int < (2 ^ d : ℤ) := Int.emod_lt_of_pos k' h2d_pos
        constructor <;> nlinarith
      · simp only [Int.toNat_of_nonneg hr_nn]; exact hdiv_eq
  rw [hE1, hE2]
  have _hF2 : IsFiniteMeasure (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hstep : ∑ k ∈ Finset.Ico (Y_lo * (2 ^ n : ℤ)) (Y_hi * (2 ^ n : ℤ)),
      ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₁ k w ≤
      ((2 : ℝ) ^ d)⁻¹ * ∑ k' ∈ Finset.Ico (Y_lo * (2 ^ (n + d) : ℤ)) (Y_hi * (2 ^ (n + d) : ℤ)),
        ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₂ k' w := by
    rw [← hsum_bi, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hi1 : Integrable (Φ₁ k) (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) :=
      Integrable.of_bound (hΦ₁_m k).aestronglyMeasurable 1 (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (havg_bd_cell n k w).1 (havg_bd_cell n k w).2)
    have hi2 : ∀ j : Fin (2 ^ d), Integrable (Φ₂ ((2 ^ d : ℤ) * k + (j.val : ℤ)))
        (volume.restrict (Ico (W_lo : ℝ) (W_hi : ℝ))) := fun j =>
      Integrable.of_bound (hΦ₂_m _).aestronglyMeasurable 1 (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]; exact mul_log_abs_le_one (havg_bd_cell (n + d) _ w).1 (havg_bd_cell (n + d) _ w).2)
    calc ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₁ k w
        ≤ ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ),
            ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (2 ^ d), Φ₂ ((2 ^ d : ℤ) * k + (j.val : ℤ)) w :=
          integral_mono hi1 ((integrable_finsetSum _ fun j _ => hi2 j).const_mul _) (hjensen k)
      _ = ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (2 ^ d),
            ∫ w in Ico (W_lo : ℝ) (W_hi : ℝ), Φ₂ ((2 ^ d : ℤ) * k + (j.val : ℤ)) w := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hi2 j]
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ c_dens * ((2 : ℝ) ^ n)⁻¹)
  have hpow : c_dens * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ d)⁻¹ = c_dens * ((2 : ℝ) ^ (n + d))⁻¹ := by
    rw [pow_add, mul_inv]; ring
  rwa [← mul_assoc, hpow] at hmul

end

end SmallParameterStandardMap.TwoPeak.R18
