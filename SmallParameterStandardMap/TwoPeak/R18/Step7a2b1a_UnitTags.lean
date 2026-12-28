module

public import SmallParameterStandardMap.Excursions.R05
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# `R18` Step 7a2b1a: Unit-Vector Direction Sectors & Fine Tags (`R05` L65–66)

Defines the 4 signed coordinate-axis sectors `unitSector e : Fin 4` refining `peakCoordAxis e`
and fine direction tags `unitTag K e : Fin 4 × Fin (K + 1)` with representative determinant
`unitTagDet K tag ∈ [1/√2, 1]`, proving:
- `unitSectorAxis (unitSector e) = peakCoordAxis e`,
- `norm2 (e₁ - e₂) ≤ 4 / (K + 1)` whenever `unitTag K e₁ = unitTag K e₂` for unit vectors `e₁, e₂`,
- `|det2 e (peakCoordAxis e) - unitTagDet K (unitTag K e)| ≤ 4 / (K + 1)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology

/-- Four signed coordinate-axis sectors refining `peakCoordAxis e`. -/
noncomputable def unitSector (e : ℝ × ℝ) : Fin 4 :=
  if |e.2| ≤ |e.1| then
    if 0 ≤ e.1 then 0 else 1
  else
    if 0 ≤ e.2 then 2 else 3

/-- Signed coordinate unit vector associated to sector `s : Fin 4`. -/
def unitSectorAxis : Fin 4 → ℝ × ℝ
  | 0 => (0, 1)
  | 1 => (0, -1)
  | 2 => (-1, 0)
  | 3 => (1, 0)

/-- Sign of the active coordinate axis in sector `s : Fin 4`. -/
def unitSectorSign : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

/-- Minor coordinate of `e` within sector `s` (`e.2` for vertical axes, `e.1` for horizontal axes). -/
def unitSectorMinor (s : Fin 4) (e : ℝ × ℝ) : ℝ :=
  if s = 0 ∨ s = 1 then e.2 else e.1

/-- Quantized bin index in `Fin (K + 1)` for `u ∈ [-1, 1]`. -/
noncomputable def unitTagIdx (K : ℕ) (u : ℝ) : Fin (K + 1) :=
  ⟨min K (Nat.floor (((u + 1) / 2) * ((K + 1 : ℕ) : ℝ))), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Combined direction tag `(sector, fine bin) : Fin 4 × Fin (K + 1)`. -/
noncomputable def unitTag (K : ℕ) (e : ℝ × ℝ) : Fin 4 × Fin (K + 1) :=
  let s := unitSector e
  (s, unitTagIdx K (unitSectorMinor s e))

/-- Midpoint of minor-coordinate bin `j : Fin (K + 1)` in `[-1, 1]`. -/
noncomputable def unitTagMid (K : ℕ) (j : Fin (K + 1)) : ℝ :=
  -1 + (2 * (j : ℝ) + 1) / ((K + 1 : ℕ) : ℝ)

/-- Representative determinant `d₀ ∈ [1/√2, 1]` attached to tag `tag : Fin 4 × Fin (K + 1)`. -/
noncomputable def unitTagDet (K : ℕ) (tag : Fin 4 × Fin (K + 1)) : ℝ :=
  max (Real.sqrt 2)⁻¹ (Real.sqrt (max 0 (1 - (unitTagMid K tag.2) ^ 2)))

lemma unitSectorAxis_eq_peakCoordAxis (e : ℝ × ℝ) :
    unitSectorAxis (unitSector e) = peakCoordAxis e := by
  unfold unitSector peakCoordAxis
  split_ifs <;> rfl

lemma measurable_unitSector : Measurable unitSector := by
  unfold unitSector
  refine Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst.norm) ?_ ?_
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const measurable_const

lemma measurable_unitTagIdx (K : ℕ) : Measurable (unitTagIdx K) := by
  have hfl : Measurable fun u : ℝ => min K (Nat.floor (((u + 1) / 2) * ((K + 1 : ℕ) : ℝ))) :=
    measurable_const.min (Nat.measurable_floor.comp (((measurable_id.add measurable_const).div_const 2).mul_const _))
  refine measurable_to_countable' fun j => ?_
  have heq : unitTagIdx K ⁻¹' {j} =
      (fun u : ℝ => min K (Nat.floor (((u + 1) / 2) * ((K + 1 : ℕ) : ℝ)))) ⁻¹' {j.1} := by
    ext u; simp [unitTagIdx, Fin.ext_iff]
  rw [heq]; exact hfl (measurableSet_singleton j.1)

lemma measurable_unitTag (K : ℕ) : Measurable (unitTag K) := by
  refine measurable_unitSector.prodMk ?_
  refine (measurable_unitTagIdx K).comp ?_
  unfold unitSectorMinor
  exact Measurable.ite ((measurable_unitSector (measurableSet_singleton 0)).union
    (measurable_unitSector (measurableSet_singleton 1))) measurable_snd measurable_fst

lemma unitTagDet_bounds (K : ℕ) (tag : Fin 4 × Fin (K + 1)) :
    (Real.sqrt 2)⁻¹ ≤ unitTagDet K tag ∧ unitTagDet K tag ≤ 1 := by
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact inv_le_one_of_one_le₀ h1
  · rw [Real.sqrt_le_one]
    exact max_le zero_le_one (by linarith [sq_nonneg (unitTagMid K tag.2)])

private lemma unitTagIdx_dist_mid {K : ℕ} {u : ℝ} (hu : |u| ≤ 1) :
    |u - unitTagMid K (unitTagIdx K u)| ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
  set M : ℝ := ((K + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  set t : ℝ := ((u + 1) / 2) * M
  have ht0 : 0 ≤ t := mul_nonneg (by linarith [(abs_le.mp hu).1]) hM_pos.le
  have htM : t ≤ M := mul_le_of_le_one_left hM_pos.le (by linarith [(abs_le.mp hu).2])
  set j : ℕ := min K (Nat.floor t)
  have hj_le_t : (j : ℝ) ≤ t := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le ht0)
  have ht_le_j1 : t ≤ (j : ℝ) + 1 := by
    by_cases hlt : Nat.floor t < K
    · rw [show j = Nat.floor t from min_eq_right hlt.le]; exact (Nat.lt_floor_add_one t).le
    · rw [show j = K from min_eq_left (not_lt.mp hlt)]; simpa [M] using htM
  have hmid : unitTagMid K (unitTagIdx K u) = -1 + (2 * (j : ℝ) + 1) / M := rfl
  have hu_eq : u = -1 + 2 * t / M := by dsimp only [t]; field_simp [hM_pos.ne']; ring
  have hdiff : u - unitTagMid K (unitTagIdx K u) = (2 * t - (2 * (j : ℝ) + 1)) / M := by
    rw [hmid, hu_eq]; ring
  rw [hdiff, abs_le]
  constructor
  · have h1 : (-1 : ℝ) / M ≤ (2 * t - (2 * (j : ℝ) + 1)) / M :=
      div_le_div_of_nonneg_right (by linarith) hM_pos.le
    rwa [neg_div] at h1
  · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le

private lemma unitSector_major_eq {e : ℝ × ℝ} (he : normSq2 e = 1) :
    let s := unitSector e
    let u := unitSectorMinor s e
    |u| ≤ 1 ∧ det2 e (unitSectorAxis s) = Real.sqrt (1 - u ^ 2) ∧
      (Real.sqrt 2)⁻¹ ≤ Real.sqrt (1 - u ^ 2) := by
  have he_sq : e.1 ^ 2 + e.2 ^ 2 = 1 := he
  have hbd := det2_peakCoordAxis_bounds he
  rw [← unitSectorAxis_eq_peakCoordAxis] at hbd
  have h1 : |e.1| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]; linarith [sq_nonneg e.2]
  have h2 : |e.2| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]; linarith [sq_nonneg e.1]
  have heq : det2 e (unitSectorAxis (unitSector e)) = Real.sqrt (1 - (unitSectorMinor (unitSector e) e) ^ 2) := by
    unfold unitSector unitSectorAxis unitSectorMinor
    by_cases h12 : |e.2| ≤ |e.1|
    · by_cases hp : 0 ≤ e.1
      · simp only [h12, hp, ↓reduceIte, true_or, det2]
        rw [show 1 - e.2 ^ 2 = e.1 ^ 2 by linarith, Real.sqrt_sq hp]; ring
      · push Not at hp
        simp only [h12, not_le_of_gt hp, ↓reduceIte, or_true, det2]
        rw [show 1 - e.2 ^ 2 = (-e.1) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; ring
    · push Not at h12
      by_cases hp : 0 ≤ e.2
      · simp only [not_le_of_gt h12, hp, ↓reduceIte, Fin.reduceEq, or_self, det2]
        rw [show 1 - e.1 ^ 2 = e.2 ^ 2 by linarith, Real.sqrt_sq hp]; ring
      · push Not at hp
        simp only [not_le_of_gt h12, not_le_of_gt hp, ↓reduceIte, Fin.reduceEq, or_self, det2]
        rw [show 1 - e.1 ^ 2 = (-e.2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; ring
  refine ⟨?_, heq, heq ▸ hbd.1⟩
  unfold unitSectorMinor; split_ifs <;> assumption

private lemma unitSector_sign_extract {e : ℝ × ℝ} :
    (unitSector e = 0 → 0 ≤ e.1) ∧
    (unitSector e = 1 → e.1 < 0) ∧
    (unitSector e = 2 → 0 ≤ e.2) ∧
    (unitSector e = 3 → e.2 < 0) := by
  unfold unitSector
  split_ifs with h12 hp1 hp2
  · exact ⟨fun _ => hp1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => not_le.mp hp1, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hp2, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => not_le.mp hp2⟩

/-- Two unit vectors with the same `unitTag K` differ by at most `4 / (K + 1)` in Euclidean norm,
and their determinant `det2 e (peakCoordAxis e)` agrees with `unitTagDet K` to within `4 / (K + 1)`. -/
lemma unitTag_norm2_and_det_bounds {K : ℕ} {e₁ e₂ : ℝ × ℝ}
    (he₁ : normSq2 e₁ = 1) (he₂ : normSq2 e₂ = 1) (htag : unitTag K e₁ = unitTag K e₂) :
    norm2 (e₁ - e₂) ≤ 4 / ((K + 1 : ℕ) : ℝ) ∧
    |det2 e₁ (peakCoordAxis e₁) - unitTagDet K (unitTag K e₁)| ≤ 4 / ((K + 1 : ℕ) : ℝ) := by
  set M : ℝ := ((K + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hsqrt2_pos
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hinv_add : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt2_pos.ne']; linarith
  have hs_eq : unitSector e₁ = unitSector e₂ := congrArg Prod.fst htag
  have hj_eq : unitTagIdx K (unitSectorMinor (unitSector e₁) e₁) =
      unitTagIdx K (unitSectorMinor (unitSector e₂) e₂) := congrArg Prod.snd htag
  obtain ⟨hu₁, hdet₁, hge₁⟩ := unitSector_major_eq he₁
  obtain ⟨hu₂, hdet₂, hge₂⟩ := unitSector_major_eq he₂
  set u₁ := unitSectorMinor (unitSector e₁) e₁
  set u₂ := unitSectorMinor (unitSector e₂) e₂
  set u_m := unitTagMid K (unitTagIdx K u₁)
  have hd1 : |u₁ - u_m| ≤ 1 / M := unitTagIdx_dist_mid hu₁
  have hd2 : |u₂ - u_m| ≤ 1 / M := by dsimp only [u_m]; rw [hj_eq]; exact unitTagIdx_dist_mid hu₂
  have hu_diff : |u₁ - u₂| ≤ 2 / M := by
    calc |u₁ - u₂| = |(u₁ - u_m) - (u₂ - u_m)| := by ring_nf
      _ ≤ |u₁ - u_m| + |u₂ - u_m| := abs_sub _ _
      _ ≤ 1 / M + 1 / M := add_le_add hd1 hd2
      _ = 2 / M := by ring
  set a₁ := Real.sqrt (1 - u₁ ^ 2)
  set a₂ := Real.sqrt (1 - u₂ ^ 2)
  have hu₁_sq : u₁ ^ 2 ≤ 1 := by rw [← sq_abs u₁]; exact pow_le_one₀ (abs_nonneg _) hu₁
  have hu₂_sq : u₂ ^ 2 ≤ 1 := by rw [← sq_abs u₂]; exact pow_le_one₀ (abs_nonneg _) hu₂
  have ha₁_sq : a₁ ^ 2 = 1 - u₁ ^ 2 := Real.sq_sqrt (by linarith)
  have ha₂_sq : a₂ ^ 2 = 1 - u₂ ^ 2 := Real.sq_sqrt (by linarith)
  have ha_sum_ge : Real.sqrt 2 ≤ a₁ + a₂ := by linarith
  have ha_diff : |a₁ - a₂| ≤ 2 * Real.sqrt 2 / M := by
    have hprod : |a₁ - a₂| * (a₁ + a₂) = |u₁ - u₂| * |u₁ + u₂| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ a₁ + a₂), ← abs_mul, ← abs_mul]
      have : (a₁ - a₂) * (a₁ + a₂) = -((u₁ - u₂) * (u₁ + u₂)) := by nlinarith [ha₁_sq, ha₂_sq]
      rw [this, abs_neg]
    have hu_sum : |u₁ + u₂| ≤ 2 := (abs_add_le u₁ u₂).trans (by linarith)
    have hle1 : |a₁ - a₂| * Real.sqrt 2 ≤ 4 / M := by
      calc |a₁ - a₂| * Real.sqrt 2 ≤ |a₁ - a₂| * (a₁ + a₂) :=
            mul_le_mul_of_nonneg_left ha_sum_ge (abs_nonneg _)
        _ = |u₁ - u₂| * |u₁ + u₂| := hprod
        _ ≤ (2 / M) * 2 := mul_le_mul hu_diff hu_sum (abs_nonneg _) (by positivity)
        _ = 4 / M := by ring
    have hsq2 : 4 / (M * Real.sqrt 2) = 2 * Real.sqrt 2 / M := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hM_pos.ne', hsqrt2_pos.ne']; nlinarith
    rw [← hsq2, le_div_iff₀ (mul_pos hM_pos hsqrt2_pos)]
    have hmul : |a₁ - a₂| * Real.sqrt 2 * M ≤ 4 := by
      have := mul_le_mul_of_nonneg_right hle1 hM_pos.le
      rwa [div_mul_cancel₀ _ hM_pos.ne'] at this
    linarith
  have hnorm_sq : normSq2 (e₁ - e₂) = (u₁ - u₂) ^ 2 + (a₁ - a₂) ^ 2 := by
    have hsame : ∀ s : Fin 4, unitSector e₁ = s → unitSector e₂ = s →
        normSq2 (e₁ - e₂) = (u₁ - u₂) ^ 2 + (a₁ - a₂) ^ 2 := fun s h1 h2 => by
      have hhe₁ : e₁.1 ^ 2 + e₁.2 ^ 2 = 1 := he₁
      have hhe₂ : e₂.1 ^ 2 + e₂.2 ^ 2 = 1 := he₂
      fin_cases s
      · have hp1 := unitSector_sign_extract.1 h1
        have hp2 := unitSector_sign_extract.1 h2
        have hu1e : u₁ = e₁.2 := by dsimp only [u₁, unitSectorMinor]; rw [h1]; simp
        have hu2e : u₂ = e₂.2 := by dsimp only [u₂, unitSectorMinor]; rw [h2]; simp
        have ha1e : a₁ = e₁.1 := by dsimp only [a₁]; rw [hu1e, show 1 - e₁.2 ^ 2 = e₁.1 ^ 2 by linarith, Real.sqrt_sq hp1]
        have ha2e : a₂ = e₂.1 := by dsimp only [a₂]; rw [hu2e, show 1 - e₂.2 ^ 2 = e₂.1 ^ 2 by linarith, Real.sqrt_sq hp2]
        rw [hu1e, hu2e, ha1e, ha2e]; dsimp [normSq2]; ring
      · have hp1 := unitSector_sign_extract.2.1 h1
        have hp2 := unitSector_sign_extract.2.1 h2
        have hu1e : u₁ = e₁.2 := by dsimp only [u₁, unitSectorMinor]; rw [h1]; simp
        have hu2e : u₂ = e₂.2 := by dsimp only [u₂, unitSectorMinor]; rw [h2]; simp
        have ha1e : a₁ = -e₁.1 := by dsimp only [a₁]; rw [hu1e, show 1 - e₁.2 ^ 2 = (-e₁.1) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        have ha2e : a₂ = -e₂.1 := by dsimp only [a₂]; rw [hu2e, show 1 - e₂.2 ^ 2 = (-e₂.1) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        rw [hu1e, hu2e, ha1e, ha2e]; dsimp [normSq2]; ring
      · have hp1 := unitSector_sign_extract.2.2.1 h1
        have hp2 := unitSector_sign_extract.2.2.1 h2
        have hu1e : u₁ = e₁.1 := by dsimp only [u₁, unitSectorMinor]; rw [h1]; simp
        have hu2e : u₂ = e₂.1 := by dsimp only [u₂, unitSectorMinor]; rw [h2]; simp
        have ha1e : a₁ = e₁.2 := by dsimp only [a₁]; rw [hu1e, show 1 - e₁.1 ^ 2 = e₁.2 ^ 2 by linarith, Real.sqrt_sq hp1]
        have ha2e : a₂ = e₂.2 := by dsimp only [a₂]; rw [hu2e, show 1 - e₂.1 ^ 2 = e₂.2 ^ 2 by linarith, Real.sqrt_sq hp2]
        rw [hu1e, hu2e, ha1e, ha2e]; rfl
      · have hp1 := unitSector_sign_extract.2.2.2 h1
        have hp2 := unitSector_sign_extract.2.2.2 h2
        have hu1e : u₁ = e₁.1 := by dsimp only [u₁, unitSectorMinor]; rw [h1]; simp
        have hu2e : u₂ = e₂.1 := by dsimp only [u₂, unitSectorMinor]; rw [h2]; simp
        have ha1e : a₁ = -e₁.2 := by dsimp only [a₁]; rw [hu1e, show 1 - e₁.1 ^ 2 = (-e₁.2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        have ha2e : a₂ = -e₂.2 := by dsimp only [a₂]; rw [hu2e, show 1 - e₂.1 ^ 2 = (-e₂.2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        rw [hu1e, hu2e, ha1e, ha2e]; dsimp [normSq2]; ring
    exact hsame (unitSector e₁) rfl hs_eq.symm
  constructor
  · rw [norm2, hnorm_sq]
    have hsq1 : (u₁ - u₂) ^ 2 ≤ 4 / M ^ 2 := by
      calc (u₁ - u₂) ^ 2 = |u₁ - u₂| ^ 2 := (sq_abs _).symm
        _ ≤ (2 / M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_diff 2
        _ = 4 / M ^ 2 := by ring
    have hsq2 : (a₁ - a₂) ^ 2 ≤ 8 / M ^ 2 := by
      calc (a₁ - a₂) ^ 2 = |a₁ - a₂| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * Real.sqrt 2 / M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_diff 2
        _ = 8 / M ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have htot : (u₁ - u₂) ^ 2 + (a₁ - a₂) ^ 2 ≤ (4 / M) ^ 2 := by
      have h4 : (4 / M) ^ 2 = 16 / M ^ 2 := by ring
      have hadd : (4 : ℝ) / M ^ 2 + 8 / M ^ 2 = 12 / M ^ 2 := by ring
      have h12 : (12 : ℝ) / M ^ 2 ≤ 16 / M ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg M)
      rw [h4]; linarith
    exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity))
  · rw [← unitSectorAxis_eq_peakCoordAxis, hdet₁]
    set d₀ := unitTagDet K (unitTag K e₁)
    have hd₀_ge : (Real.sqrt 2)⁻¹ ≤ d₀ := (unitTagDet_bounds K _).1
    have hmid_le : |u_m| ≤ 1 := by
      dsimp only [u_m, unitTagMid]
      have hj_le : ((unitTagIdx K u₁ : ℕ) : ℝ) + 1 ≤ M := by
        dsimp only [M]; norm_cast; exact Nat.succ_le_of_lt (unitTagIdx K u₁).isLt
      have hj_nn : (0 : ℝ) ≤ (unitTagIdx K u₁ : ℕ) := Nat.cast_nonneg _
      rw [abs_le]; constructor
      · have : (0 : ℝ) ≤ (2 * ((unitTagIdx K u₁ : ℕ) : ℝ) + 1) / M := by positivity
        linarith
      · have : (2 * ((unitTagIdx K u₁ : ℕ) : ℝ) + 1) / M ≤ 2 := by
          rw [div_le_iff₀ hM_pos]; linarith
        linarith
    have hum_sq_le : u_m ^ 2 ≤ 1 := by rw [← sq_abs u_m]; exact pow_le_one₀ (abs_nonneg _) hmid_le
    have hum_sq : |(1 - u₁ ^ 2) - (1 - u_m ^ 2)| ≤ 2 / M := by
      have : (1 - u₁ ^ 2) - (1 - u_m ^ 2) = -(u₁ - u_m) * (u₁ + u_m) := by ring
      rw [this, abs_mul, abs_neg]
      have hsum : |u₁ + u_m| ≤ 2 := (abs_add_le u₁ u_m).trans (by linarith)
      calc |u₁ - u_m| * |u₁ + u_m| ≤ (1 / M) * 2 := mul_le_mul hd1 hsum (abs_nonneg _) (by positivity)
        _ = 2 / M := by ring
    have hsq_diff : |a₁ ^ 2 - d₀ ^ 2| ≤ 2 / M := by
      change |a₁ ^ 2 - (max (Real.sqrt 2)⁻¹ (Real.sqrt (max 0 (1 - u_m ^ 2)))) ^ 2| ≤ 2 / M
      have hmax_eq : max (0 : ℝ) (1 - u_m ^ 2) = 1 - u_m ^ 2 := max_eq_right (by linarith)
      rw [hmax_eq]
      rcases le_total (Real.sqrt 2)⁻¹ (Real.sqrt (1 - u_m ^ 2)) with hle | hge
      · rw [max_eq_right hle, ha₁_sq, Real.sq_sqrt (by linarith)]; exact hum_sq
      · rw [max_eq_left hge, hinv_sq]
        have h2 : 1 - u_m ^ 2 ≤ 1 / 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
          rwa [Real.sq_sqrt (by linarith), hinv_sq] at this
        have h3 : 1 / 2 ≤ a₁ ^ 2 := by
          have := pow_le_pow_left₀ hinv_pos.le hge₁ 2
          rwa [hinv_sq] at this
        rw [abs_of_nonneg (by linarith)]
        linarith [(abs_le.mp hum_sq).2, ha₁_sq]
    have hsum_d : Real.sqrt 2 ≤ a₁ + d₀ := by linarith
    have hmul : |a₁ - d₀| * Real.sqrt 2 ≤ 2 / M := by
      calc |a₁ - d₀| * Real.sqrt 2 ≤ |a₁ - d₀| * (a₁ + d₀) := mul_le_mul_of_nonneg_left hsum_d (abs_nonneg _)
        _ = |a₁ ^ 2 - d₀ ^ 2| := by
            rw [← abs_of_nonneg (by linarith : 0 ≤ a₁ + d₀), ← abs_mul]; congr 1; ring
        _ ≤ 2 / M := hsq_diff
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hle2 : |a₁ - d₀| ≤ 2 / M := by
      have : |a₁ - d₀| * 1 ≤ |a₁ - d₀| * Real.sqrt 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith
    have h24 : 2 / M ≤ 4 / M := div_le_div_of_nonneg_right (by norm_num) hM_pos.le
    exact hle2.trans h24

end SmallParameterStandardMap.TwoPeak.R18
