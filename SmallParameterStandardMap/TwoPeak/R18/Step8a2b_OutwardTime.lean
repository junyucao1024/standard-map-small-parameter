module

public import SmallParameterStandardMap.TwoPeak.R18.Step8a2a_OutwardDrop

@[expose] public section

/-!
# `R18` Step 8a2b: Dyadic Outward `(4/3)`-Time Bound (`R12` L117)

1. `OutwardTimeFail` and `outwardTimeFail_mass_le` (`R12` L117): for each scale `q_len ≥ 1` with
   `C₃ ≤ q_len^{3/4}` and `2 q_len^{3/4} < (q_len / 2)^{4/5} / C_B - C_B - C₃`, the outward
   slow-growth event has `valleyMeas SL D` at most `4 * q_len^{-1/4}` (summable over dyadic scales).
2. `outward_time_bound_of_no_dyadic_fail`: avoiding `OutwardTimeFail` for all `2^m` (`m ≥ m₀`)
   yields `(u : ℝ) ≤ (2 ^ m₀ + 2) * (2 + R_rec u)^{4/3}` for all `u ≤ i_stop`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Dyadic Outward Time Bound (`R12` L117) -/

/-- Outward exterior date `o_end` of the lower pair at `q = (x_path, x_off)` on side `goNeg`. -/
def lowerEndDate {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (goNeg : Bool) (q : LiftState Torus × ℝ) : ℤ :=
  if goNeg then -(firstDropSide (SL.H q.1) (-1) q.2 : ℤ) else (firstDropSide (SL.H q.1) 1 q.2 : ℤ)

/-- Observable slow-growth failure event at scale `q_len` (`R12` L117): good finite lower pair with
`N = 1`, `b₀ ≥ (q_len / 2)^{4/5} / C_B - C_B - C₃`, and `-C₃ ≤ -q.2 - H(dateOf j) < q_len^{3/4}`
for all `0 ≤ j ≤ q_len`. -/
def OutwardTimeFail {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (D C_B C₃ : ℝ) (goNeg : Bool) (q_len : ℕ) : Set (LiftState Torus × ℝ) :=
  { q | lowerPairFinite SL q ∧
    valleyCount SL 1 D (lowerPairMap SL q) = 1 ∧
    (∀ t : ℤ, SL.H q.1 t ≠ -q.2) ∧
    Function.Injective q.1.2.2 ∧
    (((q_len / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃ ≤ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
    ∀ j : ℕ, j ≤ q_len →
      -C₃ ≤ -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) ∧
      -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) <
        (q_len : ℝ) ^ (3 / 4 : ℝ) }

lemma measurable_lowerEndDate {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (goNeg : Bool) :
    Measurable (lowerEndDate SL goNeg) := by
  unfold lowerEndDate
  cases goNeg
  · exact (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_firstDropSide SL 1)
  · exact (measurable_of_countable (fun n : ℕ => -(n : ℤ))).comp (measurable_firstDropSide SL (-1))

lemma measurableSet_outwardTimeFail {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (D C_B C₃ : ℝ) (goNeg : Bool) (q_len : ℕ) :
    MeasurableSet (OutwardTimeFail SL D C_B C₃ goNeg q_len) := by
  obtain ⟨hm_inj, _, hm_tie, _⟩ := prod_null_tie_and_inj SL
  have hm_no : MeasurableSet { q : LiftState Torus × ℝ | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 } := by
    have heq : { q : LiftState Torus × ℝ | ∀ t : ℤ, SL.H q.1 t ≠ -q.2 } = { q | ∃ t : ℤ, SL.H q.1 t = -q.2 }ᶜ := by
      ext q; simp
    rw [heq]; exact hm_tie.compl
  have hm_H_dyn : ∀ (j : ℕ), Measurable fun q : LiftState Torus × ℝ =>
      SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) := fun j => by
    have hm_idx : Measurable fun q : LiftState Torus × ℝ =>
        if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ) := by
      cases goNeg
      · exact (measurable_lowerEndDate SL false).add measurable_const
      · exact (measurable_lowerEndDate SL true).sub measurable_const
    intro S hS
    have heq : (fun q : LiftState Torus × ℝ =>
        SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ))) ⁻¹' S =
        ⋃ m : ℤ, ((fun q => if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) ⁻¹' {m}) ∩
          ((fun q : LiftState Torus × ℝ => SL.H q.1 m) ⁻¹' S) := by
      ext q; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun m => (hm_idx (measurableSet_singleton m)).inter (((SL.measurable_H m).comp measurable_fst) hS)
  have hm_all : MeasurableSet { q : LiftState Torus × ℝ | ∀ j : ℕ, j ≤ q_len →
      -C₃ ≤ -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) ∧
      -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) <
        (q_len : ℝ) ^ (3 / 4 : ℝ) } := by
    have heq : { q : LiftState Torus × ℝ | ∀ j : ℕ, j ≤ q_len →
        -C₃ ≤ -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) ∧
        -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) <
          (q_len : ℝ) ^ (3 / 4 : ℝ) } =
        ⋂ j ∈ Finset.range (q_len + 1),
          ({ q : LiftState Torus × ℝ | -C₃ ≤ -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) } ∩
           { q : LiftState Torus × ℝ | -q.2 - SL.H q.1 (if goNeg then lowerEndDate SL goNeg q - (j : ℤ) else lowerEndDate SL goNeg q + (j : ℤ)) < (q_len : ℝ) ^ (3 / 4 : ℝ) }) := by
      ext q; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff, mem_inter_iff]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      (measurableSet_le measurable_const (measurable_snd.neg.sub (hm_H_dyn j))).inter
        (measurableSet_lt (measurable_snd.neg.sub (hm_H_dyn j)) measurable_const)
  exact (measurableSet_lowerPairFinite SL).inter
    ((((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage (measurable_lowerPairMap SL)).inter
      (hm_no.inter ((hm_inj.preimage measurable_fst).inter
        ((measurableSet_le measurable_const (ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst))).inter hm_all))))

/-- **`R12` L117**: `valleyMeas SL D (OutwardTimeFail SL D C_B C₃ goNeg q_len) ≤ 4 * q_len^{-1/4}`
for every `q_len ≥ 1` with `C₃ ≤ q_len^{3/4}` and `2 q_len^{3/4} < (q_len / 2)^{4/5} / C_B - C_B - C₃`. -/
theorem outwardTimeFail_mass_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D C_B C₃ : ℝ} (hD : 0 < D) (goNeg : Bool) {q_len : ℕ} (hq1 : 1 ≤ q_len)
    (hC3_le : C₃ ≤ (q_len : ℝ) ^ (3 / 4 : ℝ))
    (hgap : 2 * (q_len : ℝ) ^ (3 / 4 : ℝ) < (((q_len / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃) :
    valleyMeas SL D (OutwardTimeFail SL D C_B C₃ goNeg q_len) ≤
      ENNReal.ofReal (4 * (q_len : ℝ) ^ (-(1 / 4 : ℝ))) := by
  let dir : ℤ := if goNeg then -1 else 1
  have hq_pos : (0 : ℝ) < (q_len : ℝ) := by exact_mod_cast (by omega : 0 < q_len)
  -- Shift equivalence `T m (x, r) = (liftShiftZ m x, SL.H x m + r)` (measure-preserving on `SL.ν × vol`).
  let T : ℤ → (LiftState Torus × ℝ) ≃ᵐ (LiftState Torus × ℝ) := fun m =>
    { toFun := fun q => (liftShiftZ m q.1, SL.H q.1 m + q.2)
      invFun := fun p => (liftShiftZ (-m) p.1, SL.H p.1 (-m) + p.2)
      left_inv := fun ⟨x, r⟩ => Prod.ext (by dsimp only; rw [liftShiftZ_add, neg_add_cancel, liftShiftZ_zero])
        (by dsimp only; rw [H_shiftZ, neg_add_cancel, SL.H_zero]; ring)
      right_inv := fun ⟨y, v⟩ => Prod.ext (by dsimp only; rw [liftShiftZ_add, add_neg_cancel, liftShiftZ_zero])
        (by dsimp only; rw [H_shiftZ, add_neg_cancel, SL.H_zero]; ring)
      measurable_toFun := ((measurable_liftShiftZ m).comp measurable_fst).prodMk
        (((SL.measurable_H m).comp measurable_fst).add measurable_snd)
      measurable_invFun := ((measurable_liftShiftZ (-m)).comp measurable_fst).prodMk
        (((SL.measurable_H (-m)).comp measurable_fst).add measurable_snd) }
  have hmp_T : ∀ m : ℤ, MeasurePreserving (T m) (SL.ν.prod (volume : Measure ℝ)) (SL.ν.prod (volume : Measure ℝ)) := fun m => by
    have : IsProbabilityMeasure SL.ν := SL.isProb
    let f1 : LiftState Torus × ℝ → LiftState Torus × ℝ := fun p => (p.1, SL.H p.1 m + p.2)
    have hf1 : Measurable f1 := measurable_fst.prodMk (((SL.measurable_H m).comp measurable_fst).add measurable_snd)
    have h1 : MeasurePreserving f1 (SL.ν.prod (volume : Measure ℝ)) (SL.ν.prod (volume : Measure ℝ)) := by
      refine ⟨hf1, ?_⟩; ext S hS
      rw [Measure.map_apply hf1 hS, Measure.prod_apply (hf1 hS), Measure.prod_apply hS]
      refine lintegral_congr fun x => ?_
      have heq : Prod.mk x ⁻¹' (f1 ⁻¹' S) = (fun r : ℝ => SL.H x m + r) ⁻¹' (Prod.mk x ⁻¹' S) := rfl
      rw [heq]
      exact (MeasureTheory.measurePreserving_add_left volume (SL.H x m)).measure_preimage
        (hS.preimage measurable_prodMk_left).nullMeasurableSet
    exact ((liftShiftZ_mp SL m).prod (MeasurePreserving.id _)).comp h1
  let E : Set (LiftState Torus × ℝ) := OutwardTimeFail SL D C_B C₃ goNeg q_len ∩ valleyDom SL D
  have hEm : MeasurableSet E := (measurableSet_outwardTimeFail SL D C_B C₃ goNeg q_len).inter (measurableSet_valleyDom SL D)
  let A : Fin q_len → ℤ → Set (LiftState Torus × ℝ) := fun k m =>
    E ∩ { q | lowerEndDate SL goNeg q + dir * (k.val : ℤ) = m }
  have hAm : ∀ k m, MeasurableSet (A k m) := fun k m =>
    hEm.inter (measurableSet_eq_fun ((measurable_lowerEndDate SL goNeg).add measurable_const) measurable_const)
  let B : Fin q_len × ℤ → Set (LiftState Torus × ℝ) := fun km => (T km.2).symm ⁻¹' A km.1 km.2
  have hBm : ∀ km, MeasurableSet (B km) := fun km => (T km.2).symm.measurable (hAm km.1 km.2)
  have hA_eq_B : ∀ k m, (SL.ν.prod (volume : Measure ℝ)) (A k m) = (SL.ν.prod (volume : Measure ℝ)) (B (k, m)) := fun k m =>
    (((hmp_T m).symm (T m)).measure_preimage (hAm k m).nullMeasurableSet).symm
  -- Pairwise disjointness of `B (k, m)` across ALL `(k, m) : Fin q_len × ℤ` (`R12` L117)!
  have hB_disj : Pairwise fun p₁ p₂ : Fin q_len × ℤ => Disjoint (B p₁) (B p₂) := by
    rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ hne
    rw [Set.disjoint_left]; intro yv hy1 hy2
    let q₁ := (T m₁).symm yv; let q₂ := (T m₂).symm yv
    have hq1 : q₁ ∈ A k₁ m₁ := hy1; have hq2 : q₂ ∈ A k₂ m₂ := hy2
    have hy1_eq : liftShiftZ m₁ q₁.1 = yv.1 := congrArg Prod.fst ((T m₁).apply_symm_apply yv)
    have hy2_eq : liftShiftZ m₂ q₂.1 = yv.1 := congrArg Prod.fst ((T m₂).apply_symm_apply yv)
    have hv1_eq : SL.H q₁.1 m₁ + q₁.2 = yv.2 := congrArg Prod.snd ((T m₁).apply_symm_apply yv)
    have hv2_eq : SL.H q₂.1 m₂ + q₂.2 = yv.2 := congrArg Prod.snd ((T m₂).apply_symm_apply yv)
    have hH1 : ∀ t : ℤ, SL.H q₁.1 (t + m₁) + q₁.2 = SL.H yv.1 t + yv.2 := fun t => by rw [← hy1_eq, H_shiftZ]; linarith [hv1_eq]
    have hH2 : ∀ t : ℤ, SL.H q₂.1 (t + m₂) + q₂.2 = SL.H yv.1 t + yv.2 := fun t => by rw [← hy2_eq, H_shiftZ]; linarith [hv2_eq]
    have hsp1 := lowerPairMap_spec SL hD.le hq1.1.2 hq1.1.1.1 hq1.1.1.2.2.1; dsimp only at hsp1
    have hsp2 := lowerPairMap_spec SL hD.le hq2.1.2 hq2.1.1.1 hq2.1.1.2.2.1; dsimp only at hsp2
    have hfp1 := isFinitePair_pairLag (by have := hsp1.1; have := hsp1.2.1; have := hsp1.2.2.1; omega :
      2 ≤ pairLag (SL.H (lowerPairMap SL q₁).1) (lowerPairMap SL q₁).2)
    have hfp2 := isFinitePair_pairLag (by have := hsp2.1; have := hsp2.2.1; have := hsp2.2.2.1; omega :
      2 ≤ pairLag (SL.H (lowerPairMap SL q₂).1) (lowerPairMap SL q₂).2)
    let l₁ := firstDropSide (SL.H q₁.1) (-1) q₁.2; let r₁ := firstDropSide (SL.H q₁.1) 1 q₁.2
    let l₂ := firstDropSide (SL.H q₂.1) (-1) q₂.2; let r₂ := firstDropSide (SL.H q₂.1) 1 q₂.2
    -- In `yv`'s coordinates, the two `goNeg`-exterior ends are `o₁ = -dir * k₁` and `o₂ = -dir * k₂`!
    have hm1_eq : lowerEndDate SL goNeg q₁ + dir * (k₁.val : ℤ) = m₁ := hq1.2
    have hm2_eq : lowerEndDate SL goNeg q₂ + dir * (k₂.val : ℤ) = m₂ := hq2.2
    by_cases hk_eq : k₁ = k₂
    · -- Same `goNeg`-exterior end `-dir * k₁` at the SAME level `-yv.2` ⇒ SAME lower pair ⇒ `m₁ = m₂`!
      subst hk_eq
      have hm_ne : m₁ ≠ m₂ := fun h => hne (Prod.ext rfl h)
      let a₁ : ℤ := -(l₁ : ℤ) - m₁; let b₁ : ℤ := (r₁ : ℤ) - m₁
      let a₂ : ℤ := -(l₂ : ℤ) - m₂; let b₂ : ℤ := (r₂ : ℤ) - m₂
      have hint1 : ∀ t : ℤ, a₁ < t → t < b₁ → 0 < SL.H yv.1 t + yv.2 := fun t ht1 ht2 => by
        let idx : ℕ := (t - a₁).toNat
        have hpos := hfp1.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp1.2.2.1; dsimp only [idx, a₁, b₁, l₁, r₁]; omega)
        have h2 := lowerPairMap_H_sub SL q₁ (idx : ℤ)
        rw [show (idx : ℤ) - (l₁ : ℤ) = t + m₁ by dsimp only [idx, a₁]; omega] at h2; linarith [hH1 t]
      have hint2 : ∀ t : ℤ, a₂ < t → t < b₂ → 0 < SL.H yv.1 t + yv.2 := fun t ht1 ht2 => by
        let idx : ℕ := (t - a₂).toNat
        have hpos := hfp2.2.2.2 idx (by dsimp only [idx]; omega) (by have := hsp2.2.2.1; dsimp only [idx, a₂, b₂, l₂, r₂]; omega)
        have h2 := lowerPairMap_H_sub SL q₂ (idx : ℤ)
        rw [show (idx : ℤ) - (l₂ : ℤ) = t + m₂ by dsimp only [idx, a₂]; omega] at h2; linarith [hH2 t]
      have ha1_lt : SL.H yv.1 a₁ + yv.2 < 0 := by
        have h2 := lowerPairMap_H_sub SL q₁ 0; rw [SL.H_zero, zero_sub, zero_sub] at h2
        have h1 := hH1 a₁; rw [show a₁ + m₁ = -(l₁ : ℤ) by dsimp only [a₁]; ring] at h1; linarith [hfp1.2.1]
      have ha2_lt : SL.H yv.1 a₂ + yv.2 < 0 := by
        have h2 := lowerPairMap_H_sub SL q₂ 0; rw [SL.H_zero, zero_sub, zero_sub] at h2
        have h1 := hH2 a₂; rw [show a₂ + m₂ = -(l₂ : ℤ) by dsimp only [a₂]; ring] at h1; linarith [hfp2.2.1]
      have ha_eq : a₁ = a₂ := by
        cases goNeg
        · -- `goNeg = false`: `b₁ = b₂`, so `a₁ < b₂ - 1 < b₂` and `a₂ < b₁ - 1 < b₁`, forcing `a₁ = a₂`!
          have hb_eq : b₁ = b₂ := by
            dsimp only [lowerEndDate, dir] at hm1_eq hm2_eq; simp at hm1_eq hm2_eq
            dsimp only [b₁, b₂, r₁, r₂]; omega
          have hab1 : a₁ < b₁ - 1 := by have := hsp1.1; have := hsp1.2.1; dsimp only [a₁, b₁, l₁, r₁]; omega
          have hab2 : a₂ < b₂ - 1 := by have := hsp2.1; have := hsp2.2.1; dsimp only [a₂, b₂, l₂, r₂]; omega
          by_contra hnea
          rcases lt_or_gt_of_ne hnea with hlt | hgt
          · linarith [ha2_lt, hint1 a₂ hlt (by omega)]
          · linarith [ha1_lt, hint2 a₁ hgt (by omega)]
        · -- `goNeg = true`: `a₁ = -(l₁ : ℤ) - m₁ = dir * k₁ = a₂` directly!
          dsimp only [lowerEndDate, dir] at hm1_eq hm2_eq; simp at hm1_eq hm2_eq
          dsimp only [a₁, a₂, l₁, l₂]; omega
      have hp_eq : lowerPairMap SL q₁ = lowerPairMap SL q₂ := by
        apply Prod.ext
        · change liftShiftZ (-(l₁ : ℤ)) q₁.1 = liftShiftZ (-(l₂ : ℤ)) q₂.1
          have h1 : liftShiftZ (-(l₁ : ℤ)) q₁.1 = liftShiftZ a₁ yv.1 := by rw [← hy1_eq, liftShiftZ_add]; congr 1; dsimp only [a₁]; ring
          have h2 : liftShiftZ (-(l₂ : ℤ)) q₂.1 = liftShiftZ a₂ yv.1 := by rw [← hy2_eq, liftShiftZ_add]; congr 1; dsimp only [a₂]; ring
          rw [h1, h2, ha_eq]
        · change -q₁.2 - SL.H q₁.1 (-(l₁ : ℤ)) = -q₂.2 - SL.H q₂.1 (-(l₂ : ℤ))
          have h1 := hH1 a₁; rw [show a₁ + m₁ = -(l₁ : ℤ) by dsimp only [a₁]; ring] at h1
          have h2 := hH2 a₂; rw [show a₂ + m₂ = -(l₂ : ℤ) by dsimp only [a₂]; ring] at h2
          rw [ha_eq] at h1; linarith
      have hl_ne : l₂ ≠ l₁ := by dsimp only [a₁, a₂] at ha_eq; omega
      have hl2_lt : l₂ < pairLag (SL.H (lowerPairMap SL q₁).1) (lowerPairMap SL q₁).2 := by
        rw [hp_eq]; have := hsp2.2.1; have := hsp2.2.2.1; dsimp only [l₂, r₂]; omega
      exact not_valleyCount_at_other_of_lowerPair SL hD.le le_rfl hq1.1.2 hq1.1.1.1 hq1.1.1.2.2.1 hq1.1.1.2.1
        l₂ hsp2.1 hl2_lt hl_ne (hp_eq ▸ ⟨hsp2.2.2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.2.2⟩)
    · -- `k₁ ≠ k₂`: WLOG `k₁ < k₂` (by symmetry), then `q₁`'s `goNeg`-end lies strictly further inward
      -- than `q₂`'s `goNeg`-end, wait: `o = -dir * k`, so the LARGER `k` is the NEARER pair whose
      -- outward segment reaches the OTHER end date (`o_small = o_large + dir * (k_large - k_small)`)!
      have hcontra : ∀ (kA kB : Fin q_len) (mA mB : ℤ) (qA qB : LiftState Torus × ℝ),
          kB.val < kA.val →
          qA ∈ A kA mA → qB ∈ A kB mB →
          liftShiftZ mA qA.1 = yv.1 → liftShiftZ mB qB.1 = yv.1 →
          SL.H qA.1 mA + qA.2 = yv.2 → SL.H qB.1 mB + qB.2 = yv.2 → False := by
        intro kA kB mA mB qA qB hlt hqA hqB hyA hyB hvA hvB
        have hHA : ∀ t : ℤ, SL.H qA.1 (t + mA) + qA.2 = SL.H yv.1 t + yv.2 := fun t => by rw [← hyA, H_shiftZ]; linarith [hvA]
        have hHB : ∀ t : ℤ, SL.H qB.1 (t + mB) + qB.2 = SL.H yv.1 t + yv.2 := fun t => by rw [← hyB, H_shiftZ]; linarith [hvB]
        have hspA := lowerPairMap_spec SL hD.le hqA.1.2 hqA.1.1.1 hqA.1.1.2.2.1; dsimp only at hspA
        have hspB := lowerPairMap_spec SL hD.le hqB.1.2 hqB.1.1.1 hqB.1.1.2.2.1; dsimp only at hspB
        have hfpA := isFinitePair_pairLag (by have := hspA.1; have := hspA.2.1; have := hspA.2.2.1; omega :
          2 ≤ pairLag (SL.H (lowerPairMap SL qA).1) (lowerPairMap SL qA).2)
        have hfpB := isFinitePair_pairLag (by have := hspB.1; have := hspB.2.1; have := hspB.2.2.1; omega :
          2 ≤ pairLag (SL.H (lowerPairMap SL qB).1) (lowerPairMap SL qB).2)
        -- In `yv`'s coordinates, `oA = -dir * kA` has `H_y(oA) + yv.2 < 0`, while `qB`'s interior has `H_y + yv.2 > 0`!
        let oA : ℤ := -(dir * (kA.val : ℤ))
        let oB : ℤ := -(dir * (kB.val : ℤ))
        have hoA_eq : oA + mA = lowerEndDate SL goNeg qA := by
          have h1 : lowerEndDate SL goNeg qA + dir * (kA.val : ℤ) = mA := hqA.2
          dsimp only [oA]; linarith
        have hoB_eq : oB + mB = lowerEndDate SL goNeg qB := by
          have h1 : lowerEndDate SL goNeg qB + dir * (kB.val : ℤ) = mB := hqB.2
          dsimp only [oB]; linarith
        have hHoA_lt : SL.H yv.1 oA + yv.2 < 0 := by
          have h1 := hHA oA; rw [hoA_eq] at h1
          cases goNeg
          · dsimp only [lowerEndDate] at h1; simp at h1
            have h2 := lowerPairMap_H_sub SL qA (pairLag (SL.H (lowerPairMap SL qA).1) (lowerPairMap SL qA).2 : ℤ)
            have hsub : (pairLag (SL.H (lowerPairMap SL qA).1) (lowerPairMap SL qA).2 : ℤ) -
                (firstDropSide (SL.H qA.1) (-1) qA.2 : ℤ) = (firstDropSide (SL.H qA.1) 1 qA.2 : ℤ) := by have := hspA.2.2.1; omega
            rw [hsub] at h2; linarith [hfpA.2.2.1]
          · dsimp only [lowerEndDate] at h1; simp at h1
            have h2 := lowerPairMap_H_sub SL qA 0; rw [SL.H_zero, zero_sub, zero_sub] at h2; linarith [hfpA.2.1]
        -- `qB`'s interior lies strictly between `oA` and `oB`, so `qB`'s peak `P_B` (shifted to `yv`) lies strictly between `oA` and `oB`!
        let lB := firstDropSide (SL.H qB.1) (-1) qB.2; let rB := firstDropSide (SL.H qB.1) 1 qB.2
        have hPB_in := valleyPDate_mem_lowerPair SL hD.le hqB.1.2 hqB.1.1.2.2.2.1 hqB.1.1.1 hqB.1.1.2.2.1
        let PB_y : ℤ := valleyPDate (SL.H qB.1) qB.1.2.2 - mB
        -- Show `oA` is NOT in `qB`'s open interior `(-lB - mB, rB - mB)`!
        have hoA_not_in_B : ¬ (-(lB : ℤ) - mB < oA ∧ oA < (rB : ℤ) - mB) := fun ⟨h1, h2⟩ => by
          let idx : ℕ := (oA + mB + (lB : ℤ)).toNat
          have hpos := hfpB.2.2.2 idx (by dsimp only [idx]; omega) (by have := hspB.2.2.1; dsimp only [idx, lB, rB]; omega)
          have h0 := lowerPairMap_H_sub SL qB (idx : ℤ)
          rw [show (idx : ℤ) - (lB : ℤ) = oA + mB by dsimp only [idx]; omega] at h0; linarith [hHB oA]
        -- Hence `PB_y = oA + dir * j` for some `j ≤ q_len`!
        have hPB_on_out : ∃ j : ℕ, j ≤ q_len ∧ PB_y = oA + dir * (j : ℤ) := by
          have hPB_int : -(lB : ℤ) - mB < PB_y ∧ PB_y < (rB : ℤ) - mB := by dsimp only [PB_y, lB, rB]; omega
          have hkA_lt : kA.val < q_len := kA.isLt
          have hkB_lt : kB.val < q_len := kB.isLt
          cases goNeg
          · have hoA_val : oA = -(kA.val : ℤ) := by dsimp only [oA, dir]; simp
            have hoB_val : oB = -(kB.val : ℤ) := by dsimp only [oB, dir]; simp
            have hrB_eq : (rB : ℤ) - mB = oB := by
              dsimp only [lowerEndDate] at hoB_eq; simp at hoB_eq; dsimp only [rB]; omega
            have hoA_le_lB : oA ≤ -(lB : ℤ) - mB := by omega
            refine ⟨(PB_y - oA).toNat, by omega, ?_⟩
            dsimp only [dir]; simp; omega
          · have hoA_val : oA = (kA.val : ℤ) := by dsimp only [oA, dir]; simp
            have hoB_val : oB = (kB.val : ℤ) := by dsimp only [oB, dir]; simp
            have hlB_eq : -(lB : ℤ) - mB = oB := by
              dsimp only [lowerEndDate] at hoB_eq; simp at hoB_eq; dsimp only [lB]; omega
            have hrB_le_oA : (rB : ℤ) - mB ≤ oA := by omega
            refine ⟨(oA - PB_y).toNat, by omega, ?_⟩
            dsimp only [dir]; simp; omega
        obtain ⟨j, hj_le, hj_eq⟩ := hPB_on_out
        -- On `qA`'s outward segment, `SL.H yv.1 PB_y + yv.2 = SL.H qA.1 (d_j) + qA.2 ≤ C₃ ≤ q_len^{3/4}`!
        have hA_bd := (hqA.1.1.2.2.2.2.2 j hj_le).1
        have hdj_eq : (if goNeg then lowerEndDate SL goNeg qA - (j : ℤ) else lowerEndDate SL goNeg qA + (j : ℤ)) = PB_y + mA := by
          rw [hj_eq, ← hoA_eq]; cases goNeg <;> simp [dir] <;> ring
        rw [hdj_eq] at hA_bd
        have hH_le : SL.H yv.1 PB_y + yv.2 ≤ C₃ := by linarith [hHA PB_y]
        -- Meanwhile, `SL.H yv.1 PB_y + yv.2 = SL.H qB.1 P_B + qB.2 ≥ b_B > 2 * q_len^{3/4}`!
        have hPB_ge_bB : (valleySmallerRise (SL.H qB.1) qB.1.2.2).toReal ≤ SL.H qB.1 (valleyPDate (SL.H qB.1) qB.1.2.2) := by
          have hPdirB : valleyPDir (SL.H qB.1) qB.1.2.2 = -1 ∨ valleyPDir (SL.H qB.1) qB.1.2.2 = 1 := by
            unfold valleyPDir valleyQDir; split_ifs <;> simp
          have hpkB := lowerPair_peaks_and_piece_shape SL hD.le hqB.1.2 hqB.1.1.2.2.2.1 hqB.1.1.1 hqB.1.1.2.2.1 hqB.1.1.2.1
          have hdB_ge2 : 2 ≤ firstLowerDist (SL.H qB.1) qB.1.2.2 (valleyPDir (SL.H qB.1) qB.1.2.2) := by
            rcases hPdirB with h1 | h1 <;> rw [h1]; exact hpkB.1.1; exact hpkB.2.1.1
          have hspB0 := sidePeakDate_spec hPdirB hqB.1.1.2.2.2.1 (SL.H_zero qB.1) hdB_ge2
          have hsr_ge : valleySmallerRise (SL.H qB.1) qB.1.2.2 ≤ sideRise (SL.H qB.1) qB.1.2.2 (valleyPDir (SL.H qB.1) qB.1.2.2) := by
            rcases hPdirB with h1 | h1 <;> rw [h1]; exact min_le_left _ _; exact min_le_right _ _
          have hle_real := ENNReal.toReal_mono (by rw [← hspB0.2.1]; exact ENNReal.ofReal_ne_top) hsr_ge
          rwa [← hspB0.2.1, ENNReal.toReal_ofReal hspB0.2.2.1] at hle_real
        have hHB_P := hHB PB_y; rw [show PB_y + mB = valleyPDate (SL.H qB.1) qB.1.2.2 by dsimp only [PB_y]; ring] at hHB_P
        have hbB_ge := hqB.1.1.2.2.2.2.1
        have hq34_nn : 0 ≤ (q_len : ℝ) ^ (3 / 4 : ℝ) := by positivity
        linarith [hqB.1.2.2.1]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_eq) with hlt | hgt
      · exact hcontra k₂ k₁ m₂ m₁ q₂ q₁ hlt hq2 hq1 hy2_eq hy1_eq hv2_eq hv1_eq
      · exact hcontra k₁ k₂ m₁ m₂ q₁ q₂ hgt hq1 hq2 hy1_eq hy2_eq hv1_eq hv2_eq
  -- Every `B (k_idx, m)` lies in the strip `{ (y, v) | |v| ≤ 2 * q_len^{3/4} }`!
  let Strip : Set (LiftState Torus × ℝ) := { yv | |yv.2| ≤ 2 * (q_len : ℝ) ^ (3 / 4 : ℝ) }
  have hB_sub : ∀ km, B km ⊆ Strip := by
    rintro ⟨k_idx, m⟩ yv hy
    have hv_eq : SL.H ((T m).symm yv).1 m + ((T m).symm yv).2 = yv.2 := congrArg Prod.snd ((T m).apply_symm_apply yv)
    have hbd := hy.1.1.2.2.2.2.2 k_idx.val (Nat.le_of_lt k_idx.isLt)
    have hdk_eq : (if goNeg then lowerEndDate SL goNeg ((T m).symm yv) - (k_idx.val : ℤ)
        else lowerEndDate SL goNeg ((T m).symm yv) + (k_idx.val : ℤ)) = m := by
      have := hy.2; cases goNeg <;> simp [dir] at this ⊢ <;> omega
    rw [hdk_eq] at hbd
    have hq34_pos : 0 ≤ (q_len : ℝ) ^ (3 / 4 : ℝ) := by positivity
    rw [show Strip = { yv | |yv.2| ≤ 2 * (q_len : ℝ) ^ (3 / 4 : ℝ) } from rfl, mem_ofPred_eq, abs_le]
    constructor <;> linarith
  have hStrip_meas : (SL.ν.prod (volume : Measure ℝ)) Strip = ENNReal.ofReal (4 * (q_len : ℝ) ^ (3 / 4 : ℝ)) := by
    have : IsProbabilityMeasure SL.ν := SL.isProb
    have hEq : Strip = univ ×ˢ Icc (-(2 * (q_len : ℝ) ^ (3 / 4 : ℝ))) (2 * (q_len : ℝ) ^ (3 / 4 : ℝ)) := by
      ext ⟨y, v⟩; simp [Strip, abs_le]
    rw [hEq, Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]
    congr 1; ring
  -- Sum over `k : Fin q_len` and `m : ℤ`: `q_len * valleyMeas(OutwardTimeFail) ≤ 4 * q_len^{3/4}`!
  have hpart_k : ∀ k : Fin q_len, (SL.ν.prod (volume : Measure ℝ)) E =
      ∑' m : ℤ, (SL.ν.prod (volume : Measure ℝ)) (B (k, m)) := fun k => by
    have hcov : E = ⋃ m : ℤ, A k m := by
      ext q; simp only [mem_iUnion, A, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    have hdisj_A : Pairwise fun m₁ m₂ : ℤ => Disjoint (A k m₁) (A k m₂) := fun m₁ m₂ hne =>
      Set.disjoint_left.mpr fun q h1 h2 => hne (h1.2.symm.trans h2.2)
    rw [hcov, measure_iUnion hdisj_A (hAm k)]
    exact tsum_congr (hA_eq_B k)
  have hq_mul : (q_len : ℝ≥0∞) * valleyMeas SL D (OutwardTimeFail SL D C_B C₃ goNeg q_len) ≤
      ENNReal.ofReal (4 * (q_len : ℝ) ^ (3 / 4 : ℝ)) := by
    have hval_eq : valleyMeas SL D (OutwardTimeFail SL D C_B C₃ goNeg q_len) = (SL.ν.prod (volume : Measure ℝ)) E := by
      rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    rw [hval_eq]
    calc (q_len : ℝ≥0∞) * (SL.ν.prod (volume : Measure ℝ)) E
        = ∑ _k : Fin q_len, (SL.ν.prod (volume : Measure ℝ)) E := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k : Fin q_len, ∑' m : ℤ, (SL.ν.prod (volume : Measure ℝ)) (B (k, m)) :=
            Finset.sum_congr rfl fun k _ => hpart_k k
      _ = ∑' km : Fin q_len × ℤ, (SL.ν.prod (volume : Measure ℝ)) (B km) := by
            rw [ENNReal.tsum_prod', tsum_fintype]
      _ = (SL.ν.prod (volume : Measure ℝ)) (⋃ km : Fin q_len × ℤ, B km) := (measure_iUnion hB_disj hBm).symm
      _ ≤ (SL.ν.prod (volume : Measure ℝ)) Strip := measure_mono (iUnion_subset hB_sub)
      _ = ENNReal.ofReal (4 * (q_len : ℝ) ^ (3 / 4 : ℝ)) := hStrip_meas
  have hq_ne0 : (q_len : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne_top : (q_len : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q_len
  calc valleyMeas SL D (OutwardTimeFail SL D C_B C₃ goNeg q_len)
      ≤ (q_len : ℝ≥0∞)⁻¹ * ENNReal.ofReal (4 * (q_len : ℝ) ^ (3 / 4 : ℝ)) := by
          rw [← ENNReal.mul_le_mul_iff_right hq_ne0 hq_ne_top, ← mul_assoc, ENNReal.mul_inv_cancel hq_ne0 hq_ne_top, one_mul]
          exact hq_mul
    _ = ENNReal.ofReal (4 * (q_len : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hq_pos.le)]
          congr 1
          rw [← Real.rpow_neg_one (q_len : ℝ), show (q_len : ℝ) ^ (-1 : ℝ) * (4 * (q_len : ℝ) ^ (3 / 4 : ℝ)) =
            4 * ((q_len : ℝ) ^ (-1 : ℝ) * (q_len : ℝ) ^ (3 / 4 : ℝ)) by ring, ← Real.rpow_add hq_pos]
          congr 2; norm_num

/-! ## 2. Dyadic Time Bound & Deduction of `IsOutwardRecordAt` (`R12` L117–123, `R17` L75–86) -/

/-- Avoiding `OutwardTimeFail` on all dyadic scales `2^m` (`m ≥ m₀`) implies the `(4/3)`-time bound
`(u : ℝ) ≤ (2 ^ m₀ + 2) * (2 + R_rec u)^{4/3}` for every `u ≤ i_stop`. -/
lemma outward_time_bound_of_no_dyadic_fail {i_stop m₀ : ℕ} {a_val : ℕ → ℝ}
    (ha_rec : ∀ m ≥ m₀, 2 ^ m < i_stop →
      (2 ^ m : ℝ) ^ (3 / 4 : ℝ) ≤
        Finset.sup' (Finset.range (2 ^ m + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ a_val)
    (ha0_nn : 0 ≤ a_val 0) :
    ∀ u ≤ i_stop,
      (u : ℝ) ≤ ((2 ^ m₀ + 2 : ℕ) : ℝ) *
        (2 + Finset.sup' (Finset.range (u + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos u)⟩ a_val) ^ (4 / 3 : ℝ) := by
  intro u hu
  let R (v : ℕ) : ℝ := Finset.sup' (Finset.range (v + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩ a_val
  have hR_nn : ∀ v, 0 ≤ R v := fun v => ha0_nn.trans (Finset.le_sup' a_val (Finset.mem_range.mpr (Nat.succ_pos v)))
  have hR_mono : ∀ {v₁ v₂}, v₁ ≤ v₂ → R v₁ ≤ R v₂ := fun {v₁ v₂} hv =>
    Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hv)) _
  by_cases hsmall : u ≤ 2 ^ m₀
  · have h1 : (u : ℝ) ≤ ((2 ^ m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (hsmall.trans (Nat.le_add_right _ 2))
    have h2 : (1 : ℝ) ≤ (2 + R u) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith [hR_nn u]) (by norm_num)
    calc (u : ℝ) ≤ ((2 ^ m₀ + 2 : ℕ) : ℝ) * 1 := by linarith
      _ ≤ ((2 ^ m₀ + 2 : ℕ) : ℝ) * (2 + R u) ^ (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  · push Not at hsmall
    -- Let `v := u - 1 < i_stop`, so `2 ^ m₀ ≤ v`! Pick `m := Nat.log 2 v ≥ m₀` with `2 ^ m ≤ v < 2 ^ (m + 1)`.
    let v : ℕ := u - 1
    have h2m0 : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
    have hv_lt : v < i_stop := by omega
    have hv_ge : 2 ^ m₀ ≤ v := by omega
    let m : ℕ := Nat.log 2 v
    have hm_ge : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num) hv_ge
    have hpow_le : 2 ^ m ≤ v := Nat.pow_log_le_self 2 (by omega : v ≠ 0)
    have hv_lt_pow : v < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
    have hR_ge : ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ R u := by
      have h1 := ha_rec m hm_ge (lt_of_le_of_lt hpow_le hv_lt)
      have h2 : R (2 ^ m) ≤ R u := hR_mono (by omega)
      have hcast : ((2 ^ m : ℕ) : ℝ) = (2 ^ m : ℝ) := by push_cast; rfl
      rw [hcast]; exact h1.trans h2
    have hu_le : (u : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) + 1 := by
      have : u ≤ 2 * 2 ^ m + 1 := by rw [pow_succ'] at hv_lt_pow; omega
      exact_mod_cast this
    have hpow_le_rpow : ((2 ^ m : ℕ) : ℝ) ≤ (R u) ^ (4 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hR_ge (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have h1_le : (1 : ℝ) ≤ (2 + R u) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by linarith [hR_nn u]) (by norm_num)
    have hRu_le : (R u) ^ (4 / 3 : ℝ) ≤ (2 + R u) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (hR_nn u) (by linarith) (by norm_num)
    have hcoeff : (3 : ℝ) ≤ ((2 ^ m₀ + 2 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
      exact_mod_cast (by omega : 3 ≤ 2 ^ m₀ + 2)
    have hpos : 0 ≤ (2 + R u) ^ (4 / 3 : ℝ) := by positivity
    calc (u : ℝ) ≤ 2 * (R u) ^ (4 / 3 : ℝ) + 1 := by linarith
      _ ≤ 3 * (2 + R u) ^ (4 / 3 : ℝ) := by linarith
      _ ≤ ((2 ^ m₀ + 2 : ℕ) : ℝ) * (2 + R u) ^ (4 / 3 : ℝ) := mul_le_mul_of_nonneg_right hcoeff hpos


end

end SmallParameterStandardMap.TwoPeak.R18
