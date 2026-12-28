module

public import SmallParameterStandardMap.TwoPeak.R18.Step6d2_LimitingWidths

@[expose] public section

/-!
# `R18` Step 6e1: Finite Excursion Pairs, Bijection & Uniform Tightness Bounds (`R04`, `R12`)

Constructs the finite excursion pair measure `pairMeas` and high-pair restriction `highPairMeas`
on `(LiftState Torus × ℝ, SL.ν.prod volume)` at any prelimit stage `(SD, SL)`:
1. Two-sided integer shift `liftShiftZ`, re-rooting invariance `reroot_mp`, and `SL.ν`-a.s.
   vanishing of backward unpaired width `secWm = 0` (via `R04`).
2. Exact left-to-right measure-preserving bijection `toRightEnd`, closed-form height-`J`
   excursion widths `pairWidthFwd` / `pairWidthBwd`, and right-marginal identity.
3. Exact `R04` occupation bound (`≤ R`), dyadic `(4/5)` depth lower bound (`≤ q^{-1/5}`),
   Cauchy–Schwarz end-domination, and uniform stage-independent tightness `pairMeas_tight_bounds`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Two-Sided Integer Shift, Re-Rooting & Vanishing Backward Width -/

/-- Two-sided integer shift on `LiftState X`. -/
def liftShiftZ {X : Type*} (k : ℤ) (x : LiftState X) : LiftState X :=
  (fun t => x.1 (t + k), fun t => x.2.1 (t + k), fun t => x.2.2 (t + k))

lemma liftShiftZ_zero {X : Type*} (x : LiftState X) : liftShiftZ 0 x = x := by
  rcases x with ⟨a, b, c⟩; simp [liftShiftZ]

lemma liftShiftZ_add {X : Type*} (k₁ k₂ : ℤ) (x : LiftState X) :
    liftShiftZ k₁ (liftShiftZ k₂ x) = liftShiftZ (k₁ + k₂) x := by
  rcases x with ⟨a, b, c⟩
  simp only [liftShiftZ, Prod.mk.injEq]
  refine ⟨funext fun t => by rw [add_assoc, add_comm k₁ k₂],
    funext fun t => by rw [add_assoc, add_comm k₁ k₂],
    funext fun t => by rw [add_assoc, add_comm k₁ k₂]⟩

lemma liftShiftZ_ofNat {X : Type*} (n : ℕ) (x : LiftState X) :
    liftShiftZ (n : ℤ) x = liftShift^[n] x :=
  (liftShift_iterate x n).symm

lemma measurable_liftShiftZ {X : Type*} [MeasurableSpace X] (k : ℤ) :
    Measurable (liftShiftZ (X := X) k) :=
  (measurable_pi_iff.mpr fun t =>
      (measurable_pi_apply (X := fun _ : ℤ => X) (t + k)).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) (t + k)).comp
          (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply (X := fun _ : ℤ => ℝ) (t + k)).comp
          (measurable_snd.comp measurable_snd)))

lemma liftShiftZ_mp {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m : ℤ) :
    MeasurePreserving (liftShiftZ m) SL.ν SL.ν := by
  have h1 : MeasurePreserving (liftShiftZ (1 : ℤ)) SL.ν SL.ν := by
    simpa only [show liftShiftZ (1 : ℤ) = (liftShift : LiftState Torus → LiftState Torus) from
      funext fun x => liftShiftZ_ofNat 1 x] using SL.shift_mp
  have hm1 : MeasurePreserving (liftShiftZ (-1 : ℤ)) SL.ν SL.ν := by
    refine ⟨measurable_liftShiftZ (-1), ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_liftShiftZ (-1)) hs]
    have hpre : liftShiftZ (1 : ℤ) ⁻¹' (liftShiftZ (-1 : ℤ) ⁻¹' s) = s := by
      ext x; simp [liftShiftZ_add, liftShiftZ_zero]
    have h1pre := h1.measure_preimage (hs.preimage (measurable_liftShiftZ (-1))).nullMeasurableSet
    rw [hpre] at h1pre
    exact h1pre.symm
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, show liftShiftZ (n : ℤ) = liftShift^[n] from
      funext fun x => liftShiftZ_ofNat n x] using SL.shift_mp.iterate n
  | negSucc n =>
    have hiter : (liftShiftZ (X := Torus) (-1 : ℤ))^[n + 1] =
        liftShiftZ (X := Torus) (Int.negSucc n) := by
      funext x
      have hgen : ∀ r : ℕ, (liftShiftZ (X := Torus) (-1 : ℤ))^[r] x =
          liftShiftZ (X := Torus) (-(r : ℤ)) x := fun r => by
        induction r with
        | zero => simp [liftShiftZ_zero]
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih, liftShiftZ_add]; congr 1; omega
      rw [hgen (n + 1)]; rfl
    rw [← hiter]; exact hm1.iterate (n + 1)

lemma H_shiftZ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m i : ℤ) (x : LiftState Torus) :
    SL.H (liftShiftZ m x) i = SL.H x (i + m) - SL.H x m := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, liftShiftZ_ofNat, SL.H_cocycle]
  | negSucc n =>
    have hback := SL.H_cocycle (liftShiftZ (Int.negSucc n) x) (n + 1)
    have hinv : liftShift^[n + 1] (liftShiftZ (Int.negSucc n) x) = x := by
      rw [← liftShiftZ_ofNat, liftShiftZ_add,
        show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, liftShiftZ_zero]
    have h0 := hback (Int.negSucc n)
    rw [hinv, show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, SL.H_zero] at h0
    have hi := hback (i + Int.negSucc n)
    rw [hinv, show i + Int.negSucc n + ((n + 1 : ℕ) : ℤ) = i by omega] at hi
    linarith

/-- Re-rooting `(x, u) ↦ (liftShiftZ m x, u - SL.H x m)` on `LiftState Torus × ℝ`. -/
noncomputable def reroot {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m : ℤ) (p : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  (liftShiftZ m p.1, p.2 - SL.H p.1 m)

lemma reroot_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (p : LiftState Torus × ℝ) :
    reroot SL 0 p = p := by
  rcases p with ⟨x, u⟩; simp [reroot, liftShiftZ_zero, SL.H_zero]

lemma reroot_add {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m₁ m₂ : ℤ) (p : LiftState Torus × ℝ) :
    reroot SL m₁ (reroot SL m₂ p) = reroot SL (m₁ + m₂) p := by
  rcases p with ⟨x, u⟩; dsimp only [reroot]
  refine Prod.ext (liftShiftZ_add m₁ m₂ x) ?_; rw [H_shiftZ]; ring

lemma measurable_reroot {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m : ℤ) :
    Measurable (reroot SL m) :=
  ((measurable_liftShiftZ m).comp measurable_fst).prodMk
    (measurable_snd.sub ((SL.measurable_H m).comp measurable_fst))

lemma reroot_mp {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (m : ℤ) :
    MeasurePreserving (reroot SL m) (SL.ν.prod (volume : Measure ℝ))
      (SL.ν.prod (volume : Measure ℝ)) := by
  have := SL.isProb
  refine ⟨measurable_reroot SL m, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_reroot SL m) hS,
    Measure.prod_apply (hS.preimage (measurable_reroot SL m)), Measure.prod_apply hS]
  have hslice : ∀ x : LiftState Torus,
      (volume : Measure ℝ) (Prod.mk x ⁻¹' (reroot SL m ⁻¹' S)) =
        (volume : Measure ℝ) (Prod.mk (liftShiftZ m x) ⁻¹' S) := fun x => by
    have hSx : MeasurableSet (Prod.mk (liftShiftZ m x) ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk x ⁻¹' (reroot SL m ⁻¹' S) =
        (fun u => u + (-SL.H x m)) ⁻¹' (Prod.mk (liftShiftZ m x) ⁻¹' S) := by
      ext u; simp [reroot, sub_eq_add_neg]
    rw [hpre, ← Measure.map_apply (measurable_add_const (-SL.H x m)) hSx,
      map_add_right_eq_self (volume : Measure ℝ) (-SL.H x m)]
  rw [lintegral_congr hslice]
  have hm_f : Measurable fun y : LiftState Torus => (volume : Measure ℝ) (Prod.mk y ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  rw [← lintegral_map hm_f (measurable_liftShiftZ m), (liftShiftZ_mp SL m).map_eq]

/-- Backward unpaired width vanishes `SL.ν`-a.s. at every prelimit stage (`SL.eta ≥ 0`). -/
theorem ae_secWm_eq_zero {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    ∀ᵐ x ∂SL.ν, max 0 (⨅ i : ℕ, SL.H x (-(i + 1 : ℤ))) = 0 := by
  have := SL.isProb
  have := isProbabilityMeasure_sec_prob (F.sec k)
  have hm0 : Measurable (fun ω : LiftState Torus => ω.1 0) :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  have htail : ∀ t : ℝ, 0 ≤ t →
      (SL.ν { x | t < Real.log (max (2 : ℝ) (2 * (F.sec k).stepBound (x.1 0))) }).toReal ≤
        (2 * max C₂ 1) * Real.exp (-1 * t) := fun t _ => by
    rw [neg_one_mul]
    by_cases ht2 : t < Real.log 2
    · calc (SL.ν _).toReal ≤ (SL.ν univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
        _ = 1 := by simp
        _ ≤ 2 * Real.exp (-t) := by
            have h1 : Real.exp t ≤ 2 := (Real.exp_le_exp.mpr ht2.le).trans_eq (Real.exp_log two_pos)
            have h2 : (2 : ℝ)⁻¹ ≤ Real.exp (-t) := by
              rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos t) h1
            linarith
        _ ≤ (2 * max C₂ 1) * Real.exp (-t) := mul_le_mul_of_nonneg_right
            (by linarith [le_max_right C₂ 1]) (Real.exp_pos _).le
    · push Not at ht2
      have hsub : SL.ν { x | t < Real.log (max (2 : ℝ) (2 * (F.sec k).stepBound (x.1 0))) } ≤
          (F.sec k).prob { z | t - Real.log 2 < Real.log ((F.sec k).stepBound z) } := by
        have hms : MeasurableSet { z | t - Real.log 2 < Real.log ((F.sec k).stepBound z) } :=
          measurableSet_lt measurable_const (Real.measurable_log.comp (F.sec k).measurable_stepBound)
        rw [← SL.marg_zero, Measure.map_apply hm0 hms]
        refine measure_mono_ae (SL.ae_consistent.mono fun x hx hlt => ?_)
        have hB2 := (hx.2.1.2 0).2.2.2.2.2.2.1
        change t < Real.log (max (2 : ℝ) (2 * (F.sec k).stepBound (x.1 0))) at hlt
        rw [max_eq_right (by linarith), Real.log_mul two_ne_zero (by linarith)] at hlt
        simp only [mem_preimage, mem_ofPred_eq]; linarith
      calc (SL.ν _).toReal ≤ ((F.sec k).prob _).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) hsub
        _ ≤ C₂ * Real.exp (-(t - Real.log 2)) := SD.stepBound_log_tail _ (by linarith)
        _ = (2 * C₂) * Real.exp (-t) := by
            rw [show -(t - Real.log 2) = Real.log 2 + (-t) by ring, Real.exp_add,
              Real.exp_log two_pos]; ring
        _ ≤ (2 * max C₂ 1) * Real.exp (-t) := mul_le_mul_of_nonneg_right
            (by linarith [le_max_left C₂ 1]) (Real.exp_pos _).le
  let P : StationarySL2Process :=
    { Ω := LiftState Torus, μ := SL.ν, isProb := SL.isProb
      shift := liftShift, shift_mp := SL.shift_mp
      stepMat := fun x => (F.sec k).returnDeriv (x.1 0)
      det_one := SL.ae_consistent.mono fun x hx => (hx.2.1.2 0).2.2.2.1
      stepBound := fun x => max 2 (2 * (F.sec k).stepBound (x.1 0))
      bound_ge_two := Eventually.of_forall fun _ => le_max_left _ _
      norm_le_bound := SL.ae_consistent.mono fun x hx =>
        (returnDeriv_opNorm_le_two_stepBound SD (hx.2.1.2 0).1).trans (le_max_right _ _)
      tailC := 2 * max C₂ 1, tailc := 1, tail_pos := ⟨by positivity, zero_lt_one⟩
      log_tail := htail }
  have hsq_to_int : ∀ {f : LiftState Torus → ℝ}, Measurable f →
      Integrable (fun x => (f x) ^ 2) SL.ν → Integrable f SL.ν := fun {f} hf hsq =>
    ((integrable_const (1 : ℝ)).add hsq).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)])
  have hH1_int : Integrable (fun x => SL.H x 1) SL.ν :=
    hsq_to_int (SL.measurable_H 1) SL.integrable_H1_sq
  have heta_int : Integrable SL.eta SL.ν :=
    hsq_to_int SL.measurable_eta SL.integrable_eta_sq
  have hHm1_int : Integrable (fun x => SL.H x (-1)) SL.ν := by
    have heq : (fun x => SL.H x (-1)) = fun x => -SL.H (liftShiftZ (-1) x) 1 := funext fun x => by
      rw [H_shiftZ SL (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, SL.H_zero, zero_sub, neg_neg]
    rw [heq]; exact ((liftShiftZ_mp SL (-1)).integrable_comp_of_integrable hH1_int).neg
  have hWp_int : Integrable (fun x => max 0 (⨅ i : ℕ, SL.H x (i + 1 : ℤ))) SL.ν :=
    ((integrable_const 0).sup hH1_int).mono'
      (measurable_const.max (Measurable.iInf fun i : ℕ => SL.measurable_H ((i : ℤ) + 1))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        by_cases hbdd : BddBelow (range fun i : ℕ => SL.H x (i + 1 : ℤ))
        · exact max_le_max_left 0 (by simpa using ciInf_le hbdd 0)
        · rw [Real.iInf_of_not_bddBelow hbdd, max_self]; exact le_max_left 0 _)
  have hWm_int : Integrable (fun x => max 0 (⨅ i : ℕ, SL.H x (-(i + 1 : ℤ)))) SL.ν :=
    ((integrable_const 0).sup hHm1_int).mono'
      (measurable_const.max (Measurable.iInf fun i : ℕ => SL.measurable_H (-((i : ℤ) + 1)))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        by_cases hbdd : BddBelow (range fun i : ℕ => SL.H x (-(i + 1 : ℤ)))
        · exact max_le_max_left 0 (by simpa using ciInf_le hbdd 0)
        · rw [Real.iInf_of_not_bddBelow hbdd, max_self]; exact le_max_left 0 _)
  have hdrift : ∫ x, SL.H x 1 ∂SL.ν = ∫ x, SL.eta x ∂SL.ν := by
    simpa only [one_mul] using SL.cond_drift (fun _ => 1) 1 measurable_const (fun _ => by norm_num)
  obtain ⟨_, hWm_eq, _⟩ := stationaryExcursionLoss_proof P SL.H SL.eta SL.eta SL.H_zero SL.H_cocycle
    (fun x i => by
      dsimp only [P]; rw [liftShift_iterate]; simpa using SL.H_step_le x (i : ℤ))
    hH1_int heta_int (Eventually.of_forall fun x => abs_of_nonneg (SL.eta_nonneg x))
    (SL.ae_consistent.mono fun x hx => ⟨hx.2.2.2.2.1, hx.2.2.2.2.2⟩) hdrift ⟨hWp_int, hWm_int⟩
  have h0 : ∫ x, max 0 (⨅ i : ℕ, SL.H x (-(i + 1 : ℤ))) ∂SL.ν = 0 :=
    hWm_eq.trans (integral_eq_zero_of_ae (Eventually.of_forall fun x =>
      max_eq_left (neg_nonpos.mpr (SL.eta_nonneg x))))
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => le_max_left 0 _) hWm_int).mp h0

/-! ## 2. Finite Excursion Pairs, Bijection & Closed-Form Height-`J` Widths -/

/-- Left-rooted finite excursion pair of lag `j ≥ 2` at level `u`: `H 0 = 0 < u`, `H j < u`, and
`u < H i` for all `0 < i < j`. -/
def IsFinitePair (H : ℤ → ℝ) (j : ℕ) (u : ℝ) : Prop :=
  2 ≤ j ∧ 0 < u ∧ H (j : ℤ) < u ∧ ∀ i : ℕ, 0 < i → i < j → u < H (i : ℤ)

/-- Right-rooted finite excursion pair of lag `j ≥ 2` at level `u`. -/
def IsFinitePairRev (H : ℤ → ℝ) (j : ℕ) (u : ℝ) : Prop :=
  2 ≤ j ∧ 0 < u ∧ H (-(j : ℤ)) < u ∧ ∀ i : ℕ, 0 < i → i < j → u < H (-(i : ℤ))

lemma IsFinitePair.unique {H : ℤ → ℝ} {j₁ j₂ : ℕ} {u : ℝ}
    (h₁ : IsFinitePair H j₁ u) (h₂ : IsFinitePair H j₂ u) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_gt h₁.2.2.1 (h₂.2.2.2 j₁ (by have := h₁.1; omega) hlt)
  · exact not_lt_of_gt h₂.2.2.1 (h₁.2.2.2 j₂ (by have := h₂.1; omega) hgt)

lemma IsFinitePairRev.unique {H : ℤ → ℝ} {j₁ j₂ : ℕ} {u : ℝ}
    (h₁ : IsFinitePairRev H j₁ u) (h₂ : IsFinitePairRev H j₂ u) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_gt h₁.2.2.1 (h₂.2.2.2 j₁ (by have := h₁.1; omega) hlt)
  · exact not_lt_of_gt h₂.2.2.1 (h₁.2.2.2 j₂ (by have := h₂.1; omega) hgt)

lemma isFinitePair_iff_rev_reroot {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (j : ℕ) (x : LiftState Torus) (u : ℝ) :
    IsFinitePair (SL.H x) j u ↔
      IsFinitePairRev (SL.H (liftShiftZ (j : ℤ) x)) j (u - SL.H x (j : ℤ)) := by
  constructor
  · rintro ⟨hj, hu, hHj, hint⟩
    refine ⟨hj, sub_pos.mpr hHj, ?_, fun i hi0 hij => ?_⟩
    · rw [H_shiftZ, neg_add_cancel, SL.H_zero]; linarith
    · rw [H_shiftZ, show -(i : ℤ) + (j : ℤ) = ((j - i : ℕ) : ℤ) by omega]
      linarith [hint (j - i) (by omega) (by omega)]
  · rintro ⟨hj, hu, hHj, hint⟩
    rw [H_shiftZ, neg_add_cancel, SL.H_zero] at hHj
    refine ⟨hj, by linarith, by linarith, fun i hi0 hij => ?_⟩
    have h := hint (j - i) (by omega) (by omega)
    rw [H_shiftZ, show -((j - i : ℕ) : ℤ) + (j : ℤ) = (i : ℤ) by omega] at h
    linarith

/-- Unique lag `j ≥ 2` of a left-rooted finite excursion pair (`0` if none). -/
noncomputable def pairLag (H : ℤ → ℝ) (u : ℝ) : ℕ :=
  by classical exact if h : ∃ j : ℕ, IsFinitePair H j u then Classical.choose h else 0

lemma pairLag_eq_iff {H : ℤ → ℝ} {u : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    pairLag H u = j ↔ IsFinitePair H j u := by
  classical unfold pairLag
  constructor
  · intro heq; split_ifs at heq with h
    · rw [← heq]; exact Classical.choose_spec h
    · omega
  · intro hp; have hex : ∃ m, IsFinitePair H m u := ⟨j, hp⟩
    simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).unique hp

lemma isFinitePair_pairLag {H : ℤ → ℝ} {u : ℝ} (h : 2 ≤ pairLag H u) :
    IsFinitePair H (pairLag H u) u := (pairLag_eq_iff h).mp rfl

/-- Peak height `max_{0 < i < j} (H i - u)` of a finite excursion pair (`0` if not a pair). -/
noncomputable def pairHeight (H : ℤ → ℝ) (u : ℝ) : ℝ :=
  if h : 2 ≤ pairLag H u then
    (Finset.Ioo 0 (pairLag H u)).sup' ⟨1, Finset.mem_Ioo.mpr ⟨by omega, h⟩⟩
      (fun i => H (i : ℤ) - u)
  else 0

lemma measurableSet_isFinitePair {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (j : ℕ) :
    MeasurableSet { p : LiftState Torus × ℝ | IsFinitePair (SL.H p.1) j p.2 } := by
  have heq : { p : LiftState Torus × ℝ | IsFinitePair (SL.H p.1) j p.2 } =
      { _p | 2 ≤ j } ∩ ({ p | 0 < p.2 } ∩ ({ p | SL.H p.1 (j : ℤ) < p.2 } ∩
        ⋂ i ∈ Finset.Ioo 0 j, { p | p.2 < SL.H p.1 (i : ℤ) })) := by
    ext p; simp [IsFinitePair, Finset.mem_Ioo]
  rw [heq]
  exact MeasurableSet.const _ |>.inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt ((SL.measurable_H (j : ℤ)).comp measurable_fst) measurable_snd).inter
        (Finset.measurableSet_biInter _ fun i _ =>
          measurableSet_lt measurable_snd ((SL.measurable_H (i : ℤ)).comp measurable_fst))))

lemma measurable_pairLag {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun p : LiftState Torus × ℝ => pairLag (SL.H p.1) p.2 := by
  refine measurable_to_countable' fun j => ?_
  by_cases hj : 2 ≤ j
  · have hpre : (fun p : LiftState Torus × ℝ => pairLag (SL.H p.1) p.2) ⁻¹' {j} =
        { p | IsFinitePair (SL.H p.1) j p.2 } := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]; exact pairLag_eq_iff hj
    rw [hpre]; exact measurableSet_isFinitePair SL j
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have hpre : (fun p : LiftState Torus × ℝ => pairLag (SL.H p.1) p.2) ⁻¹' {0} =
          (⋃ m : ℕ, { p | IsFinitePair (SL.H p.1) m p.2 })ᶜ := by
        ext p; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro h0 ⟨m, hm⟩
          have heq := (pairLag_eq_iff hm.1).mpr hm
          have := hm.1; omega
        · intro hno; classical unfold pairLag
          simp only [hno, ↓reduceDIte]
      rw [hpre]; exact (MeasurableSet.iUnion fun m => measurableSet_isFinitePair SL m).compl
    · have hpre : (fun p : LiftState Torus × ℝ => pairLag (SL.H p.1) p.2) ⁻¹' {1} = ∅ := by
        ext p; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h1; classical unfold pairLag at h1
        by_cases hex : ∃ j, IsFinitePair (SL.H p.1) j p.2
        · simp only [hex, ↓reduceDIte] at h1
          have := (Classical.choose_spec hex).1; omega
        · simp only [hex, ↓reduceDIte] at h1; omega
      rw [hpre]; exact MeasurableSet.empty

lemma measurable_of_nat_partition {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {idx : α → ℕ} (hidx : Measurable idx) (g : ℕ → α → β) (hg : ∀ n, Measurable (g n)) :
    Measurable fun a => g (idx a) a := fun s hs => by
  have heq : (fun a => g (idx a) a) ⁻¹' s = ⋃ n : ℕ, (idx ⁻¹' {n}) ∩ (g n ⁻¹' s) := by
    ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨idx a, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (hidx (MeasurableSingletonClass.measurableSet_singleton n)).inter (hg n hs)

lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a => s.sup' hs (fun i => f i a) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have heq : (fun a => (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => max (f i a) (t.sup' ht (fun j => f j a)) := funext fun a => Finset.sup'_cons _ _
    rw [heq]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a => s.inf' hs (fun i => f i a) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have heq : (fun a => (Finset.cons i t hi).inf' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => min (f i a) (t.inf' ht (fun j => f j a)) := funext fun a => Finset.inf'_cons _ _
    rw [heq]
    exact (hf i (Finset.mem_cons_self i t)).min
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

lemma measurable_pairHeight {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    Measurable fun p : LiftState Torus × ℝ => pairHeight (SL.H p.1) p.2 := by
  let g (j : ℕ) (p : LiftState Torus × ℝ) : ℝ :=
    if h : 2 ≤ j then
      (Finset.Ioo 0 j).sup' ⟨1, Finset.mem_Ioo.mpr ⟨by omega, h⟩⟩ (fun i => SL.H p.1 (i : ℤ) - p.2)
    else 0
  have heq : (fun p : LiftState Torus × ℝ => pairHeight (SL.H p.1) p.2) =
      fun p => g (pairLag (SL.H p.1) p.2) p := rfl
  rw [heq]
  refine measurable_of_nat_partition (measurable_pairLag SL) g fun j => ?_
  dsimp only [g]
  split_ifs with h
  · exact measurable_finset_sup' _ fun i _ =>
      ((SL.measurable_H (i : ℤ)).comp measurable_fst).sub measurable_snd
  · exact measurable_const

/-- Base finite excursion pair measure `ℳ` on `LiftState Torus × ℝ`. -/
noncomputable def pairMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) : Measure (LiftState Torus × ℝ) :=
  (SL.ν.prod (volume : Measure ℝ)).restrict { p | 2 ≤ pairLag (SL.H p.1) p.2 }

/-- High-excursion pair measure `ℳ|_{H ≥ J}` on `LiftState Torus × ℝ`. -/
noncomputable def highPairMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ) : Measure (LiftState Torus × ℝ) :=
  (SL.ν.prod (volume : Measure ℝ)).restrict
    { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 }

/-- Re-root a left-rooted excursion pair at its right endpoint `(shift^j x, u - H x j)`. -/
noncomputable def toRightEnd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (p : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  reroot SL (pairLag (SL.H p.1) p.2 : ℤ) p

lemma measurable_toRightEnd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) : Measurable (toRightEnd SL) :=
  measurable_of_nat_partition (measurable_pairLag SL) (fun j => reroot SL (j : ℤ))
    (fun j => measurable_reroot SL (j : ℤ))

/-- Closed-form forward height-`J` excursion width `W_{+, J}(H)`. -/
noncomputable def pairWidthFwd (H : ℤ → ℝ) (J : ℝ) : ℝ :=
  max 0 (⨆ i : ℕ, min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
    (fun r => H ((r + 1 : ℕ) : ℤ))) (H ((i + 1 : ℕ) : ℤ) - J))

/-- Closed-form backward height-`J` excursion width `W_{-, J}(H)`. -/
noncomputable def pairWidthBwd (H : ℤ → ℝ) (J : ℝ) : ℝ :=
  max 0 (⨆ i : ℕ, min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
    (fun r => H (-((r + 1 : ℕ) : ℤ)))) (H (-((i + 1 : ℕ) : ℤ)) - J))

lemma pairWidthFwd_le_max_H1 (H : ℤ → ℝ) (J : ℝ) : pairWidthFwd H J ≤ max 0 (H 1) := by
  refine max_le (le_max_left 0 _) ?_
  by_cases hbdd : BddAbove (range fun i : ℕ =>
      min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r => H ((r + 1 : ℕ) : ℤ))) (H ((i + 1 : ℕ) : ℤ) - J))
  · refine (ciSup_le fun i => (min_le_left _ _).trans ?_).trans (le_max_right 0 _)
    exact Finset.inf'_le (fun r => H ((r + 1 : ℕ) : ℤ)) (Finset.mem_range.mpr (Nat.succ_pos i))
  · rw [Real.iSup_of_not_bddAbove hbdd]; exact le_max_left 0 _

lemma pairWidthBwd_le_max_Hm1 (H : ℤ → ℝ) (J : ℝ) : pairWidthBwd H J ≤ max 0 (H (-1)) := by
  refine max_le (le_max_left 0 _) ?_
  by_cases hbdd : BddAbove (range fun i : ℕ =>
      min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r => H (-((r + 1 : ℕ) : ℤ)))) (H (-((i + 1 : ℕ) : ℤ)) - J))
  · refine (ciSup_le fun i => (min_le_left _ _).trans ?_).trans (le_max_right 0 _)
    exact Finset.inf'_le (fun r => H (-((r + 1 : ℕ) : ℤ))) (Finset.mem_range.mpr (Nat.succ_pos i))
  · rw [Real.iSup_of_not_bddAbove hbdd]; exact le_max_left 0 _

lemma measurable_pairWidthFwd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ) :
    Measurable fun x => pairWidthFwd (SL.H x) J :=
  measurable_const.max (Measurable.iSup fun i =>
    (measurable_finset_inf' Finset.nonempty_range_add_one
      fun r _ => SL.measurable_H ((r + 1 : ℕ) : ℤ)).min
      ((SL.measurable_H ((i + 1 : ℕ) : ℤ)).sub measurable_const))

lemma measurable_pairWidthBwd {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ) :
    Measurable fun x => pairWidthBwd (SL.H x) J :=
  measurable_const.max (Measurable.iSup fun i =>
    (measurable_finset_inf' Finset.nonempty_range_add_one
      fun r _ => SL.measurable_H (-((r + 1 : ℕ) : ℤ))).min
      ((SL.measurable_H (-((i + 1 : ℕ) : ℤ))).sub measurable_const))

end SmallParameterStandardMap.TwoPeak.R18
