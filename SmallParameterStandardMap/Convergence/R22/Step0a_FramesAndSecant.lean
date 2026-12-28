module

public import SmallParameterStandardMap.Convergence.R27.Step6a_SectionAndCovariance
public import SmallParameterStandardMap.Convergence.R19

@[expose] public section

/-!
# R22 Step 0a: Analytic Frame Family, Measurable Signed Secant, and Borel Directional Profile

Constructs the concrete `MarkedProfileGrid` frame family and canonical Borel profile jet
`(r22MarkProfile, r22MarkProfileDeriv)` for `R22` (`30f2d9e1504c6aea`):
1. `r22FrameFamily` & `r22FrameIdx`: 8 real-analytic invertible frames
   `actionFrame (± 2π D_± / A) * (1 or reversalFrame)` on `A ∈ (0, ∞)`, with exact determinant
   matching `(P_mark/Q_mark).label.multiplier` and measurable selection from `CrossingCode`.
2. `measurable_borelSignedSecant`: joint measurability of the past signed secant sum
   `borelSignedSecant` via `measurable_limUnder_complete` and explicit `2×2` inverse formulas.
3. `borelDirDeriv`, `r22MarkProfile`, `r22MarkProfileDeriv`: jointly Borel measurable canonical
   profile value `F = c + G` and directional derivative `F^{dir}` (`R22` eq. (23)–(28)), together
   with exact evaluation lemmas at regular crossings.
4. Helper algebraic lemmas migrated from `R22` (`inner_arm_unified_shape_bound`,
   `exists_central_disk_degree`, `directional_profile_eq_approxDeriv`,
   `canonical_profile_rectangle_from_taylor_subtracted`).
-/

namespace SmallParameterStandardMap.R22.Step0

open MeasureTheory Filter Set Finset Polynomial
open scoped BigOperators Topology Matrix ENNReal Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6

/-! ## 1. Analytic Invertible Frame Family `r22FrameFamily` & Measurable Index `r22FrameIdx` -/

/-- The `k`-th real-analytic invertible `2×2` frame on `A ∈ (0, ∞)` for `R22`:
- `k < 8`: encodes `(useRev, useMinus, isNeg)` via `k = 4*useRev + 2*useMinus + isNeg`,
  giving `actionFrame (± 2π D_± / A) * (if useRev then reversalFrame else 1)`.
- `k ≥ 8`: identity matrix `1`. -/
noncomputable def r22FrameFamily (D_plus D_minus : ℝ) (k : ℕ) (A : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k < 8 then
    let useRev : Bool := decide (k / 4 = 1)
    let useMinus : Bool := decide ((k / 2) % 2 = 1)
    let isNeg : Bool := decide (k % 2 = 1)
    let D_k : ℝ := if useMinus then D_minus else D_plus
    let s_k : ℝ := (if isNeg then (-1 : ℝ) else 1) * (2 * Real.pi * D_k / A)
    if useRev then actionFrame s_k * reversalFrame else actionFrame s_k
  else 1

lemma actionFrame_det (s : ℝ) : (actionFrame s).det = -s / (2 * Real.pi) ^ 2 := by
  rw [actionFrame, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma reversalFrame_det : reversalFrame.det = -1 := by
  rw [reversalFrame, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma actionFrame_mul_reversalFrame_det (s : ℝ) :
    (actionFrame s * reversalFrame).det = s / (2 * Real.pi) ^ 2 := by
  rw [Matrix.det_mul, actionFrame_det, reversalFrame_det]; ring

lemma r22FrameFamily_analytic (D_plus D_minus : ℝ) (k : ℕ) (u v : Fin 2) :
    AnalyticOnNhd ℝ (fun A => r22FrameFamily D_plus D_minus k A u v) (Ioi 0) := by
  have hinv : AnalyticOnNhd ℝ (fun A : ℝ => A⁻¹) (Ioi 0) :=
    fun A (hA : 0 < A) => analyticAt_inv hA.ne'
  have hdiv : ∀ c : ℝ, AnalyticOnNhd ℝ (fun A : ℝ => c / A) (Ioi 0) := fun c => by
    simpa only [div_eq_mul_inv] using (analyticOnNhd_const (v := c)).mul hinv
  by_cases hk : k < 8
  · simp only [r22FrameFamily, hk, ↓reduceIte]
    by_cases hrev : decide (k / 4 = 1) = true
    · simp only [hrev, ↓reduceIte]
      have hmul : ∀ A, (actionFrame ((if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
          (2 * Real.pi * (if decide ((k / 2) % 2 = 1) then D_minus else D_plus) / A)) *
          reversalFrame) u v =
          match u, v with
          | 0, 0 => 0
          | 0, 1 => -(2 * Real.pi)⁻¹
          | 1, 0 => ((if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
              (if decide ((k / 2) % 2 = 1) then D_minus else D_plus)) / A
          | 1, 1 => -(((if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
              (if decide ((k / 2) % 2 = 1) then D_minus else D_plus)) / A) := by
        intro A
        fin_cases u <;> fin_cases v <;>
          simp [actionFrame, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]
        · by_cases h1 : k / 2 % 2 = 1 <;> by_cases h2 : k % 2 = 1 <;>
            simp [h1, h2] <;> field_simp [Real.pi_ne_zero]
        · by_cases h1 : k / 2 % 2 = 1 <;> by_cases h2 : k % 2 = 1 <;>
            simp [h1, h2] <;> field_simp [Real.pi_ne_zero]
      simp_rw [hmul]
      fin_cases u <;> fin_cases v
      · exact analyticOnNhd_const
      · exact analyticOnNhd_const
      · exact hdiv _
      · exact (hdiv _).neg
    · simp only [hrev, Bool.false_eq_true, ↓reduceIte]
      have hact : ∀ A, actionFrame ((if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
          (2 * Real.pi * (if decide ((k / 2) % 2 = 1) then D_minus else D_plus) / A)) u v =
          match u, v with
          | 0, 0 => (2 * Real.pi)⁻¹
          | 0, 1 => 0
          | 1, 0 => ((if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
              (if decide ((k / 2) % 2 = 1) then D_minus else D_plus)) / A
          | 1, 1 => -(((if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
              (if decide ((k / 2) % 2 = 1) then D_minus else D_plus)) / A) := by
        intro A
        fin_cases u <;> fin_cases v <;> simp [actionFrame]
        · by_cases h1 : k / 2 % 2 = 1 <;> by_cases h2 : k % 2 = 1 <;>
            simp [h1, h2] <;> field_simp [Real.pi_ne_zero]
        · by_cases h1 : k / 2 % 2 = 1 <;> by_cases h2 : k % 2 = 1 <;>
            simp [h1, h2] <;> field_simp [Real.pi_ne_zero]
      simp_rw [hact]
      fin_cases u <;> fin_cases v
      · exact analyticOnNhd_const
      · exact analyticOnNhd_const
      · exact hdiv _
      · exact (hdiv _).neg
  · simp only [r22FrameFamily, hk, ↓reduceIte]
    exact analyticOnNhd_const

lemma r22FrameFamily_det_ne_zero {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (k : ℕ) {A : ℝ} (hA : 0 < A) :
    (r22FrameFamily D_plus D_minus k A).det ≠ 0 := by
  by_cases hk : k < 8
  · simp only [r22FrameFamily, hk, ↓reduceIte]
    have hD : 0 < (if decide ((k / 2) % 2 = 1) then D_minus else D_plus) := by
      split_ifs <;> linarith
    have hsgn : (if decide (k % 2 = 1) then (-1 : ℝ) else 1) ≠ 0 := by
      split_ifs <;> norm_num
    have hs_ne : (if decide (k % 2 = 1) then (-1 : ℝ) else 1) *
        (2 * Real.pi * (if decide ((k / 2) % 2 = 1) then D_minus else D_plus) / A) ≠ 0 :=
      mul_ne_zero hsgn (div_ne_zero (mul_ne_zero (by positivity) hD.ne') hA.ne')
    have hsq_ne : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
    by_cases hrev : decide (k / 4 = 1) = true
    · simp only [hrev, ↓reduceIte, actionFrame_mul_reversalFrame_det]
      exact div_ne_zero hs_ne hsq_ne
    · simp only [hrev, Bool.false_eq_true, ↓reduceIte, actionFrame_det]
      exact div_ne_zero (neg_ne_zero.mpr hs_ne) hsq_ne
  · simp only [r22FrameFamily, hk, ↓reduceIte, Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Deterministic measurable frame index selector from `CrossingCode` and orientation `useRev`. -/
noncomputable def r22FrameIdx (D_plus D_minus : ℝ) (useRev : Bool) (c : CrossingCode) : ℕ :=
  let A : ℝ := c.2.1
  let mul : ℝ := c.2.2.1
  let useMinus : Bool :=
    decide (|A * |mul| - D_minus / (2 * Real.pi)| < |A * |mul| - D_plus / (2 * Real.pi)|)
  let isNeg : Bool := decide ((if useRev then mul else -mul) < 0)
  (if useRev then 4 else 0) + (if useMinus then 2 else 0) + (if isNeg then 1 else 0)

lemma measurable_r22FrameIdx (D_plus D_minus : ℝ) (useRev : Bool) :
    Measurable (r22FrameIdx D_plus D_minus useRev) := by
  have hA : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
  have hmul : Measurable (fun c : CrossingCode => c.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hprod : Measurable (fun c : CrossingCode => c.2.1 * |c.2.2.1|) := hA.mul hmul.abs
  have hm1 : MeasurableSet { c : CrossingCode |
      |c.2.1 * |c.2.2.1| - D_minus / (2 * Real.pi)| < |c.2.1 * |c.2.2.1| - D_plus / (2 * Real.pi)| } :=
    measurableSet_lt (hprod.sub measurable_const).abs (hprod.sub measurable_const).abs
  have hm2 : MeasurableSet { c : CrossingCode | (if useRev then c.2.2.1 else -c.2.2.1) < 0 } :=
    measurableSet_lt (by cases useRev <;> [exact hmul.neg; exact hmul]) measurable_const
  have hterm1 : Measurable (fun c : CrossingCode =>
      if decide (|c.2.1 * |c.2.2.1| - D_minus / (2 * Real.pi)| <
        |c.2.1 * |c.2.2.1| - D_plus / (2 * Real.pi)|) then (2 : ℕ) else 0) := by
    have heq : (fun c : CrossingCode =>
        if decide (|c.2.1 * |c.2.2.1| - D_minus / (2 * Real.pi)| <
          |c.2.1 * |c.2.2.1| - D_plus / (2 * Real.pi)|) then (2 : ℕ) else 0) =
        fun c => if c ∈ { c : CrossingCode |
          |c.2.1 * |c.2.2.1| - D_minus / (2 * Real.pi)| <
            |c.2.1 * |c.2.2.1| - D_plus / (2 * Real.pi)| } then 2 else 0 := by
      funext c; by_cases h : |c.2.1 * |c.2.2.1| - D_minus / (2 * Real.pi)| <
        |c.2.1 * |c.2.2.1| - D_plus / (2 * Real.pi)| <;> simp [h]
    rw [heq]; exact Measurable.ite hm1 measurable_const measurable_const
  have hterm2 : Measurable (fun c : CrossingCode =>
      if decide ((if useRev then c.2.2.1 else -c.2.2.1) < 0) then (1 : ℕ) else 0) := by
    have heq : (fun c : CrossingCode =>
        if decide ((if useRev then c.2.2.1 else -c.2.2.1) < 0) then (1 : ℕ) else 0) =
        fun c => if c ∈ { c : CrossingCode | (if useRev then c.2.2.1 else -c.2.2.1) < 0 } then 1 else 0 := by
      funext c; by_cases h : (if useRev then c.2.2.1 else -c.2.2.1) < 0 <;> simp [h]
    rw [heq]; exact Measurable.ite hm2 measurable_const measurable_const
  exact (measurable_const.add hterm1).add hterm2

/-- On any crossing satisfying `T.action_labels`, `r22FrameFamily` at `r22FrameIdx` reproduces
the exact physical-to-coordinate frame `actionFrame s * (if useRev then reversalFrame else 1)`
and its determinant equals `W.label.multiplier`. -/
lemma r22FrameFamily_r22FrameIdx_eq {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (useRev : Bool) {γ : ℝ} (W : LabeledCrossing γ) {s : ℝ} (hs : s ≠ 0)
    (hmul : W.label.multiplier = (if useRev then (1 : ℝ) else -1) * s / (2 * Real.pi) ^ 2)
    (hscale : W.label.scale = 2 * Real.pi * D_plus / |s| ∨ W.label.scale = 2 * Real.pi * D_minus / |s|) :
    r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus useRev W.encode) W.label.scale =
      (if useRev then actionFrame s * reversalFrame else actionFrame s) ∧
    (r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus useRev W.encode) W.label.scale).det =
      W.label.multiplier := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have hmul_abs : |W.label.multiplier| = |s| / (2 * Real.pi) ^ 2 := by
    rw [hmul, abs_div, abs_mul, abs_pow, abs_of_pos hpi]
    have h1 : |(if useRev then (1 : ℝ) else -1)| = 1 := by cases useRev <;> norm_num
    rw [h1, one_mul]
  have hmul_sgn : (if useRev then W.label.multiplier else -W.label.multiplier) < 0 ↔ s < 0 := by
    have hsq : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos hpi
    cases useRev
    · simp only [Bool.false_eq_true, ↓reduceIte, hmul, neg_one_mul, neg_div, neg_neg]
      exact ⟨fun h => (div_neg_iff.mp h).resolve_left (fun h1 => by linarith [h1.2]) |>.1,
        fun h => div_neg_of_neg_of_pos h hsq⟩
    · simp only [↓reduceIte, hmul, one_mul]
      exact ⟨fun h => (div_neg_iff.mp h).resolve_left (fun h1 => by linarith [h1.2]) |>.1,
        fun h => div_neg_of_neg_of_pos h hsq⟩
  have hA_mul : ∀ D : ℝ, W.label.scale = 2 * Real.pi * D / |s| →
      W.label.scale * |W.label.multiplier| = D / (2 * Real.pi) := fun D hD => by
    rw [hD, hmul_abs]; field_simp [hpi.ne', hs_abs.ne']
  have hlt_D : 0 < |D_minus / (2 * Real.pi) - D_plus / (2 * Real.pi)| :=
    abs_pos.mpr (sub_ne_zero.mpr (div_lt_div_of_pos_right hDm hpi).ne')
  have hidx_lt : r22FrameIdx D_plus D_minus useRev W.encode < 8 := by
    unfold r22FrameIdx; cases useRev <;> simp <;> split_ifs <;> omega
  have hbits_pure : ∀ (b0 b1 b2 : Bool),
      let idx := (if b0 then 4 else 0) + (if b1 then 2 else 0) + (if b2 then 1 else 0)
      decide (idx / 4 = 1) = b0 ∧ decide ((idx / 2) % 2 = 1) = b1 ∧ decide (idx % 2 = 1) = b2 := by
    decide
  have hbits :
      decide (r22FrameIdx D_plus D_minus useRev W.encode / 4 = 1) = useRev ∧
      decide ((r22FrameIdx D_plus D_minus useRev W.encode / 2) % 2 = 1) =
        decide (|W.label.scale * |W.label.multiplier| - D_minus / (2 * Real.pi)| <
          |W.label.scale * |W.label.multiplier| - D_plus / (2 * Real.pi)|) ∧
      decide (r22FrameIdx D_plus D_minus useRev W.encode % 2 = 1) =
        decide ((if useRev then W.label.multiplier else -W.label.multiplier) < 0) :=
    hbits_pure useRev _ _
  have hs_eq : (if decide (r22FrameIdx D_plus D_minus useRev W.encode % 2 = 1) then (-1 : ℝ) else 1) *
      (2 * Real.pi * (if decide ((r22FrameIdx D_plus D_minus useRev W.encode / 2) % 2 = 1)
        then D_minus else D_plus) / W.label.scale) = s := by
    rw [hbits.2.1, hbits.2.2]
    have hD_match : (if decide (|W.label.scale * |W.label.multiplier| - D_minus / (2 * Real.pi)| <
        |W.label.scale * |W.label.multiplier| - D_plus / (2 * Real.pi)|) then D_minus else D_plus) =
        W.label.scale * |s| / (2 * Real.pi) := by
      rcases hscale with hP | hM
      · have hprod := hA_mul D_plus hP
        have hnot : ¬ (|W.label.scale * |W.label.multiplier| - D_minus / (2 * Real.pi)| <
            |W.label.scale * |W.label.multiplier| - D_plus / (2 * Real.pi)|) := by
          rw [hprod, sub_self, abs_zero, not_lt]; exact abs_nonneg _
        rw [decide_eq_false hnot]; simp only [Bool.false_eq_true, ↓reduceIte, hP]
        field_simp [hpi.ne', hs_abs.ne']
      · have hprod := hA_mul D_minus hM
        have hyes : |W.label.scale * |W.label.multiplier| - D_minus / (2 * Real.pi)| <
            |W.label.scale * |W.label.multiplier| - D_plus / (2 * Real.pi)| := by
          rw [hprod, sub_self, abs_zero]; exact hlt_D
        rw [decide_eq_true hyes]; simp only [↓reduceIte, hM]
        field_simp [hpi.ne', hs_abs.ne']
    rw [hD_match]
    have hA_ne : W.label.scale ≠ 0 := W.label.scale_pos.ne'
    have hcancel : 2 * Real.pi * (W.label.scale * |s| / (2 * Real.pi)) / W.label.scale = |s| := by
      field_simp [hpi.ne', hA_ne]
    rw [hcancel]
    by_cases hneg : s < 0
    · have h1 : (if useRev then W.label.multiplier else -W.label.multiplier) < 0 := hmul_sgn.mpr hneg
      simp only [decide_eq_true h1, ↓reduceIte, abs_of_neg hneg]; ring
    · have h1 : ¬ ((if useRev then W.label.multiplier else -W.label.multiplier) < 0) :=
        fun hc => hneg (hmul_sgn.mp hc)
      simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (not_lt.mp hneg),
        one_mul]
  have hmat : r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus useRev W.encode) W.label.scale =
      if useRev then actionFrame s * reversalFrame else actionFrame s := by
    unfold r22FrameFamily
    simp only [hidx_lt, ↓reduceIte]
    rw [hbits.1, hs_eq]
  refine ⟨hmat, ?_⟩
  rw [hmat]
  cases useRev
  · simp [actionFrame_det, hmul, neg_div]
  · simp only [↓reduceIte, actionFrame_mul_reversalFrame_det, hmul, one_mul]

/-! ## 2. Measurability of `borelSignedSecant` and `borelDirDeriv` -/

private lemma scheduleLiftDeriv_inv_eq (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d j z)⁻¹ = !![0, 1; -1, 2 + A * d.entry j.natAbs * Real.cos z.1] := by
  have hdet : (scheduleLiftDeriv A d j z).det = 1 := by
    rw [scheduleLiftDeriv, Matrix.det_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext u v; fin_cases u <;> fin_cases v <;> simp [scheduleLiftDeriv]

lemma measurable_scheduleTwoSidedOrb {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA : α → ℝ} {fz : α → ℝ × ℝ} (hA : Measurable fA) (hz : Measurable fz) (i₀ j : ℤ) :
    Measurable (fun a => scheduleTwoSidedOrb (fA a) d i₀ (fz a) j) := by
  cases j with
  | ofNat n =>
      induction n with
      | zero => exact hz
      | succ n ih =>
          simp only [scheduleTwoSidedOrb, scheduleLiftIter, scheduleLift]
          exact (((measurable_const.mul ih.fst).add ((hA.mul measurable_const).mul
            (Real.continuous_sin.measurable.comp ih.fst))).sub ih.snd).prodMk ih.fst
  | negSucc k =>
      have hpast : ∀ m : ℕ, Measurable (fun a => scheduleLiftPast (fA a) d i₀ m (fz a)) := by
        intro m; induction m with
        | zero => exact hz
        | succ m ih =>
            simp only [scheduleLiftPast, scheduleLiftInv]
            exact ih.snd.prodMk (((measurable_const.mul ih.snd).add ((hA.mul measurable_const).mul
              (Real.continuous_sin.measurable.comp ih.snd))).sub ih.fst)
      exact hpast (k + 1)

lemma measurable_scheduleVecPast {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA : α → ℝ} {fz fv : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hv : Measurable fv) (i₀ : ℤ) (k : ℕ) :
    Measurable (fun a => scheduleVecPast (fA a) d i₀ (fz a) (fv a) k) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
      have hz_j := measurable_scheduleTwoSidedOrb (d := d) hA hz i₀ (-((k + 1 : ℕ) : ℤ))
      have hrew : (fun a => scheduleVecPast (fA a) d i₀ (fz a) (fv a) (k + 1)) =
          fun a =>
            ((scheduleVecPast (fA a) d i₀ (fz a) (fv a) k).2,
             -(scheduleVecPast (fA a) d i₀ (fz a) (fv a) k).1 +
               (2 + fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
                 Real.cos (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1) *
               (scheduleVecPast (fA a) d i₀ (fz a) (fv a) k).2) := by
        funext a; simp only [scheduleVecPast, scheduleLiftDeriv_inv_eq, matApp, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
      rw [hrew]
      exact ih.snd.prodMk (ih.fst.neg.add ((measurable_const.add ((hA.mul measurable_const).mul
        (Real.continuous_cos.measurable.comp hz_j.fst))).mul ih.snd))

lemma measurable_scheduleVarPast {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA fa : α → ℝ} {fz fV : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (hV : Measurable fV) (ha : Measurable fa)
    (i₀ : ℤ) (k : ℕ) :
    Measurable (fun a => scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) k) := by
  induction k with
  | zero => exact hV
  | succ k ih =>
      have hz_j := measurable_scheduleTwoSidedOrb (d := d) hA hz i₀ (-((k + 1 : ℕ) : ℤ))
      have hb1 : Measurable (fun a => fa a * fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
          Real.sin (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1) :=
        ((ha.mul hA).mul measurable_const).mul (Real.continuous_sin.measurable.comp hz_j.fst)
      have hrew : (fun a => scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) (k + 1)) =
          fun a =>
            ((scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) k).2,
             -((scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) k).1 -
               fa a * fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
                 Real.sin (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1) +
               (2 + fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
                 Real.cos (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1) *
               (scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) k).2) := by
        funext a; simp only [scheduleVarPast, scheduleLiftDeriv_inv_eq, matApp, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_sub, Prod.snd_sub,
          sub_zero]; ring_nf
      rw [hrew]
      exact ih.snd.prodMk ((ih.fst.sub hb1).neg.add ((measurable_const.add
        ((hA.mul measurable_const).mul (Real.continuous_cos.measurable.comp hz_j.fst))).mul ih.snd))

lemma measurable_borelSignedSecant {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fA fa : α → ℝ} {fz fe fV : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (he : Measurable fe) (hV : Measurable fV)
    (ha : Measurable fa) (i₀ : ℤ) :
    Measurable (fun a => borelSignedSecant (fA a) d i₀ (fz a) (fe a) (fV a) (fa a)) := by
  refine measurable_limUnder_complete fun M => Finset.measurable_sum (Finset.range M) fun k _ => ?_
  have hzj := measurable_scheduleTwoSidedOrb (d := d) hA hz i₀ (-((k + 1 : ℕ) : ℤ))
  have hej := measurable_scheduleVecPast (d := d) hA hz he i₀ (k + 1)
  have hejn := measurable_scheduleVecPast (d := d) hA hz he i₀ k
  have hVj := measurable_scheduleVarPast (d := d) hA hz hV ha i₀ (k + 1)
  have hd2_1 : Measurable (fun a => -(fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
      Real.sin (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1 *
      (scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) (k + 1)).1 *
      (scheduleVecPast (fA a) d i₀ (fz a) (fe a) (k + 1)).1)) :=
    ((((hA.mul measurable_const).mul (Real.continuous_sin.measurable.comp hzj.fst)).mul
      hVj.fst).mul hej.fst).neg
  have hdA_1 : Measurable (fun a => fa a * fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
      Real.cos (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1 *
      (scheduleVecPast (fA a) d i₀ (fz a) (fe a) (k + 1)).1) :=
    (((ha.mul hA).mul measurable_const).mul (Real.continuous_cos.measurable.comp hzj.fst)).mul hej.fst
  have hrew : (fun a => scheduleSecantTerm (fA a) d i₀ (fz a) (fe a) (fV a) (fa a) k) =
      fun a => -((scheduleVecPast (fA a) d i₀ (fz a) (fe a) k).2 *
        (-(fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
          Real.sin (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1 *
          (scheduleVarPast (fA a) d i₀ (fz a) (fV a) (fa a) (k + 1)).1 *
          (scheduleVecPast (fA a) d i₀ (fz a) (fe a) (k + 1)).1) +
        fa a * fA a * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
          Real.cos (scheduleTwoSidedOrb (fA a) d i₀ (fz a) (-((k + 1 : ℕ) : ℤ))).1 *
          (scheduleVecPast (fA a) d i₀ (fz a) (fe a) (k + 1)).1)) := by
    funext a; simp only [scheduleSecantTerm, scheduleLiftDeriv2, det2, Prod.fst_add, Prod.snd_add]; ring
  rw [hrew]; exact (hejn.snd.mul (hd2_1.add hdA_1)).neg

/-- Explicit Borel directional profile derivative `F^{dir}(t)` (`R22` eq. (24)–(28)). -/
noncomputable def borelDirDeriv (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (z₀ Y : ℝ × ℝ) (t : ℝ) : ℝ :=
  let G' : ℝ := borelIterDeriv 1 (borelShearSeries B A d i₀.val z₀ Y) t
  let z_t : ℝ × ℝ := borelGamma A d i₀.val z₀ Y 0 t
  let y_t : ℝ × ℝ := borelGammaDeriv A d i₀.val z₀ Y 0 t
  let E_t : ℝ × ℝ := borelCurveE B A d i₀ z₀ Y t
  let c_t : ℝ := borelCurveCoeffC B A d i₀ z₀ Y t
  let D₀' : ℝ × ℝ := borelDerivVec (borelCompSeq B A d i₀.val z₀ Y 0) t
  let y₀' : ℝ × ℝ := borelDerivVec (borelGammaDeriv A d i₀.val z₀ Y 0) t
  G' + B.det * borelSignedSecant A d i₀.val z_t E_t y_t 0 - B.det * det2 E_t (D₀' + c_t • y₀')

lemma measurable_borelDirDeriv {α : Type*} [MeasurableSpace α] {d : SineSchedule}
    {fB : α → Matrix (Fin 2) (Fin 2) ℝ} {fA : α → ℝ}
    {fz₀ fY : α → ℝ × ℝ} {ft : α → ℝ}
    (hB : ∀ u v : Fin 2, Measurable (fun a => fB a u v))
    (hA : Measurable fA) (hz₀ : Measurable fz₀) (hY : Measurable fY) (ht : Measurable ft)
    (i₀ : Fin d.period) :
    Measurable (fun a => borelDirDeriv (fB a) (fA a) d i₀ (fz₀ a) (fY a) (ft a)) := by
  have hdet : Measurable (fun a => (fB a).det) := by
    have hrew : (fun a => (fB a).det) = fun a => fB a 0 0 * fB a 1 1 - fB a 0 1 * fB a 1 0 :=
      funext fun a => Matrix.det_fin_two _
    rw [hrew]; exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
  have hG_p : Measurable (fun p : α × ℝ =>
      borelShearSeries (fB p.1) (fA p.1) d i₀.val (fz₀ p.1) (fY p.1) p.2) :=
    measurable_borelShearSeries (d := d) (fun u v => (hB u v).comp measurable_fst)
      (hA.comp measurable_fst) (hz₀.comp measurable_fst) (hY.comp measurable_fst) measurable_snd i₀.val
  have hG' : Measurable (fun a =>
      borelIterDeriv 1 (borelShearSeries (fB a) (fA a) d i₀.val (fz₀ a) (fY a)) (ft a)) := by
    have h1 := (measurable_borelIterDeriv
      (g := fun a s => borelShearSeries (fB a) (fA a) d i₀.val (fz₀ a) (fY a) s) hG_p 1).comp
      (measurable_id.prodMk ht)
    exact h1
  have hzt := measurable_borelGamma hA hz₀ hY ht d i₀.val 0
  have hyt := measurable_borelGammaDeriv (d := d) hA hz₀ hY ht i₀.val 0
  have hEt := measurable_borelCurveE (d := d) hB hA hz₀ hY ht i₀
  have hct := measurable_borelCurveCoeffC (d := d) hB hA hz₀ hY ht i₀
  have hsec := measurable_borelSignedSecant (d := d) hA hzt hEt hyt (measurable_const (a := (0 : ℝ))) i₀.val
  have hD_p : Measurable (fun p : α × ℝ =>
      borelCompSeq (fB p.1) (fA p.1) d i₀.val (fz₀ p.1) (fY p.1) 0 p.2) := by
    have hy_p := measurable_borelGammaDeriv (d := d) (hA.comp measurable_fst)
      (hz₀.comp measurable_fst) (hY.comp measurable_fst) measurable_snd i₀.val 0
    have hB_p : ∀ u v : Fin 2, Measurable (fun p : α × ℝ => fB p.1 u v) :=
      fun u v => (hB u v).comp measurable_fst
    exact measurable_frameComp hB_p hy_p
  have hD' : Measurable (fun a =>
      borelDerivVec (borelCompSeq (fB a) (fA a) d i₀.val (fz₀ a) (fY a) 0) (ft a)) := by
    have h1 := (measurable_borelDerivVec
      (g := fun a s => borelCompSeq (fB a) (fA a) d i₀.val (fz₀ a) (fY a) 0 s) hD_p).comp
      (measurable_id.prodMk ht)
    exact h1
  have hy_p : Measurable (fun p : α × ℝ =>
      borelGammaDeriv (fA p.1) d i₀.val (fz₀ p.1) (fY p.1) 0 p.2) :=
    measurable_borelGammaDeriv (d := d) (hA.comp measurable_fst)
      (hz₀.comp measurable_fst) (hY.comp measurable_fst) measurable_snd i₀.val 0
  have hy' : Measurable (fun a =>
      borelDerivVec (borelGammaDeriv (fA a) d i₀.val (fz₀ a) (fY a) 0) (ft a)) := by
    have h1 := (measurable_borelDerivVec
      (g := fun a s => borelGammaDeriv (fA a) d i₀.val (fz₀ a) (fY a) 0 s) hy_p).comp
      (measurable_id.prodMk ht)
    exact h1
  have hsum : Measurable (fun a =>
      borelDerivVec (borelCompSeq (fB a) (fA a) d i₀.val (fz₀ a) (fY a) 0) (ft a) +
      borelCurveCoeffC (fB a) (fA a) d i₀ (fz₀ a) (fY a) (ft a) •
        borelDerivVec (borelGammaDeriv (fA a) d i₀.val (fz₀ a) (fY a) 0) (ft a)) :=
    hD'.add (hct.smul hy')
  have hfin := (hG'.add (hdet.mul hsec)).sub
    (hdet.mul ((hEt.fst.mul hsum.snd).sub (hEt.snd.mul hsum.fst)))
  exact hfin

/-! ## 3. Marked Profile Pair `(r22MarkProfile, r22MarkProfileDeriv)` on `ℕ × CrossingCode` -/

/-- Canonical Borel mark profile `F(t) = c(t) + G(t)` on `ℕ × CrossingCode`. -/
noncomputable def r22MarkProfile (D_plus D_minus : ℝ) (mc : ℕ × CrossingCode) (t : ℝ) : ℝ :=
  let γ : ℝ := D_minus / D_plus
  let c := mc.2
  let A := c.2.1
  let B := r22FrameFamily D_plus D_minus mc.1 A
  let z₀ := canonicalRadianLift c.2.2.2.2.1
  let Y := c.2.2.2.2.2.2
  if c.1 then
    if c.2.2.2.1 % 2 = 0 then
      borelProfile B A (.alternating γ) ⟨0, by simp [SineSchedule.period]⟩ z₀ Y t
    else
      borelProfile B A (.alternating γ) ⟨1, by simp [SineSchedule.period]⟩ z₀ Y t
  else
    borelProfile B A .constant ⟨0, by simp [SineSchedule.period]⟩ z₀ Y t

/-- Canonical Borel directional derivative `F^{dir}(t)` on `ℕ × CrossingCode`. -/
noncomputable def r22MarkProfileDeriv (D_plus D_minus : ℝ) (mc : ℕ × CrossingCode) (t : ℝ) : ℝ :=
  let γ : ℝ := D_minus / D_plus
  let c := mc.2
  let A := c.2.1
  let B := r22FrameFamily D_plus D_minus mc.1 A
  let z₀ := canonicalRadianLift c.2.2.2.2.1
  let Y := c.2.2.2.2.2.2
  if c.1 then
    if c.2.2.2.1 % 2 = 0 then
      borelDirDeriv B A (.alternating γ) ⟨0, by simp [SineSchedule.period]⟩ z₀ Y t
    else
      borelDirDeriv B A (.alternating γ) ⟨1, by simp [SineSchedule.period]⟩ z₀ Y t
  else
    borelDirDeriv B A .constant ⟨0, by simp [SineSchedule.period]⟩ z₀ Y t

private lemma measurable_r22FrameFamily_entry (D_plus D_minus : ℝ) (u v : Fin 2) :
    Measurable (fun p : (ℕ × CrossingCode) × ℝ =>
      r22FrameFamily D_plus D_minus p.1.1 p.1.2.2.1 u v) := by
  have hk : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have hA : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hfn : Measurable (fun q : ℕ × ℝ => r22FrameFamily D_plus D_minus q.1 q.2 u v) := by
    refine measurable_from_prod_countable_right fun k => ?_
    dsimp only [r22FrameFamily]
    by_cases hlt : k < 8
    · simp only [hlt, ↓reduceIte]
      by_cases hrev : decide (k / 4 = 1) = true
      · simp only [hrev, ↓reduceIte]
        fin_cases u <;> fin_cases v <;>
          simp [actionFrame, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]
        · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
          · exact ((measurable_const.div measurable_id).mul measurable_const).neg
          · exact (measurable_const.div measurable_id).mul measurable_const
        · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
          · exact ((measurable_const.div measurable_id).mul measurable_const).neg
          · exact (measurable_const.div measurable_id).mul measurable_const
      · simp only [hrev, Bool.false_eq_true, ↓reduceIte]
        fin_cases u <;> fin_cases v <;> simp [actionFrame]
        · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
          · exact ((measurable_const.div measurable_id).mul measurable_const).neg
          · exact (measurable_const.div measurable_id).mul measurable_const
        · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
          · exact ((measurable_const.div measurable_id).mul measurable_const).neg
          · exact (measurable_const.div measurable_id).mul measurable_const
    · simp only [hlt, ↓reduceIte]
      exact measurable_const
  exact hfn.comp (hk.prodMk hA)

lemma measurable_r22MarkProfile (D_plus D_minus : ℝ) :
    Measurable (fun p : (ℕ × CrossingCode) × ℝ => r22MarkProfile D_plus D_minus p.1 p.2) := by
  have hB := measurable_r22FrameFamily_entry D_plus D_minus
  have hA : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hz₀ : Measurable (fun p : (ℕ × CrossingCode) × ℝ => canonicalRadianLift p.1.2.2.2.2.2.1) :=
    measurable_canonicalRadianLift.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  have hY : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  have hbool : MeasurableSet { p : (ℕ × CrossingCode) × ℝ | p.1.2.1 = true } :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) (MeasurableSet.singleton true)
  have hmod_m : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.2.2.1 % 2) :=
    (measurable_of_countable (fun n : ℕ => n % 2)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hmod : MeasurableSet { p : (ℕ × CrossingCode) × ℝ | p.1.2.2.2.2.1 % 2 = 0 } :=
    hmod_m (MeasurableSet.singleton 0)
  refine Measurable.ite hbool (Measurable.ite hmod ?_ ?_) ?_
  · exact measurable_borelProfile hB hA hz₀ hY measurable_snd ⟨0, by simp [SineSchedule.period]⟩
  · exact measurable_borelProfile hB hA hz₀ hY measurable_snd ⟨1, by simp [SineSchedule.period]⟩
  · exact measurable_borelProfile hB hA hz₀ hY measurable_snd ⟨0, by simp [SineSchedule.period]⟩

lemma measurable_r22MarkProfileDeriv (D_plus D_minus : ℝ) :
    Measurable (fun p : (ℕ × CrossingCode) × ℝ => r22MarkProfileDeriv D_plus D_minus p.1 p.2) := by
  have hB := measurable_r22FrameFamily_entry D_plus D_minus
  have hA : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hz₀ : Measurable (fun p : (ℕ × CrossingCode) × ℝ => canonicalRadianLift p.1.2.2.2.2.2.1) :=
    measurable_canonicalRadianLift.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  have hY : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  have hbool : MeasurableSet { p : (ℕ × CrossingCode) × ℝ | p.1.2.1 = true } :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) (MeasurableSet.singleton true)
  have hmod_m : Measurable (fun p : (ℕ × CrossingCode) × ℝ => p.1.2.2.2.2.1 % 2) :=
    (measurable_of_countable (fun n : ℕ => n % 2)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hmod : MeasurableSet { p : (ℕ × CrossingCode) × ℝ | p.1.2.2.2.2.1 % 2 = 0 } :=
    hmod_m (MeasurableSet.singleton 0)
  refine Measurable.ite hbool (Measurable.ite hmod ?_ ?_) ?_
  · exact measurable_borelDirDeriv hB hA hz₀ hY measurable_snd ⟨0, by simp [SineSchedule.period]⟩
  · exact measurable_borelDirDeriv hB hA hz₀ hY measurable_snd ⟨1, by simp [SineSchedule.period]⟩
  · exact measurable_borelDirDeriv hB hA hz₀ hY measurable_snd ⟨0, by simp [SineSchedule.period]⟩

lemma r22MarkProfile_encode_eq (D_plus D_minus : ℝ) (k : ℕ)
    (W : LabeledCrossing (D_minus / D_plus)) (t : ℝ) :
    r22MarkProfile D_plus D_minus (k, W.encode) t =
      borelProfile (r22FrameFamily D_plus D_minus k W.label.scale) W.label.scale W.label.schedule
        W.point.1 (canonicalRadianLift W.point.2) W.Y t := by
  cases W with | mk lab pt E Y br =>
  cases lab with | mk sched hval scale hsp mul hmn =>
  rcases hval with rfl | rfl
  · have hpt : pt.1.val = 0 := by have := pt.1.isLt; simp only [SineSchedule.period] at this; omega
    have h0 : pt.1 = ⟨0, by simp [SineSchedule.period]⟩ := Fin.ext hpt
    rw [h0]; simp [r22MarkProfile, LabeledCrossing.encode, SineSchedule.isAlternating]
  · have hcases : pt.1 = ⟨0, by simp [SineSchedule.period]⟩ ∨
        pt.1 = ⟨1, by simp [SineSchedule.period]⟩ := by
      rcases pt.1 with ⟨v, hv⟩; simp only [SineSchedule.period] at hv
      interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hcases with h0 | h1
    · simp [r22MarkProfile, LabeledCrossing.encode, SineSchedule.isAlternating, h0]
    · simp [r22MarkProfile, LabeledCrossing.encode, SineSchedule.isAlternating, h1]

lemma r22MarkProfileDeriv_encode_eq (D_plus D_minus : ℝ) (k : ℕ)
    (W : LabeledCrossing (D_minus / D_plus)) (t : ℝ) :
    r22MarkProfileDeriv D_plus D_minus (k, W.encode) t =
      borelDirDeriv (r22FrameFamily D_plus D_minus k W.label.scale) W.label.scale W.label.schedule
        W.point.1 (canonicalRadianLift W.point.2) W.Y t := by
  cases W with | mk lab pt E Y br =>
  cases lab with | mk sched hval scale hsp mul hmn =>
  rcases hval with rfl | rfl
  · have hpt : pt.1.val = 0 := by have := pt.1.isLt; simp only [SineSchedule.period] at this; omega
    have h0 : pt.1 = ⟨0, by simp [SineSchedule.period]⟩ := Fin.ext hpt
    rw [h0]; simp [r22MarkProfileDeriv, LabeledCrossing.encode, SineSchedule.isAlternating]
  · have hcases : pt.1 = ⟨0, by simp [SineSchedule.period]⟩ ∨
        pt.1 = ⟨1, by simp [SineSchedule.period]⟩ := by
      rcases pt.1 with ⟨v, hv⟩; simp only [SineSchedule.period] at hv
      interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hcases with h0 | h1
    · simp [r22MarkProfileDeriv, LabeledCrossing.encode, SineSchedule.isAlternating, h0]
    · simp [r22MarkProfileDeriv, LabeledCrossing.encode, SineSchedule.isAlternating, h1]

/-! ## 4. Exact Evaluation of `borelProfile` and `borelDirDeriv` at Regular Crossings -/

lemma borelProfile_and_dirDeriv_eq_of_regular {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ}
    {d : SineSchedule} {i₀ : Fin d.period} {z₀ E Y : ℝ × ℝ} {χ : ℝ}
    (hR23 : RegularProfilesProp) (hA : 0 < A) (hB : B.det ≠ 0)
    (hbr : B.det * det2 E Y = 1)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ)
    (C : CanonicalStableCurve A d i₀.val z₀ E Y B.det)
    {t : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : B.det * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t)
    (hsum : Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0)) :
    borelProfile B A d i₀ z₀ Y t =
      B.det * det2 (curveCompSeq B C 0 t) E_t + curveShearSeries B C t ∧
    borelDirDeriv B A d i₀ z₀ Y t =
      deriv (curveShearSeries B C) t +
        B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 -
        B.det * det2 E_t (deriv (curveCompSeq B C 0) t +
          (B.det * det2 (curveCompSeq B C 0 t) E_t) • deriv (deriv (C.Γ 0)) t) := by
  have hΓ := (borelGamma_eq_of_regular hR23 hA hB hbr hreg).2 C
  have hsh := borelShearSeries_eq_of_regular hR23 hA hB hbr hreg C
  have hE_eq := borelExpandingE_eq_of_regular hB hreg_t hbr_t
  have hct : borelCurveCoeffC B A d i₀ z₀ Y t = B.det * det2 (curveCompSeq B C 0 t) E_t := by
    unfold borelCurveCoeffC
    rw [hΓ 0 t, hsh.1 0 t, hE_eq.2.1]; rfl
  have hEt : borelCurveE B A d i₀ z₀ Y t = E_t := by
    unfold borelCurveE; rw [hΓ 0 t, hsh.1 0 t, hE_eq.2.2]
  refine ⟨by unfold borelProfile; rw [hct, hsh.2.2 t], ?_⟩
  obtain ⟨⟨C₀, hC₀_sum, hC₀_ana⟩, hC_uniq, _, _⟩ :=
    (hR23.1 d A B hA hB).1 (i₀, radianLiftProj z₀) z₀ E Y χ rfl hreg hbr
  have hC_eq : ∀ i, C.Γ i = C₀.Γ i := fun i => funext (hC_uniq C C₀ i)
  have hG_eq_fun : borelShearSeries B A d i₀.val z₀ Y = curveShearSeries B C := funext hsh.2.2
  have hG_ana : AnalyticOnNhd ℝ (curveShearSeries B C) univ := by
    have hstep_eq : ∀ i, curveShearStep B C i = curveShearStep B C₀ i := fun i =>
      funext fun s => by simp only [curveShearStep, curveCompSeq, hC_eq]
    have heq : curveShearSeries B C = curveShearSeries B C₀ :=
      funext fun s => by simp only [curveShearSeries, hstep_eq]
    rwa [heq]
  have hG' : borelIterDeriv 1 (borelShearSeries B A d i₀.val z₀ Y) t =
      deriv (curveShearSeries B C) t := by
    rw [hG_eq_fun, borelIterDeriv_eq_iteratedDeriv hG_ana 1 t, iteratedDeriv_one]
  have hsec : borelSignedSecant A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
      scheduleSignedSecant A d i₀.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 :=
    hsum.hasSum.tendsto_sum_nat.limUnder_eq
  have hy_ana : AnalyticAt ℝ (deriv (C.Γ 0)) t := (C.analytic 0 t trivial).deriv
  have hy' : borelDerivVec (borelGammaDeriv A d i₀.val z₀ Y 0) t = deriv (deriv (C.Γ 0)) t := by
    have hf : borelGammaDeriv A d i₀.val z₀ Y 0 = deriv (C.Γ 0) := funext (hsh.1 0)
    rw [hf]; exact borelDerivVec_eq_of_hasDerivAt hy_ana.differentiableAt.hasDerivAt
  have hD_diff : DifferentiableAt ℝ (curveCompSeq B C 0) t := by
    have hy_ne : deriv (C.Γ 0) t ≠ 0 := by rw [hC_eq 0]; exact (hC₀_sum t).1
    have hBy_ne : matApp B (deriv (C.Γ 0) t) ≠ 0 := fun h0 => by
      apply hy_ne
      have h1 := matApp_inv_cancel_left (isUnit_iff_ne_zero.mpr hB) (deriv (C.Γ 0) t)
      rw [h0] at h1
      exact Prod.ext (by simpa [matApp] using congrArg Prod.fst h1.symm)
        (by simpa [matApp] using congrArg Prod.snd h1.symm)
    have hnsq_ne : normSq2 (matApp B (deriv (C.Γ 0) t)) ≠ 0 := (normSq2_pos_of_ne_zero hBy_ne).ne'
    have h1 : DifferentiableAt ℝ (fun s => (matApp B (deriv (C.Γ 0) s)).1) t :=
      ((differentiableAt_const _).mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp t
        hy_ana.differentiableAt)).add
      ((differentiableAt_const _).mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp t
        hy_ana.differentiableAt))
    have h2 : DifferentiableAt ℝ (fun s => (matApp B (deriv (C.Γ 0) s)).2) t :=
      ((differentiableAt_const _).mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp t
        hy_ana.differentiableAt)).add
      ((differentiableAt_const _).mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp t
        hy_ana.differentiableAt))
    have hnsq : DifferentiableAt ℝ (fun s => normSq2 (matApp B (deriv (C.Γ 0) s))) t :=
      (h1.pow 2).add (h2.pow 2)
    have he1 : DifferentiableAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ 0) s))).1) t :=
      h2.div hnsq hnsq_ne
    have he2 : DifferentiableAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ 0) s))).2) t :=
      h1.neg.div hnsq hnsq_ne
    exact (((differentiableAt_const _).mul he1).add ((differentiableAt_const _).mul he2)).prodMk
      (((differentiableAt_const _).mul he1).add ((differentiableAt_const _).mul he2))
  have hD' : borelDerivVec (borelCompSeq B A d i₀.val z₀ Y 0) t = deriv (curveCompSeq B C 0) t := by
    have hf : borelCompSeq B A d i₀.val z₀ Y 0 = curveCompSeq B C 0 := funext (hsh.2.1 0)
    rw [hf]; exact borelDerivVec_eq_of_hasDerivAt hD_diff.hasDerivAt
  dsimp only [borelDirDeriv]
  rw [hG', hΓ 0 t, hsh.1 0 t, hEt, hct, hsec, hD', hy']

/-! ## 5. General Algebraic Helpers for `R22` -/

theorem inner_arm_unified_shape_bound {lam x m H_i C : ℝ}
    (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hx : 0 ≤ x)
    (h1 : H_i ≤ 2 * m - x / 12 + C)
    (h2 : H_i ≤ lam * m + (lam - 1) * (x - x / 6) + C) :
    let κ : ℝ := (2 - lam) / 1000
    H_i ≤ (2 - (2 - lam) / 24) * m + C ∧
      (2 - (2 - lam) / 24) - 1 < 1 - 35 * κ := by
  intro κ
  have hgap : 0 < 2 - lam := by linarith
  refine ⟨?_, by dsimp [κ]; linarith⟩
  by_cases hm : m ≤ 2 * x / (2 - lam)
  · have hmul : (2 - lam) * m ≤ 2 * x := by linarith [(le_div_iff₀ hgap).mp hm]
    linarith
  · have hm' : 2 * x / (2 - lam) < m := lt_of_not_ge hm
    have hmul : 2 * x < (2 - lam) * m := by linarith [(div_lt_iff₀ hgap).mp hm']
    have hlam_le : (lam - 1) * (x - x / 6) ≤ (5 / 6 : ℝ) * x := by nlinarith
    linarith

theorem exists_central_disk_degree (lam : ℝ) (_hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    let κ : ℝ := (2 - lam) / 1000
    ∃ q : ℕ, 4 ≤ q ∧ 4 < (q + 1 : ℝ) * κ ∧
      3 - (q + 1 : ℝ) * κ < -1 ∧
      Summable (fun m : ℕ => Real.exp ((3 - (q + 1 : ℝ) * κ) * (m : ℝ))) := by
  intro κ
  have hκ : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (4 / κ)
  let q : ℕ := max 4 q₀
  have hq4 : 4 ≤ q := le_max_left 4 q₀
  have hqκ : 4 < (q + 1 : ℝ) * κ := by
    have hlt : 4 / κ < (q + 1 : ℝ) :=
      calc 4 / κ < (q₀ : ℝ) := hq₀
        _ ≤ (q : ℝ) := Nat.cast_le.mpr (le_max_right 4 q₀)
        _ < (q : ℝ) + 1 := lt_add_one _
    exact (div_lt_iff₀ hκ).mp hlt
  refine ⟨q, hq4, hqκ, by linarith, ?_⟩
  have hr0 : 0 ≤ Real.exp (3 - (q + 1 : ℝ) * κ) := (Real.exp_pos _).le
  have hr1 : Real.exp (3 - (q + 1 : ℝ) * κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (summable_geometric_of_lt_one hr0 hr1).congr fun m => by
    rw [← Real.exp_natCast_mul, mul_comm (m : ℝ)]

theorem canonical_profile_rectangle_from_taylor_subtracted {r c q m : ℕ}
    (hqm : q ≤ m)
    (F_A F_A_dir : Fin r → ℝ → ℝ) (F_B F_B_dir : Fin c → ℝ → ℝ)
    (T_A : Fin r → Polynomial ℝ) (T_B : Fin c → Polynomial ℝ)
    (s : Fin r → ℝ) (t : Fin c → ℝ)
    (p₀ : Fin r → Polynomial ℝ) (q₀ L : Fin c → Polynomial ℝ)
    (hTA : ∀ i, (T_A i).natDegree ≤ q) (hTB : ∀ j, (T_B j).natDegree ≤ q)
    (hp₀ : ∀ i, (p₀ i).natDegree ≤ m) (hq₀ : ∀ j, (q₀ j).natDegree ≤ m)
    (hL : ∀ j, (L j).natDegree ≤ m)
    (hval : ∀ (i : Fin r) (j : Fin c),
      (F_A i (t j) - (T_A i).eval (t j)) + (p₀ i).eval (t j) =
        (F_B j (s i) - (T_B j).eval (s i)) + (q₀ j).eval (s i))
    (hder : ∀ (i : Fin r) (j : Fin c),
      (F_A_dir i (t j) - (Polynomial.derivative (T_A i)).eval (t j)) +
          (Polynomial.derivative (p₀ i)).eval (t j) =
        (F_B_dir j (s i) - (Polynomial.derivative (T_B j)).eval (s i)) +
          (Polynomial.derivative (q₀ j)).eval (s i) + (L j).eval (s i)) :
    ∃ (p : Fin r → Polynomial ℝ) (q : Fin c → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ m) ∧
      (∀ j, (q j).natDegree ≤ m ∧ (L j).natDegree ≤ m) ∧
      ∀ (i : Fin r) (j : Fin c),
        F_A i (t j) + (p i).eval (t j) = F_B j (s i) + (q j).eval (s i) ∧
        F_A_dir i (t j) + (Polynomial.derivative (p i)).eval (t j) =
          F_B_dir j (s i) + (Polynomial.derivative (q j)).eval (s i) + (L j).eval (s i) := by
  refine ⟨fun i => p₀ i - T_A i, fun j => q₀ j - T_B j, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
  · intro i; exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp₀ i) ((hTA i).trans hqm))
  · intro j; exact ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (hq₀ j) ((hTB j).trans hqm)), hL j⟩
  · have hv := hval i j; simp only [eval_sub] at *; linarith
  · have hd := hder i j; simp only [derivative_sub, eval_sub] at *; linarith

end SmallParameterStandardMap.R22.Step0
