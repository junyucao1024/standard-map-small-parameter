module

public import SmallParameterStandardMap.Rigidity.R11.Step1b_CrossingDomain
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1c1): Fundamental Domain Projection and Date Lift

Develops the canonical fundamental-domain projection `toFundDom` and the `ℤ`-date-shift lift
`dateLift` for a fixed `RigidityLabel γ`:
1. `existsUnique_dateShift_mem_fundDomCoord`, `fundDomDate`, `toFundDom`, measurability, and
   `measurePreserving_dateShiftCoord`.
2. `dateLift L ρ`: lifting a measure `ρ` on `fundDomCoord L × β` to a `dateShiftCoord`-invariant
   σ-finite measure on `CrossingCoord L.schedule × β`, preserving absolute continuity and converting
   `toFundDom`-modulated rational height invariance into exact `heightShiftCoord r × id` invariance.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-- Standard Borel code for a `RigidityLabel γ`: `(isAlternating, scale, multiplier)`. -/
abbrev LabelCode := Bool × ℝ × ℝ

/-! ### 1. Exact fundamental-domain partition and `toFundDom` -/

private lemma scheduleRegSet_scheduleMap_iff {A : ℝ} {d : SineSchedule}
    (z : Fin d.period × RadianTorus) :
    scheduleMap A d z ∈ scheduleRegSet A d ↔ z ∈ scheduleRegSet A d := by
  constructor
  · intro h
    have h1 := scheduleRegSet_orbitAt h (-1)
    simpa [orbitAt, R08.scheduleInvMap_scheduleMap] using h1
  · intro h
    have h1 := scheduleRegSet_orbitAt h 1
    simpa [orbitAt] using h1

private lemma scheduleRegSet_scheduleInvMap_iff {A : ℝ} {d : SineSchedule}
    (z : Fin d.period × RadianTorus) :
    scheduleInvMap A d z ∈ scheduleRegSet A d ↔ z ∈ scheduleRegSet A d := by
  rw [← scheduleRegSet_scheduleMap_iff (A := A) (d := d), R08.scheduleMap_scheduleInvMap]

private lemma dateShiftCoord_reg_iff {A : ℝ} {d : SineSchedule} (n : ℤ) (p : CrossingCoord d) :
    (dateShiftCoord A d n p).1.1 ∈ scheduleRegSet A d ↔ p.1.1 ∈ scheduleRegSet A d := by
  have h1 : ∀ (k : ℕ) (q : CrossingCoord d),
      ((dateStepCoord A d)^[k] q).1.1 ∈ scheduleRegSet A d ↔ q.1.1 ∈ scheduleRegSet A d := fun k => by
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply']
      exact (scheduleRegSet_scheduleMap_iff _).trans (ih q)
  have h2 : ∀ (k : ℕ) (q : CrossingCoord d),
      ((dateStepInvCoord A d)^[k] q).1.1 ∈ scheduleRegSet A d ↔ q.1.1 ∈ scheduleRegSet A d := fun k => by
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply']
      exact (scheduleRegSet_scheduleInvMap_iff _).trans (ih q)
  cases n with
  | ofNat m => exact h1 m p
  | negSucc m => exact h2 (m + 1) p

private lemma coordE_dateStepInvCoord {A : ℝ} {d : SineSchedule} {a : ℝ} (ha : a ≠ 0)
    {p : CrossingCoord d} (hreg : p.1.1 ∈ scheduleRegSet A d) :
    coordE A d a (dateStepInvCoord A d p) = matApp (scheduleInvDerivMat A d p.1.1) (coordE A d a p) := by
  have hreg_inv : (dateStepInvCoord A d p).1.1 ∈ scheduleRegSet A d :=
    (scheduleRegSet_scheduleInvMap_iff p.1.1).mpr hreg
  have hback : dateStepCoord A d (dateStepInvCoord A d p) = p := dateStepCoord_dateStepInvCoord hreg
  have hfwd := coordE_dateStepCoord (a := a) ha hreg_inv
  rw [hback] at hfwd
  have hM : scheduleInvDerivMat A d p.1.1 * scheduleDerivMat A d (dateStepInvCoord A d p).1.1 = 1 := by
    change (scheduleDerivMat A d (scheduleInvMap A d p.1.1))⁻¹ *
      scheduleDerivMat A d (scheduleInvMap A d p.1.1) = 1
    exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  have := congrArg (matApp (scheduleInvDerivMat A d p.1.1)) hfwd
  rw [← matApp_mul, hM] at this
  simpa [matApp] using this.symm

lemma coordE_dateShiftCoord_neg {A : ℝ} {d : SineSchedule} {a : ℝ} (ha : a ≠ 0)
    {p : CrossingCoord d} (hreg : p.1.1 ∈ scheduleRegSet A d) (k : ℕ) :
    coordE A d a (dateShiftCoord A d (-(k : ℤ)) p) =
      matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1.1 k) (coordE A d a p) := by
  induction k with
  | zero => simp [dateShiftCoord, cocycleProdGen, matApp]
  | succ k ih =>
    have h1 : dateShiftCoord A d (-((k + 1 : ℕ) : ℤ)) p =
        dateStepInvCoord A d (dateShiftCoord A d (-(k : ℤ)) p) := by
      rw [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by omega, dateShiftCoord_add hreg]; rfl
    have hfst : ∀ m : ℕ, (dateShiftCoord A d (-(m : ℤ)) p).1.1 = (scheduleInvMap A d)^[m] p.1.1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hstep : dateShiftCoord A d (-((m + 1 : ℕ) : ℤ)) p =
            dateStepInvCoord A d (dateShiftCoord A d (-(m : ℤ)) p) := by
          rw [show -((m + 1 : ℕ) : ℤ) = -1 + -(m : ℤ) by omega, dateShiftCoord_add hreg]; rfl
        rw [hstep, Function.iterate_succ_apply', ← ihm]; rfl
    rw [h1, coordE_dateStepInvCoord ha (dateShiftCoord_reg hreg (-(k : ℤ))), ih, hfst k]
    change _ = matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] p.1.1) *
      cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p.1.1 k) (coordE A d a p)
    rw [matApp_mul]

lemma existsUnique_dateShift_mem_fundDomCoord {γ : ℝ} (L : RigidityLabel γ)
    {p : CrossingCoord L.schedule} (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    ∃! n : ℤ, dateShiftCoord L.scale L.schedule n p ∈ fundDomCoord L := by
  have ha := L.multiplier_ne_zero
  obtain ⟨E₀, Y₀, χ₀, hreg₀⟩ := hreg
  have hsel := scheduleSel_spec_of_regular hreg₀
  obtain ⟨_, hreg_sel, _⟩ := hsel.2.2.2.2.2.2 L.multiplier ha
  set s := orientSign p.1.2 * Real.exp (-p.2)
  have hs_ne : s ≠ 0 := mul_ne_zero (by cases p.1.2 <;> simp [orientSign]) (Real.exp_ne_zero _)
  have hE_eq : coordE L.scale L.schedule L.multiplier p = s • scheduleESel L.scale L.schedule L.multiplier p.1.1 :=
    coordE_eq_smul_scheduleESel p
  have hχ_pos : 0 < scheduleChiSel L.scale L.schedule p.1.1 := hreg_sel.1
  -- Forward growth: `norm2 (coordE (dateShiftCoord k p)) ≥ 1` for all large `k : ℕ`
  have hfwd_ev : ∃ N₁ : ℕ, ∀ k ≥ N₁,
      1 ≤ norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule k p)) := by
    have htend := hreg_sel.2.2.1
    have h1 := htend.eventually (lt_mem_nhds (half_lt_self hχ_pos))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨M₁, hM₁⟩ := h1
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (max 1 (-(2 * Real.log |s|) / scheduleChiSel L.scale L.schedule p.1.1))
    refine ⟨max M₁ M₂, fun k hk => ?_⟩
    have hk1 : M₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : (M₂ : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
    have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hM₂)) hk2
    have hlog_ge : scheduleChiSel L.scale L.schedule p.1.1 / 2 <
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
          (scheduleDerivMat L.scale L.schedule) p.1.1 k)
          (scheduleESel L.scale L.schedule L.multiplier p.1.1))) / k := hM₁ k hk1
    have hlog_mul : scheduleChiSel L.scale L.schedule p.1.1 / 2 * (k : ℝ) <
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
          (scheduleDerivMat L.scale L.schedule) p.1.1 k)
          (scheduleESel L.scale L.schedule L.multiplier p.1.1))) := (lt_div_iff₀ hk_pos).mp hlog_ge
    have hlog_pos : 0 < Real.log |s| + Real.log (norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
        (scheduleDerivMat L.scale L.schedule) p.1.1 k)
        (scheduleESel L.scale L.schedule L.multiplier p.1.1))) := by
      have hM2' : -(2 * Real.log |s|) / scheduleChiSel L.scale L.schedule p.1.1 < k :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₂) hk2
      have := (div_lt_iff₀ hχ_pos).mp hM2'
      linarith
    have hnorm_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
        (scheduleDerivMat L.scale L.schedule) p.1.1 k)
        (scheduleESel L.scale L.schedule L.multiplier p.1.1)) := by
      by_contra h0
      have heq : norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
          (scheduleDerivMat L.scale L.schedule) p.1.1 k)
          (scheduleESel L.scale L.schedule L.multiplier p.1.1)) = 0 :=
        le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _)
      rw [heq, Real.log_zero] at hlog_mul
      have : 0 < (k : ℝ) * (scheduleChiSel L.scale L.schedule p.1.1 / 2) := mul_pos hk_pos (half_pos hχ_pos)
      linarith
    rw [coordE_dateShiftCoord_nat ha ⟨E₀, Y₀, χ₀, hreg₀⟩ k, hE_eq, matApp_smul, norm2_smul]
    rw [← Real.exp_zero]
    have hlog_prod : 0 < Real.log (|s| * norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
        (scheduleDerivMat L.scale L.schedule) p.1.1 k)
        (scheduleESel L.scale L.schedule L.multiplier p.1.1))) := by
      rw [Real.log_mul (abs_pos.mpr hs_ne).ne' hnorm_pos.ne']; exact hlog_pos
    exact (Real.exp_le_exp.mpr hlog_prod.le).trans_eq (Real.exp_log (mul_pos (abs_pos.mpr hs_ne) hnorm_pos))
  -- Backward decay: `norm2 (coordE (dateShiftCoord (-m) p)) < 1` for some `m : ℕ`
  have hbwd_ex : ∃ m : ℕ,
      norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule (-(m : ℤ)) p)) < 1 := by
    have htend := hreg_sel.2.2.2.2.1
    have h1 := htend.eventually (gt_mem_nhds (show -scheduleChiSel L.scale L.schedule p.1.1 <
      -(scheduleChiSel L.scale L.schedule p.1.1 / 2) by linarith))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨M₁, hM₁⟩ := h1
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (max 1 ((2 * Real.log |s|) / scheduleChiSel L.scale L.schedule p.1.1))
    set m := max M₁ M₂
    refine ⟨m, ?_⟩
    have hm1 : M₁ ≤ m := le_max_left _ _
    have hm2 : (M₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hM₂)) hm2
    have hlog_lt := (div_lt_iff₀ hm_pos).mp (hM₁ m hm1)
    rw [coordE_dateShiftCoord_neg ha ⟨E₀, Y₀, χ₀, hreg₀⟩ m, hE_eq, matApp_smul, norm2_smul]
    by_cases hnorm0 : norm2 (matApp (cocycleProdGen (scheduleInvMap L.scale L.schedule)
        (scheduleInvDerivMat L.scale L.schedule) p.1.1 m)
        (scheduleESel L.scale L.schedule L.multiplier p.1.1)) = 0
    · rw [hnorm0, mul_zero]; norm_num
    · have hnorm_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleInvMap L.scale L.schedule)
          (scheduleInvDerivMat L.scale L.schedule) p.1.1 m)
          (scheduleESel L.scale L.schedule L.multiplier p.1.1)) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnorm0)
      have hM2' : (2 * Real.log |s|) / scheduleChiSel L.scale L.schedule p.1.1 < m :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₂) hm2
      have hmul := (div_lt_iff₀ hχ_pos).mp hM2'
      have hlog_neg : Real.log (|s| * norm2 (matApp (cocycleProdGen (scheduleInvMap L.scale L.schedule)
          (scheduleInvDerivMat L.scale L.schedule) p.1.1 m)
          (scheduleESel L.scale L.schedule L.multiplier p.1.1))) < 0 := by
        rw [Real.log_mul (abs_pos.mpr hs_ne).ne' hnorm_pos.ne']; linarith
      calc |s| * norm2 (matApp (cocycleProdGen (scheduleInvMap L.scale L.schedule)
              (scheduleInvDerivMat L.scale L.schedule) p.1.1 m)
              (scheduleESel L.scale L.schedule L.multiplier p.1.1))
          = Real.exp (Real.log (|s| * norm2 (matApp (cocycleProdGen (scheduleInvMap L.scale L.schedule)
              (scheduleInvDerivMat L.scale L.schedule) p.1.1 m)
              (scheduleESel L.scale L.schedule L.multiplier p.1.1)))) :=
            (Real.exp_log (mul_pos (abs_pos.mpr hs_ne) hnorm_pos)).symm
        _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog_neg
        _ = 1 := Real.exp_zero
  -- Existence: take the largest `n : ℤ` with `norm2 (coordE (dateShiftCoord n p)) < 1`
  obtain ⟨N₁, hN₁⟩ := hfwd_ev
  obtain ⟨m₀, hm₀⟩ := hbwd_ex
  set S : Set ℤ := { n : ℤ | norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule n p)) < 1 }
  have hS_ne : S.Nonempty := ⟨-(m₀ : ℤ), hm₀⟩
  have hS_bdd : BddAbove S := ⟨(N₁ : ℤ), fun n hn => by
    by_contra hlt
    push Not at hlt
    have hk : N₁ ≤ n.toNat := by omega
    have hn_eq : n = (n.toNat : ℤ) := by omega
    rw [hn_eq] at hn
    exact not_lt.mpr (hN₁ n.toNat hk) hn⟩
  obtain ⟨n₀, hn₀_mem, hn₀_max⟩ := Int.exists_greatest_of_bdd hS_bdd hS_ne
  refine ⟨n₀, ⟨dateShiftCoord_reg ⟨E₀, Y₀, χ₀, hreg₀⟩ n₀, hn₀_mem, fun k => ?_⟩, fun m hm => ?_⟩
  · have hq := dateShiftCoord_reg ⟨E₀, Y₀, χ₀, hreg₀⟩ n₀
    rw [← coordE_dateShiftCoord_nat ha hq (k + 1),
      ← dateShiftCoord_add ⟨E₀, Y₀, χ₀, hreg₀⟩ ((k + 1 : ℕ) : ℤ) n₀]
    by_contra hlt
    push Not at hlt
    have hle := hn₀_max (((k + 1 : ℕ) : ℤ) + n₀) hlt
    omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : 0 < n₀ - m := by omega
      set k := (n₀ - m - 1).toNat
      have heq : n₀ = ((k + 1 : ℕ) : ℤ) + m := by omega
      have h1 := hm.2.2 k
      rw [← coordE_dateShiftCoord_nat ha hm.1 (k + 1),
        ← dateShiftCoord_add ⟨E₀, Y₀, χ₀, hreg₀⟩ ((k + 1 : ℕ) : ℤ) m, ← heq] at h1
      exact not_lt.mpr h1 hn₀_mem
    · have hle := hn₀_max m hm.2.1
      omega

/-- Unique date shift sending a regular point `p` into `fundDomCoord L` (default `0`). -/
def fundDomDate {γ : ℝ} (L : RigidityLabel γ) (p : CrossingCoord L.schedule) : ℤ :=
  if h : ∃ n : ℤ, dateShiftCoord L.scale L.schedule n p ∈ fundDomCoord L
  then Classical.choose h else 0

/-- Canonical projection onto `fundDomCoord L` along the date-shift orbit. -/
def toFundDom {γ : ℝ} (L : RigidityLabel γ) (p : CrossingCoord L.schedule) : CrossingCoord L.schedule :=
  dateShiftCoord L.scale L.schedule (fundDomDate L p) p

lemma fundDomDate_eq_of_mem {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule} {n : ℤ}
    (hmem : dateShiftCoord L.scale L.schedule n p ∈ fundDomCoord L) :
    fundDomDate L p = n := by
  have hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule :=
    (dateShiftCoord_reg_iff n p).mp hmem.1
  have hex : ∃ k : ℤ, dateShiftCoord L.scale L.schedule k p ∈ fundDomCoord L := ⟨n, hmem⟩
  unfold fundDomDate
  split_ifs
  exact (existsUnique_dateShift_mem_fundDomCoord L hreg).unique (Classical.choose_spec hex) hmem

lemma toFundDom_mem_fundDomCoord {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    toFundDom L p ∈ fundDomCoord L := by
  obtain ⟨n, hn, _⟩ := existsUnique_dateShift_mem_fundDomCoord L hreg
  unfold toFundDom; rw [fundDomDate_eq_of_mem L hn]; exact hn

lemma toFundDom_of_mem {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hp : p ∈ fundDomCoord L) : toFundDom L p = p := by
  have h0 : dateShiftCoord L.scale L.schedule 0 p ∈ fundDomCoord L := hp
  unfold toFundDom; rw [fundDomDate_eq_of_mem L h0]; rfl

lemma toFundDom_dateShiftCoord {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) (m : ℤ) :
    toFundDom L (dateShiftCoord L.scale L.schedule m p) = toFundDom L p := by
  obtain ⟨n, hn, _⟩ := existsUnique_dateShift_mem_fundDomCoord L hreg
  have h1 : dateShiftCoord L.scale L.schedule (n - m) (dateShiftCoord L.scale L.schedule m p) ∈ fundDomCoord L := by
    rw [← dateShiftCoord_add hreg (n - m) m, sub_add_cancel]; exact hn
  unfold toFundDom
  rw [fundDomDate_eq_of_mem L h1, fundDomDate_eq_of_mem L hn, ← dateShiftCoord_add hreg (n - m) m, sub_add_cancel]

lemma dateShiftCoord_neg_fundDomDate {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    dateShiftCoord L.scale L.schedule (-fundDomDate L p) (toFundDom L p) = p := by
  unfold toFundDom
  rw [← dateShiftCoord_add hreg (-fundDomDate L p) (fundDomDate L p), neg_add_cancel]; rfl

lemma measurable_fundDomDate {γ : ℝ} (L : RigidityLabel γ) : Measurable (fundDomDate L) := by
  refine measurable_to_countable' fun n => ?_
  by_cases hn : n = 0
  · subst hn
    have heq : fundDomDate L ⁻¹' {0} =
        fundDomCoord L ∪ (⋃ k : ℤ, dateShiftCoord L.scale L.schedule k ⁻¹' fundDomCoord L)ᶜ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
      constructor
      · intro h0
        by_cases hex : ∃ k : ℤ, dateShiftCoord L.scale L.schedule k p ∈ fundDomCoord L
        · left
          obtain ⟨k, hk⟩ := hex
          have hk0 : k = 0 := (fundDomDate_eq_of_mem L hk).symm.trans h0
          rwa [hk0] at hk
        · exact Or.inr hex
      · rintro (hp | hno)
        · exact fundDomDate_eq_of_mem L (show dateShiftCoord L.scale L.schedule 0 p ∈ fundDomCoord L from hp)
        · unfold fundDomDate; split_ifs; rfl
    rw [heq]
    exact (measurableSet_fundDomCoord L).union
      (MeasurableSet.iUnion fun k => measurable_dateShiftCoord L.scale L.schedule k (measurableSet_fundDomCoord L)).compl
  · have heq : fundDomDate L ⁻¹' {n} = dateShiftCoord L.scale L.schedule n ⁻¹' fundDomCoord L := by
      ext p; simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        by_cases hex : ∃ k : ℤ, dateShiftCoord L.scale L.schedule k p ∈ fundDomCoord L
        · obtain ⟨k, hk⟩ := hex
          have hkn : k = n := (fundDomDate_eq_of_mem L hk).symm.trans h
          rwa [← hkn]
        · exfalso
          have h0 : fundDomDate L p = 0 := by unfold fundDomDate; split_ifs; rfl
          exact hn (h.symm.trans h0)
      · exact fundDomDate_eq_of_mem L
    rw [heq]
    exact measurable_dateShiftCoord L.scale L.schedule n (measurableSet_fundDomCoord L)

lemma measurable_toFundDom {γ : ℝ} (L : RigidityLabel γ) : Measurable (toFundDom L) := by
  intro S hS
  have heq : toFundDom L ⁻¹' S =
      ⋃ n : ℤ, (fundDomDate L ⁻¹' {n}) ∩ (dateShiftCoord L.scale L.schedule n ⁻¹' S) := by
    ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, toFundDom]
    exact ⟨fun hp => ⟨fundDomDate L p, rfl, hp⟩, fun ⟨n, hn, hp⟩ => by rwa [hn]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (measurable_fundDomDate L (measurableSet_singleton n)).inter (measurable_dateShiftCoord L.scale L.schedule n hS)

lemma measurePreserving_dateStepInvCoord (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (dateStepInvCoord A d) (crossingRef d) (crossingRef d) := by
  refine ⟨measurable_dateStepInvCoord A d, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_dateStepInvCoord A d) hS]
  unfold crossingRef
  rw [Measure.prod_apply (measurable_dateStepInvCoord A d hS), Measure.prod_apply hS]
  have hfib : ∀ q : (Fin d.period × RadianTorus) × Bool,
      volume (Prod.mk q ⁻¹' (dateStepInvCoord A d ⁻¹' S)) =
      volume (Prod.mk (scheduleInvMap A d q.1, if orientFlipInv A d q.1 then q.2 else !q.2) ⁻¹' S) := fun q => by
    have hpre : Prod.mk q ⁻¹' (dateStepInvCoord A d ⁻¹' S) =
        (fun u => u + logInvDerivY A d q.1) ⁻¹'
          (Prod.mk (scheduleInvMap A d q.1, if orientFlipInv A d q.1 then q.2 else !q.2) ⁻¹' S) := by
      ext u; simp [dateStepInvCoord]
    rw [hpre, measure_preimage_add_right]
  simp_rw [hfib]
  let g : (Fin d.period × RadianTorus) × Bool → ℝ≥0∞ := fun q => volume (Prod.mk q ⁻¹' S)
  have hg : Measurable g := measurable_measure_prodMk_left hS
  let T : (Fin d.period × RadianTorus) × Bool → (Fin d.period × RadianTorus) × Bool :=
    fun q => (scheduleInvMap A d q.1, if orientFlipInv A d q.1 then q.2 else !q.2)
  have hT_mp : MeasurePreserving T (orientedArea d) (orientedArea d) := by
    have hT_m : Measurable T := ((measurable_scheduleInvMap A d).comp measurable_fst).prodMk
      ((measurable_of_countable (fun q : Bool × Bool => if q.1 then q.2 else !q.2)).comp
        (((measurable_orientFlipInv A d).comp measurable_fst).prodMk measurable_snd))
    refine ⟨hT_m, ?_⟩
    ext E hE
    rw [Measure.map_apply hT_m hE]
    unfold orientedArea
    rw [Measure.prod_apply (hT_m hE), Measure.prod_apply hE]
    have hcnt : ∀ z : Fin d.period × RadianTorus,
        Measure.count (Prod.mk z ⁻¹' (T ⁻¹' E)) = Measure.count (Prod.mk (scheduleInvMap A d z) ⁻¹' E) := fun z => by
      by_cases hfl : orientFlipInv A d z
      · congr 1; ext b; simp [T, hfl]
      · have hpre : Prod.mk z ⁻¹' (T ⁻¹' E) = Bool.not '' (Prod.mk (scheduleInvMap A d z) ⁻¹' E) := by
          ext b; simp only [mem_preimage, mem_image, T, hfl, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun hb => ⟨!b, by simpa using hb, Bool.not_not b⟩, fun ⟨c, hc, hcb⟩ => by subst hcb; simpa using hc⟩
        rw [hpre]
        set S_b := Prod.mk (scheduleInvMap A d z) ⁻¹' E
        by_cases h0 : false ∈ S_b <;> by_cases h1 : true ∈ S_b
        · have heq : Bool.not '' S_b = S_b := by ext b; cases b <;> simp [h0, h1]
          rw [heq]
        · have hs1 : Bool.not '' S_b = {true} := by ext b; cases b <;> simp [h0, h1]
          have hs2 : S_b = {false} := by ext b; cases b <;> simp [h0, h1]
          rw [hs1, hs2, Measure.count_singleton, Measure.count_singleton]
        · have hs1 : Bool.not '' S_b = {false} := by ext b; cases b <;> simp [h0, h1]
          have hs2 : S_b = {true} := by ext b; cases b <;> simp [h0, h1]
          rw [hs1, hs2, Measure.count_singleton, Measure.count_singleton]
        · have heq : Bool.not '' S_b = S_b := by ext b; cases b <;> simp [h0, h1]
          rw [heq]
    simp_rw [hcnt]
    have hmp_inv : MeasurePreserving (scheduleInvMap A d) (scheduleArea d) (scheduleArea d) := by
      have hmp := measurePreserving_scheduleMap A d
      have heq : (scheduleArea d).map (scheduleInvMap A d) = scheduleArea d := by
        calc (scheduleArea d).map (scheduleInvMap A d)
            = ((scheduleArea d).map (scheduleMap A d)).map (scheduleInvMap A d) := by rw [hmp.map_eq]
          _ = (scheduleArea d).map (scheduleInvMap A d ∘ scheduleMap A d) :=
              Measure.map_map (measurable_scheduleInvMap A d) hmp.measurable
          _ = (scheduleArea d).map id := by
              congr 1; funext z; exact R08.scheduleInvMap_scheduleMap A d z
          _ = scheduleArea d := Measure.map_id
      exact ⟨measurable_scheduleInvMap A d, heq⟩
    have hm : Measurable (fun z => Measure.count (Prod.mk z ⁻¹' E)) := measurable_measure_prodMk_left hE
    rw [← lintegral_map hm hmp_inv.measurable, hmp_inv.map_eq]
  rw [← lintegral_map hg hT_mp.measurable, hT_mp.map_eq]

lemma measurePreserving_dateShiftCoord (A : ℝ) (d : SineSchedule) (n : ℤ) :
    MeasurePreserving (dateShiftCoord A d n) (crossingRef d) (crossingRef d) := by
  cases n with
  | ofNat m => exact (measurePreserving_dateStepCoord A d).iterate m
  | negSucc m => exact (measurePreserving_dateStepInvCoord A d).iterate (m + 1)

/-! ### 2. Date lift `dateLift` on `CrossingCoord L.schedule × β` -/

/-- Lift a measure `ρ` on `CrossingCoord L.schedule × β` by summing all `ℤ` source date translates. -/
def dateLift {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    (ρ : Measure (CrossingCoord L.schedule × β)) : Measure (CrossingCoord L.schedule × β) :=
  Measure.sum fun n : ℤ => ρ.map (Prod.map (dateShiftCoord L.scale L.schedule n) id)

lemma dateLift_apply {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    (ρ : Measure (CrossingCoord L.schedule × β)) {S : Set (CrossingCoord L.schedule × β)}
    (hS : MeasurableSet S) :
    dateLift L ρ S = ∑' n : ℤ, ρ (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' S) := by
  unfold dateLift
  rw [Measure.sum_apply _ hS]
  congr 1; ext n
  exact Measure.map_apply ((measurable_dateShiftCoord L.scale L.schedule n).prodMap measurable_id) hS

lemma dateLift_restrict_fundDom {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    {ρ : Measure (CrossingCoord L.schedule × β)}
    (hsupp : ρ ((fundDomCoord L ×ˢ univ)ᶜ) = 0) :
    (dateLift L ρ).restrict (fundDomCoord L ×ˢ univ) = ρ := by
  ext S hS
  rw [Measure.restrict_apply hS, dateLift_apply L ρ (hS.inter ((measurableSet_fundDomCoord L).prod MeasurableSet.univ))]
  have hterm : ∀ n : ℤ, n ≠ 0 →
      ρ (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (S ∩ (fundDomCoord L ×ˢ univ))) = 0 := fun n hn => by
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro hp_fd
    have hreg : x.1.1.1 ∈ scheduleRegSet L.scale L.schedule := hp_fd.1.1
    have h1 : dateShiftCoord L.scale L.schedule n x.1 ∈ fundDomCoord L := hx.2.1
    have h0 : dateShiftCoord L.scale L.schedule 0 x.1 ∈ fundDomCoord L := hp_fd.1
    exact hn ((existsUnique_dateShift_mem_fundDomCoord L hreg).unique h1 h0)
  rw [tsum_eq_single (0 : ℤ) hterm]
  have h0_eq : Prod.map (dateShiftCoord L.scale L.schedule 0) id ⁻¹' (S ∩ (fundDomCoord L ×ˢ univ)) =
      S ∩ (fundDomCoord L ×ˢ univ) := rfl
  rw [h0_eq]
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc ρ S ≤ ρ (S ∩ (fundDomCoord L ×ˢ univ) ∪ (fundDomCoord L ×ˢ univ)ᶜ) :=
          measure_mono fun x hx => by by_cases h : x ∈ fundDomCoord L ×ˢ univ; exact Or.inl ⟨hx, h⟩; exact Or.inr h
    _ ≤ ρ (S ∩ (fundDomCoord L ×ˢ univ)) + ρ (fundDomCoord L ×ˢ univ)ᶜ := measure_union_le _ _
    _ = ρ (S ∩ (fundDomCoord L ×ˢ univ)) := by rw [hsupp, add_zero]

lemma dateLift_fst_ac {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    {ρ : Measure (CrossingCoord L.schedule × β)}
    (hac : ρ.fst ≪ crossingRef L.schedule) :
    (dateLift L ρ).fst ≪ crossingRef L.schedule := by
  intro E hE0
  obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEE' ?_
  rw [Measure.fst_apply hE'_m, dateLift_apply L ρ (measurable_fst hE'_m)]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  have hpre : (Prod.map (dateShiftCoord L.scale L.schedule n) (id : β → β)) ⁻¹'
        ((Prod.fst : CrossingCoord L.schedule × β → CrossingCoord L.schedule) ⁻¹' E') =
      (Prod.fst : CrossingCoord L.schedule × β → CrossingCoord L.schedule) ⁻¹'
        (dateShiftCoord L.scale L.schedule n ⁻¹' E') := rfl
  rw [hpre, ← Measure.fst_apply (measurable_dateShiftCoord L.scale L.schedule n hE'_m)]
  refine hac ?_
  have hmp := measurePreserving_dateShiftCoord L.scale L.schedule n
  rw [← Measure.map_apply hmp.measurable hE'_m, hmp.map_eq]
  exact hE'_0

lemma dateLift_dateStep_inv {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    {ρ : Measure (CrossingCoord L.schedule × β)}
    (hsupp : ρ ((fundDomCoord L ×ˢ univ)ᶜ) = 0) :
    (dateLift L ρ).map (Prod.map (dateStepCoord L.scale L.schedule) id) = dateLift L ρ := by
  have hm : Measurable (Prod.map (dateStepCoord L.scale L.schedule) (id : β → β)) :=
    (measurable_dateStepCoord L.scale L.schedule).prodMap measurable_id
  ext S hS
  rw [Measure.map_apply hm hS, dateLift_apply L ρ (hm hS), dateLift_apply L ρ hS]
  have hterm : ∀ n : ℤ,
      ρ (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (dateStepCoord L.scale L.schedule) id ⁻¹' S)) =
      ρ (Prod.map (dateShiftCoord L.scale L.schedule (1 + n)) id ⁻¹' S) := fun n => by
    refine measure_congr ?_
    have hfd : ∀ᵐ x ∂ρ, x ∈ fundDomCoord L ×ˢ univ := ae_iff.mpr hsupp
    filter_upwards [hfd] with x hx
    have heq : dateStepCoord L.scale L.schedule (dateShiftCoord L.scale L.schedule n x.1) =
        dateShiftCoord L.scale L.schedule (1 + n) x.1 := by
      rw [dateShiftCoord_add hx.1.1 1 n]; rfl
    change (dateStepCoord L.scale L.schedule (dateShiftCoord L.scale L.schedule n x.1), x.2) ∈ S ↔
      (dateShiftCoord L.scale L.schedule (1 + n) x.1, x.2) ∈ S
    rw [heq]
  simp_rw [hterm]
  exact Equiv.tsum_eq (Equiv.addLeft (1 : ℤ))
    (fun m => ρ (Prod.map (dateShiftCoord L.scale L.schedule m) id ⁻¹' S))

lemma dateLift_heightShift_inv {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    {ρ : Measure (CrossingCoord L.schedule × β)}
    (hsupp : ρ ((fundDomCoord L ×ˢ univ)ᶜ) = 0)
    {r : ℝ}
    (hinv : ρ.map (fun x : CrossingCoord L.schedule × β => (toFundDom L (heightShiftCoord r x.1), x.2)) = ρ) :
    (dateLift L ρ).map (Prod.map (heightShiftCoord r) id) = dateLift L ρ := by
  have hhr : Measurable (heightShiftCoord (d := L.schedule) r) :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  have hm : Measurable (Prod.map (heightShiftCoord (d := L.schedule) r) (id : β → β)) :=
    hhr.prodMap measurable_id
  ext S hS
  rw [Measure.map_apply hm hS, dateLift_apply L ρ (hm hS), dateLift_apply L ρ hS]
  let g : CrossingCoord L.schedule × β → CrossingCoord L.schedule × β :=
    fun x => (toFundDom L (heightShiftCoord r x.1), x.2)
  have hg_m : Measurable g := ((measurable_toFundDom L).comp (hhr.comp measurable_fst)).prodMk measurable_snd
  have hsplit : ∀ n : ℤ,
      ρ (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) id ⁻¹' S)) =
      ∑' k : ℤ, ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule (n - k)) id ∘ g) ⁻¹' S) := fun n => by
    have hdisj : Pairwise (Disjoint on fun k : ℤ =>
        { x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) id ⁻¹' S))) :=
      fun k₁ k₂ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (h1.1.symm.trans h2.1)
    have hm_k : ∀ k : ℤ, MeasurableSet
        ({ x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
          (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) id ⁻¹' S))) := fun k =>
      ((measurable_fundDomDate L).comp (hhr.comp measurable_fst) (measurableSet_singleton k)).inter
        (((measurable_dateShiftCoord L.scale L.schedule n).prodMap measurable_id) (hm hS))
    have hunion : Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) id ⁻¹' S) =
        ⋃ k : ℤ, { x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
          (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) id ⁻¹' S)) := by
      ext x; simp
    rw [hunion, measure_iUnion hdisj hm_k]
    congr 1; ext k
    refine measure_congr ?_
    have hfd : ∀ᵐ x ∂ρ, x ∈ fundDomCoord L ×ˢ univ := ae_iff.mpr hsupp
    filter_upwards [hfd] with x hx
    change (fundDomDate L (heightShiftCoord r x.1) = k ∧
        (heightShiftCoord r (dateShiftCoord L.scale L.schedule n x.1), x.2) ∈ S) ↔
      (fundDomDate L (heightShiftCoord r x.1) = k ∧
        (dateShiftCoord L.scale L.schedule (n - k) (toFundDom L (heightShiftCoord r x.1)), x.2) ∈ S)
    refine and_congr_right fun hk => ?_
    have hreg_h : (heightShiftCoord r x.1).1.1 ∈ scheduleRegSet L.scale L.schedule := hx.1.1
    have heq : heightShiftCoord r (dateShiftCoord L.scale L.schedule n x.1) =
        dateShiftCoord L.scale L.schedule (n - k) (toFundDom L (heightShiftCoord r x.1)) := by
      rw [← dateShiftCoord_heightShift, ← hk, toFundDom,
        ← dateShiftCoord_add hreg_h (n - fundDomDate L (heightShiftCoord r x.1))
          (fundDomDate L (heightShiftCoord r x.1)), sub_add_cancel]
    rw [heq]
  simp_rw [hsplit]
  rw [ENNReal.tsum_comm]
  have hshift : ∀ k : ℤ,
      (∑' n : ℤ, ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule (n - k)) id ∘ g) ⁻¹' S)) =
      ∑' m : ℤ, ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) := fun k =>
    Equiv.tsum_eq (Equiv.subRight k)
      (fun m => ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S))
  simp_rw [hshift]
  rw [ENNReal.tsum_comm]
  congr 1; ext m
  have hdisj : Pairwise (Disjoint on fun k : ℤ =>
      { x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
      (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) :=
    fun k₁ k₂ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (h1.1.symm.trans h2.1)
  have hm_k : ∀ k : ℤ, MeasurableSet
      ({ x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) := fun k =>
    ((measurable_fundDomDate L).comp (hhr.comp measurable_fst) (measurableSet_singleton k)).inter
      ((((measurable_dateShiftCoord L.scale L.schedule m).prodMap measurable_id).comp hg_m) hS)
  rw [← measure_iUnion hdisj hm_k]
  have hunion : (⋃ k : ℤ, { x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
      (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) =
      g ⁻¹' (Prod.map (dateShiftCoord L.scale L.schedule m) id ⁻¹' S) := by
    ext x; simp
  rw [hunion, ← Measure.map_apply hg_m
    (((measurable_dateShiftCoord L.scale L.schedule m).prodMap measurable_id) hS), hinv]

lemma sigmaFinite_dateLift_fst {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    {ρ : Measure (CrossingCoord L.schedule × β)} [IsFiniteMeasure ρ]
    (hsupp : ρ ((fundDomCoord L ×ˢ univ)ᶜ) = 0) :
    SigmaFinite (dateLift L ρ).fst := by
  let A : ℕ → Set (CrossingCoord L.schedule) := fun k =>
    match k with
    | 0 => (⋃ n : ℤ, dateShiftCoord L.scale L.schedule n ⁻¹' fundDomCoord L)ᶜ
    | j + 1 => dateShiftCoord L.scale L.schedule (-(Denumerable.ofNat ℤ j)) ⁻¹' fundDomCoord L
  refine ⟨⟨{
    set := A
    set_mem := fun _ => trivial
    finite := fun k => by
      cases k with
      | zero =>
        have hnull : (dateLift L ρ).fst (⋃ n : ℤ, dateShiftCoord L.scale L.schedule n ⁻¹' fundDomCoord L)ᶜ = 0 := by
          have hm : MeasurableSet (⋃ n : ℤ, dateShiftCoord L.scale L.schedule n ⁻¹' fundDomCoord L)ᶜ :=
            (MeasurableSet.iUnion fun n => measurable_dateShiftCoord L.scale L.schedule n (measurableSet_fundDomCoord L)).compl
          rw [Measure.fst_apply hm, dateLift_apply L ρ (measurable_fst hm)]
          refine ENNReal.tsum_eq_zero.mpr fun n => ?_
          refine measure_mono_null (fun x hx => ?_) hsupp
          intro hfd
          have hmem : dateShiftCoord L.scale L.schedule (-n) (dateShiftCoord L.scale L.schedule n x.1) ∈ fundDomCoord L := by
            rw [← dateShiftCoord_add hfd.1.1 (-n) n, neg_add_cancel]; exact hfd.1
          exact hx (mem_iUnion.mpr ⟨-n, hmem⟩)
        change (dateLift L ρ).fst (⋃ n : ℤ, dateShiftCoord L.scale L.schedule n ⁻¹' fundDomCoord L)ᶜ < ⊤
        rw [hnull]; exact ENNReal.zero_lt_top
      | succ j =>
        set n := Denumerable.ofNat ℤ j
        have hm : MeasurableSet (dateShiftCoord L.scale L.schedule (-n) ⁻¹' fundDomCoord L) :=
          measurable_dateShiftCoord L.scale L.schedule (-n) (measurableSet_fundDomCoord L)
        change (dateLift L ρ).fst (dateShiftCoord L.scale L.schedule (-n) ⁻¹' fundDomCoord L) < ⊤
        rw [Measure.fst_apply hm, dateLift_apply L ρ (measurable_fst hm)]
        have hterm : ∀ m : ℤ, m ≠ n →
            ρ (Prod.map (dateShiftCoord L.scale L.schedule m) id ⁻¹'
              (Prod.fst ⁻¹' (dateShiftCoord L.scale L.schedule (-n) ⁻¹' fundDomCoord L))) = 0 := fun m hmn => by
          refine measure_mono_null (fun x hx => ?_) hsupp
          intro hfd
          have h1 : dateShiftCoord L.scale L.schedule (-n + m) x.1 ∈ fundDomCoord L := by
            rw [dateShiftCoord_add hfd.1.1 (-n) m]; exact hx
          have h0 : dateShiftCoord L.scale L.schedule 0 x.1 ∈ fundDomCoord L := hfd.1
          have heq := (existsUnique_dateShift_mem_fundDomCoord L hfd.1.1).unique h1 h0
          exact hmn (by omega)
        rw [tsum_eq_single n hterm]
        exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top ρ univ)
    spanning := by
      ext p; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hex : ∃ n : ℤ, dateShiftCoord L.scale L.schedule n p ∈ fundDomCoord L
      · obtain ⟨n, hn⟩ := hex
        refine ⟨Encodable.encode (-n) + 1, ?_⟩
        change dateShiftCoord L.scale L.schedule (-(Denumerable.ofNat ℤ (Encodable.encode (-n)))) p ∈ fundDomCoord L
        rw [Denumerable.ofNat_encode, neg_neg]; exact hn
      · refine ⟨0, ?_⟩
        change p ∈ (⋃ n : ℤ, dateShiftCoord L.scale L.schedule n ⁻¹' fundDomCoord L)ᶜ
        simp only [mem_compl_iff, mem_iUnion, not_exists]; exact fun n hn => hex ⟨n, hn⟩
  }⟩⟩

end SmallParameterStandardMap.Rigidity.R11
