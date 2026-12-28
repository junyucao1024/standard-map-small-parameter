module

public import SmallParameterStandardMap.Rigidity.R24.Step1a1_GreenMeasAndPointwise
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Track 5 (`R24`, Stage 1a2): Forced Scale Solution `scaleVStar`, Response `scaleResp`, & Uniqueness

Builds on `Step1a1_GreenMeasAndPointwise`:
1. `scaleForcing`, `scaleVStar`, `scaleAlpha`, `scaleResp`, and their Borel measurability.
2. `scaleVStar_orbitAt_eq_tsum` and `scaleVStar_recurrence`: inhomogeneous recurrence
   `V_star (F z) = DF(z) V_star z + b(z)`.
3. `scaleVStar_subexp_growth`: subexponential growth in both time directions (`R24` Part 1).
4. `subexp_inhomog_unique`: uniqueness of subexponentially bounded solutions.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

/-- Logarithmic scale forcing `b(z) = A ∂_A F(z) = (A d_i sin q, 0)`. -/
def scaleForcing (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  (A * d.entry z.1.val * sineRad z.2.1, 0)

lemma norm2_scaleForcing_le (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    norm2 (scaleForcing A d z) ≤ |A| * scheduleMaxK d := by
  unfold scaleForcing norm2 normSq2
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
  have h1 : |d.entry z.1.val| ≤ scheduleMaxK d := by
    cases d with
    | constant => simp [SineSchedule.entry, scheduleMaxK]
    | alternating γ =>
      simp only [SineSchedule.entry, scheduleMaxK]; split_ifs
      · rw [abs_one]; exact le_max_left _ _
      · exact le_max_right _ _
  have h2 : |sineRad z.2.1| ≤ 1 := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep z.2.1
    rw [← hx]; exact Real.abs_sin_le_one x
  have hnn : 0 ≤ |A| * |d.entry z.1.val| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc |A| * |d.entry z.1.val| * |sineRad z.2.1|
      ≤ |A| * |d.entry z.1.val| * 1 := mul_le_mul_of_nonneg_left h2 hnn
    _ = |A| * |d.entry z.1.val| := mul_one _
    _ ≤ |A| * scheduleMaxK d := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

lemma measurable_scaleForcing (A : ℝ) (d : SineSchedule) : Measurable (scaleForcing A d) := by
  refine Measurable.prodMk ?_ measurable_const
  exact ((measurable_const.mul ((measurable_of_finite (fun i : Fin d.period => d.entry i.val)).comp measurable_fst)).mul
    (measurable_sineRad.comp (measurable_fst.comp measurable_snd)))

/-- The unique subexponentially bounded scale-variation solution `V_star` (`R24` L22). -/
def scaleVStar (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  if z ∈ scheduleRegSet A d then
    (∑' l : ℤ, (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))).1,
     ∑' l : ℤ, (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))).2)
  else (0, 0)

/-- Matrix scalar `α(z, v) = A d_i (cos q - sin q * v.1)` from `D^2 F(z)[v, ·] + D b(z)`. -/
def scaleAlpha (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) (v : ℝ × ℝ) : ℝ :=
  A * d.entry z.1.val * (cosRad z.2.1 - sineRad z.2.1 * v.1)

/-- Logarithmic scale response `R_resp(z) = tr(P_0^s M_0⁻¹ (D^2 F(z)[V^*, ·] + Db(z)))`
(`R24` L26–27). -/
def scaleResp (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ :=
  if z ∈ scheduleRegSet A d then
    -(scaleAlpha A d z (scaleVStar A d z)) * projMatS A d z 0 1
  else 0

lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun l : ℤ => Real.exp (-c * |(l : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have hq : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
    exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hq).congr fun n => by
      rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
    hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩

lemma summable_green_forcing_norm {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) (j : ℤ) :
    Summable (fun l : ℤ => norm2 (matApp (greenKernel A d z j (l + 1)) (scaleForcing A d (orbitAt A d z l)))) := by
  obtain ⟨hχ0, hbd⟩ := pointwise_greenKernel_bound hz
  set χ := Classical.choose (unitU_unitS_spec hz).2.2.2
  have hχ : 0 < χ := hχ0
  obtain ⟨C, hC, hC_bd⟩ := hbd (χ / 8) (by positivity) (by linarith only [hχ])
  set B_f := |A| * scheduleMaxK d
  have hBf_nn : 0 ≤ B_f := by have := one_le_scheduleMaxK d; positivity
  have hdom : Summable (fun l : ℤ => (C * B_f * Real.exp ((7 / 8 : ℝ) * χ * |(j : ℝ)| + (9 / 8 : ℝ) * χ)) *
      Real.exp (-(χ / 2) * |(l : ℝ)|)) :=
    (summable_exp_neg_abs_int (half_pos hχ)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm2_nonneg' _) (fun l => ?_) hdom
  have h1 := norm2_matApp_le (greenKernel A d z j (l + 1)) (scaleForcing A d (orbitAt A d z l))
  have h2 : matNorm2 (greenKernel A d z j (l + 1)) ≤
      C * Real.exp (-(χ - χ / 8) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * (χ / 8) * |((l + 1 : ℤ) : ℝ)|) :=
    hC_bd j (l + 1)
  have h3 := norm2_scaleForcing_le A d (orbitAt A d z l)
  have htri1 : |(l : ℝ)| - |(j : ℝ)| - 1 ≤ |((j - (l + 1) : ℤ) : ℝ)| := by
    have ha : (l : ℝ) = (-((j - (l + 1) : ℤ) : ℝ) + (j : ℝ)) + (-1) := by push_cast; ring
    have h1a := abs_add_le (-((j - (l + 1) : ℤ) : ℝ) + (j : ℝ)) (-1)
    have h2a := abs_add_le (-((j - (l + 1) : ℤ) : ℝ)) (j : ℝ)
    rw [abs_neg, abs_one] at h1a
    rw [abs_neg] at h2a
    rw [← ha] at h1a
    linarith only [h1a, h2a]
  have htri2 : |((l + 1 : ℤ) : ℝ)| ≤ |(l : ℝ)| + 1 := by
    push_cast; exact (abs_add_le (l : ℝ) 1).trans_eq (by rw [abs_one])
  calc norm2 (matApp (greenKernel A d z j (l + 1)) (scaleForcing A d (orbitAt A d z l)))
      ≤ (C * Real.exp (-(χ - χ / 8) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * (χ / 8) * |((l + 1 : ℤ) : ℝ)|)) * B_f :=
        h1.trans (mul_le_mul h2 h3 (norm2_nonneg' _) (by positivity))
    _ = (C * B_f) * Real.exp (-(7 / 8 : ℝ) * χ * |((j - (l + 1) : ℤ) : ℝ)| + (χ / 4) * |((l + 1 : ℤ) : ℝ)|) := by
        rw [mul_right_comm]; congr 2; ring
    _ ≤ (C * B_f) * Real.exp (((7 / 8 : ℝ) * χ * |(j : ℝ)| + (9 / 8 : ℝ) * χ) + -(χ / 2) * |(l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hχ, htri1, htri2, abs_nonneg (l : ℝ)])) (by positivity)
    _ = (C * B_f * Real.exp ((7 / 8 : ℝ) * χ * |(j : ℝ)| + (9 / 8 : ℝ) * χ)) * Real.exp (-(χ / 2) * |(l : ℝ)|) := by
        rw [Real.exp_add]; ring

lemma scaleVStar_orbitAt_eq_tsum {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) (j : ℤ) :
    scaleVStar A d (orbitAt A d z j) =
      (∑' l : ℤ, (matApp (greenKernel A d z j (l + 1)) (scaleForcing A d (orbitAt A d z l))).1,
       ∑' l : ℤ, (matApp (greenKernel A d z j (l + 1)) (scaleForcing A d (orbitAt A d z l))).2) := by
  have hzj := scheduleRegSet_orbitAt hz j
  unfold scaleVStar; simp only [hzj, ↓reduceIte]
  have hsh : ∀ l : ℤ, matApp (greenKernel A d (orbitAt A d z j) 0 (l + 1))
      (scaleForcing A d (orbitAt A d (orbitAt A d z j) l)) =
      matApp (greenKernel A d z j ((j + l) + 1)) (scaleForcing A d (orbitAt A d z (j + l))) := fun l => by
    rw [greenKernel_shift, add_zero, orbitAt_add, add_assoc]
  ext
  · simp_rw [hsh]; exact (Equiv.addLeft j).tsum_eq (fun m => (matApp (greenKernel A d z j (m + 1)) (scaleForcing A d (orbitAt A d z m))).1)
  · simp_rw [hsh]; exact (Equiv.addLeft j).tsum_eq (fun m => (matApp (greenKernel A d z j (m + 1)) (scaleForcing A d (orbitAt A d z m))).2)

lemma measurable_scaleVStar (A : ℝ) (d : SineSchedule) : Measurable (scaleVStar A d) := by
  have hcomp : ∀ (proj : ℝ × ℝ → ℝ), Continuous proj → (∀ v, |proj v| ≤ norm2 v) →
      Measurable (fun z => if z ∈ scheduleRegSet A d then
        ∑' l : ℤ, proj (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))) else 0) := by
    intro proj hproj_cont hproj_le
    let fn : ℕ → (Fin d.period × RadianTorus) → ℝ := fun N z =>
      if z ∈ scheduleRegSet A d then
        ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          proj (matApp (if z ∈ scheduleRegSet A d then greenKernel A d z 0 (l + 1) else 0)
            (scaleForcing A d (orbitAt A d z l)))
      else 0
    refine measurable_of_tendsto_metrizable (f := fn) (fun N => ?_) (tendsto_pi_nhds.mpr fun z => ?_)
    · refine Measurable.ite (measurableSet_scheduleRegSet A d) (Finset.measurable_sum _ fun l _ => ?_) measurable_const
      have hM := measurable_greenKernel_reg A d 0 (l + 1)
      have hb := (measurable_scaleForcing A d).comp (measurable_orbitAt A d l)
      have hm1 : Measurable (fun z => matApp (if z ∈ scheduleRegSet A d then greenKernel A d z 0 (l + 1) else 0)
            (scaleForcing A d (orbitAt A d z l))) := by
        unfold matApp
        exact Measurable.prodMk
          ((((measurable_pi_apply (0 : Fin 2)).comp ((measurable_pi_apply (0 : Fin 2)).comp hM)).mul hb.fst).add
            (((measurable_pi_apply (1 : Fin 2)).comp ((measurable_pi_apply (0 : Fin 2)).comp hM)).mul hb.snd))
          ((((measurable_pi_apply (0 : Fin 2)).comp ((measurable_pi_apply (1 : Fin 2)).comp hM)).mul hb.fst).add
            (((measurable_pi_apply (1 : Fin 2)).comp ((measurable_pi_apply (1 : Fin 2)).comp hM)).mul hb.snd))
      exact hproj_cont.measurable.comp hm1
    · by_cases hz : z ∈ scheduleRegSet A d
      · simp only [fn, hz, ↓reduceIte]
        have hsum : Summable (fun l : ℤ => proj (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l)))) :=
          Summable.of_norm_bounded (summable_green_forcing_norm hz 0) fun l => by
            rw [Real.norm_eq_abs]; exact hproj_le _
        have hten : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun s => by
            refine ⟨s.sup (fun x : ℤ => x.natAbs), fun n hn x hx => Finset.mem_Icc.mpr ?_⟩
            have hle : x.natAbs ≤ s.sup (fun y : ℤ => y.natAbs) := Finset.le_sup (f := fun y : ℤ => y.natAbs) hx
            omega
        exact hsum.hasSum.comp hten
      · simp only [fn, hz, ↓reduceIte]; exact tendsto_const_nhds
  have h1 := hcomp Prod.fst continuous_fst fun v => by
    unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])
  have h2 := hcomp Prod.snd continuous_snd fun v => by
    unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1])
  have heq : scaleVStar A d = fun z =>
      (if z ∈ scheduleRegSet A d then
        ∑' l : ℤ, (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))).1 else 0,
       if z ∈ scheduleRegSet A d then
        ∑' l : ℤ, (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))).2 else 0) :=
    funext fun z => by unfold scaleVStar; split_ifs <;> rfl
  rw [heq]; exact h1.prodMk h2

lemma measurable_scaleResp (A : ℝ) (d : SineSchedule) : Measurable (scaleResp A d) := by
  have heq : scaleResp A d = fun z => if z ∈ scheduleRegSet A d then
      -(scaleAlpha A d z (scaleVStar A d z)) * projMatAlong (scheduleERaw A d z) (scheduleYSel A d z) 0 1 else 0 :=
    funext fun z => by
      unfold scaleResp; by_cases hz : z ∈ scheduleRegSet A d
      · simp only [hz, ↓reduceIte, projMatS_eq_sel hz]
      · simp only [hz, ↓reduceIte]
  rw [heq]
  have hα : Measurable (fun z => scaleAlpha A d z (scaleVStar A d z)) := by
    unfold scaleAlpha
    exact ((measurable_const.mul ((measurable_of_finite (fun i : Fin d.period => d.entry i.val)).comp measurable_fst)).mul
      ((measurable_cosRad.comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_sineRad.comp (measurable_fst.comp measurable_snd)).mul (measurable_scaleVStar A d).fst)))
  have hP01 : Measurable (fun z => projMatAlong (scheduleERaw A d z) (scheduleYSel A d z) 0 1) :=
    (measurable_matrix_iff.mp (measurable_projMatAlong (measurable_scheduleERaw A d) (measurable_scheduleYSel A d))) 0 1
  exact Measurable.ite (measurableSet_scheduleRegSet A d) (hα.neg.mul hP01) measurable_const

theorem scaleVStar_recurrence {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    scaleVStar A d (scheduleMap A d z) =
      matApp (scheduleDerivMat A d z) (scaleVStar A d z) + scaleForcing A d z := by
  have hF : scheduleMap A d z = orbitAt A d z 1 := by simp [orbitAt]
  have hz0 : z = orbitAt A d z 0 := by simp [orbitAt]
  rw [hF, scaleVStar_orbitAt_eq_tsum hz 1]
  conv_rhs => rw [hz0, scaleVStar_orbitAt_eq_tsum hz 0]
  set f1 : ℤ → ℝ × ℝ := fun l => matApp (greenKernel A d z 1 (l + 1)) (scaleForcing A d (orbitAt A d z l))
  set f0 : ℤ → ℝ × ℝ := fun l => matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))
  set M := scheduleDerivMat A d z
  have hs1_1 : Summable (fun l => (f1 l).1) :=
    Summable.of_norm_bounded (summable_green_forcing_norm hz 1) fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f1 l).2])
  have hs1_2 : Summable (fun l => (f1 l).2) :=
    Summable.of_norm_bounded (summable_green_forcing_norm hz 1) fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f1 l).1])
  have hs0_1 : Summable (fun l => (f0 l).1) :=
    Summable.of_norm_bounded (summable_green_forcing_norm hz 0) fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f0 l).2])
  have hs0_2 : Summable (fun l => (f0 l).2) :=
    Summable.of_norm_bounded (summable_green_forcing_norm hz 0) fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f0 l).1])
  have hjump : ∀ l : ℤ, f1 l - matApp M (f0 l) = if l = 0 then scaleForcing A d z else 0 := fun l => by
    dsimp only [f1, f0, M]
    have hj := greenKernel_jump (fun m => scheduleRegSet_orbitAt hz m) 0 (l + 1)
    rw [zero_add, orbitAt_zero] at hj
    have hsp : matApp (greenKernel A d z 1 (l + 1)) (scaleForcing A d (orbitAt A d z l)) -
        matApp (scheduleDerivMat A d z) (matApp (greenKernel A d z 0 (l + 1)) (scaleForcing A d (orbitAt A d z l))) =
        matApp (greenKernel A d z 1 (l + 1) - scheduleDerivMat A d z * greenKernel A d z 0 (l + 1))
          (scaleForcing A d (orbitAt A d z l)) := by
      rw [← matApp_mul_eq']; ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    rw [hsp, hj]
    by_cases hl : l = 0
    · subst hl; simp [matApp_one, orbitAt_zero]
    · have hne : l + 1 ≠ 1 := by omega
      simp [hl, hne, matApp]
  ext
  · have h1 : (∑' l : ℤ, (f1 l).1) - (M 0 0 * (∑' l : ℤ, (f0 l).1) + M 0 1 * (∑' l : ℤ, (f0 l).2)) =
        ∑' l : ℤ, ((f1 l).1 - (M 0 0 * (f0 l).1 + M 0 1 * (f0 l).2)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0_1.mul_left (M 0 0)).tsum_add (hs0_2.mul_left (M 0 1)),
        ← hs1_1.tsum_sub ((hs0_1.mul_left (M 0 0)).add (hs0_2.mul_left (M 0 1)))]
    have h2 : (fun l : ℤ => (f1 l).1 - (M 0 0 * (f0 l).1 + M 0 1 * (f0 l).2)) =
        fun l : ℤ => if l = 0 then (scaleForcing A d z).1 else 0 := funext fun l => by
      have h := congrArg Prod.fst (hjump l)
      by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte, Prod.fst_sub, matApp] at h ⊢ <;> exact h
    rw [h2, tsum_ite_eq] at h1
    change (∑' l : ℤ, (f1 l).1) = (M 0 0 * (∑' l : ℤ, (f0 l).1) + M 0 1 * (∑' l : ℤ, (f0 l).2)) + (scaleForcing A d z).1
    linarith only [h1]
  · have h1 : (∑' l : ℤ, (f1 l).2) - (M 1 0 * (∑' l : ℤ, (f0 l).1) + M 1 1 * (∑' l : ℤ, (f0 l).2)) =
        ∑' l : ℤ, ((f1 l).2 - (M 1 0 * (f0 l).1 + M 1 1 * (f0 l).2)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0_1.mul_left (M 1 0)).tsum_add (hs0_2.mul_left (M 1 1)),
        ← hs1_2.tsum_sub ((hs0_1.mul_left (M 1 0)).add (hs0_2.mul_left (M 1 1)))]
    have h2 : (fun l : ℤ => (f1 l).2 - (M 1 0 * (f0 l).1 + M 1 1 * (f0 l).2)) =
        fun l : ℤ => if l = 0 then (scaleForcing A d z).2 else 0 := funext fun l => by
      have h := congrArg Prod.snd (hjump l)
      by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte, Prod.snd_sub, matApp] at h ⊢ <;> exact h
    rw [h2, tsum_ite_eq] at h1
    change (∑' l : ℤ, (f1 l).2) = (M 1 0 * (∑' l : ℤ, (f0 l).1) + M 1 1 * (∑' l : ℤ, (f0 l).2)) + (scaleForcing A d z).2
    linarith only [h1]

theorem scaleVStar_subexp_growth {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ j : ℤ,
      norm2 (scaleVStar A d (orbitAt A d z j)) ≤ C_ε * Real.exp (ε * |(j : ℝ)|) := by
  intro ε hε
  obtain ⟨hχ0, hbd⟩ := pointwise_greenKernel_bound hz
  set χ := Classical.choose (unitU_unitS_spec hz).2.2.2
  have hχ : 0 < χ := hχ0
  set δ : ℝ := min (ε / 2) (χ / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_le : δ ≤ χ / 4 := (min_le_right _ _).trans (by linarith only [hχ])
  obtain ⟨C, hC, hC_bd⟩ := hbd δ hδ_pos hδ_le
  set B_f := |A| * scheduleMaxK d
  have hBf_nn : 0 ≤ B_f := by have := one_le_scheduleMaxK d; positivity
  have hrate : 0 < χ - 3 * δ := by have : δ ≤ χ / 8 := min_le_right _ _; linarith only [hχ, this]
  have hsum_h : Summable (fun h : ℤ => Real.exp (-(χ - 3 * δ) * |(h : ℝ)|)) := summable_exp_neg_abs_int hrate
  set S_h := ∑' h : ℤ, Real.exp (-(χ - 3 * δ) * |(h : ℝ)|)
  have hSh_nn : 0 ≤ S_h := tsum_nonneg fun _ => Real.exp_nonneg _
  set C_ε := 2 * C * B_f * Real.exp (2 * δ) * S_h + 1
  refine ⟨C_ε, by positivity, fun j => ?_⟩
  rw [scaleVStar_orbitAt_eq_tsum hz j]
  set f : ℤ → ℝ × ℝ := fun l => matApp (greenKernel A d z j (l + 1)) (scaleForcing A d (orbitAt A d z l))
  have hf_sum := summable_green_forcing_norm hz j
  have h1 : |∑' l : ℤ, (f l).1| ≤ ∑' l : ℤ, norm2 (f l) := by
    have hs1 : Summable (fun l => ‖(f l).1‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f l).2])) hf_sum
    have hn1 := norm_tsum_le_tsum_norm hs1
    rw [Real.norm_eq_abs] at hn1
    exact hn1.trans (hs1.tsum_le_tsum (fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f l).2])) hf_sum)
  have h2 : |∑' l : ℤ, (f l).2| ≤ ∑' l : ℤ, norm2 (f l) := by
    have hs2 : Summable (fun l => ‖(f l).2‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f l).1])) hf_sum
    have hn2 := norm_tsum_le_tsum_norm hs2
    rw [Real.norm_eq_abs] at hn2
    exact hn2.trans (hs2.tsum_le_tsum (fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f l).1])) hf_sum)
  have hnorm_sum : norm2 (∑' l : ℤ, (f l).1, ∑' l : ℤ, (f l).2) ≤ 2 * ∑' l : ℤ, norm2 (f l) := by
    have hnn : 0 ≤ ∑' l : ℤ, norm2 (f l) := tsum_nonneg fun _ => norm2_nonneg' _
    conv_rhs => rw [← Real.sqrt_sq (by linarith only [hnn] : 0 ≤ 2 * ∑' l : ℤ, norm2 (f l))]
    have hs1 : (∑' l : ℤ, (f l).1) ^ 2 ≤ (∑' l : ℤ, norm2 (f l)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (∑' l : ℤ, (f l).2) ^ 2 ≤ (∑' l : ℤ, norm2 (f l)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    exact Real.sqrt_le_sqrt (by unfold normSq2; dsimp only; nlinarith only [hs1, hs2, hnn])
  have hterm : ∀ l : ℤ, norm2 (f l) ≤
      (C * B_f * Real.exp (2 * δ) * Real.exp (ε * |(j : ℝ)|)) * Real.exp (-(χ - 3 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) := fun l => by
    have htri : |((l + 1 : ℤ) : ℝ)| ≤ |(j : ℝ)| + |((j - (l + 1) : ℤ) : ℝ)| := by
      have ha : ((l + 1 : ℤ) : ℝ) = (j : ℝ) + -((j - (l + 1) : ℤ) : ℝ) := by push_cast; ring
      rw [ha]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have h2δ : 2 * δ ≤ ε := by have : δ ≤ ε / 2 := min_le_left _ _; linarith only [this]
    have hCbd' : matNorm2 (greenKernel A d z j (l + 1)) ≤
        C * Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)|) :=
      hC_bd j (l + 1)
    calc norm2 (f l) ≤ matNorm2 (greenKernel A d z j (l + 1)) * norm2 (scaleForcing A d (orbitAt A d z l)) := norm2_matApp_le _ _
      _ ≤ (C * Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)|)) * B_f :=
          mul_le_mul hCbd' (norm2_scaleForcing_le A d _) (norm2_nonneg' _) (by positivity)
      _ = (C * B_f) * Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)|) := by ring
      _ ≤ (C * B_f) * Real.exp ((2 * δ + ε * |(j : ℝ)|) + -(χ - 3 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hδ_pos, htri, h2δ, abs_nonneg (j : ℝ)])) (by positivity)
      _ = (C * B_f * Real.exp (2 * δ) * Real.exp (ε * |(j : ℝ)|)) * Real.exp (-(χ - 3 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) := by
          rw [Real.exp_add, Real.exp_add]; ring
  let e_sh : ℤ ≃ ℤ :=
    { toFun := fun l => j - (l + 1)
      invFun := fun h => j - h - 1
      left_inv := fun l => by ring
      right_inv := fun h => by ring }
  have hsum_shift : (∑' l : ℤ, Real.exp (-(χ - 3 * δ) * |((j - (l + 1) : ℤ) : ℝ)|)) = S_h :=
    e_sh.tsum_eq (fun h => Real.exp (-(χ - 3 * δ) * |(h : ℝ)|))
  have hsum_le : ∑' l : ℤ, norm2 (f l) ≤ (C * B_f * Real.exp (2 * δ) * S_h) * Real.exp (ε * |(j : ℝ)|) := by
    have hdom : Summable (fun l : ℤ => (C * B_f * Real.exp (2 * δ) * Real.exp (ε * |(j : ℝ)|)) *
        Real.exp (-(χ - 3 * δ) * |((j - (l + 1) : ℤ) : ℝ)|)) :=
      (e_sh.summable_iff.mpr hsum_h).mul_left _
    calc ∑' l : ℤ, norm2 (f l)
        ≤ ∑' l : ℤ, (C * B_f * Real.exp (2 * δ) * Real.exp (ε * |(j : ℝ)|)) *
            Real.exp (-(χ - 3 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) := hf_sum.tsum_le_tsum hterm hdom
      _ = (C * B_f * Real.exp (2 * δ) * Real.exp (ε * |(j : ℝ)|)) * S_h := by rw [tsum_mul_left, hsum_shift]
      _ = (C * B_f * Real.exp (2 * δ) * S_h) * Real.exp (ε * |(j : ℝ)|) := by ring
  calc norm2 (∑' l : ℤ, (f l).1, ∑' l : ℤ, (f l).2)
      ≤ 2 * ∑' l : ℤ, norm2 (f l) := hnorm_sum
    _ ≤ (2 * C * B_f * Real.exp (2 * δ) * S_h) * Real.exp (ε * |(j : ℝ)|) := by
        have := mul_le_mul_of_nonneg_left hsum_le zero_le_two; linarith only [this]
    _ ≤ C_ε * Real.exp (ε * |(j : ℝ)|) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

/-- **Uniqueness of subexponentially bounded solutions** to `W_{j+1} = M_j W_j + b(z_j)`. -/
theorem subexp_inhomog_unique {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    {W : ℤ → ℝ × ℝ}
    (hrec : ∀ j : ℤ, W (j + 1) = matApp (scheduleDerivMat A d (orbitAt A d z j)) (W j) +
      scaleForcing A d (orbitAt A d z j))
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℤ, norm2 (W j) ≤ C * Real.exp (ε * |(j : ℝ)|)) :
    ∀ j : ℤ, W j = scaleVStar A d (orbitAt A d z j) := by
  set D : ℤ → ℝ × ℝ := fun j => W j - scaleVStar A d (orbitAt A d z j)
  have hD_step : ∀ j : ℤ, D (j + 1) = matApp (scheduleDerivMat A d (orbitAt A d z j)) (D j) := fun j => by
    dsimp only [D]
    have hV := scaleVStar_recurrence (scheduleRegSet_orbitAt hz j)
    rw [show scheduleMap A d (orbitAt A d z j) = orbitAt A d z (j + 1) by
      rw [← orbitAt_add_one]] at hV
    rw [hrec j, hV]; ext <;> simp [matApp] <;> ring
  have hD_nat : ∀ k : ℕ, D (k : ℤ) = matApp (cocycleStep A d z 0 (k : ℤ)) (D 0) := fun k => by
    induction k with
    | zero => simp [cocycleStep_self, matApp_one]
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, hD_step, ih, cocycleStep_add_one_right, matApp_mul_eq']
  have hD_neg : ∀ k : ℕ, D (-(k : ℤ)) = matApp (cocycleStep A d z 0 (-(k : ℤ))) (D 0) := fun k => by
    induction k with
    | zero => simp [cocycleStep_self, matApp_one]
    | succ k ih =>
      have hstep := hD_step (-(k + 1 : ℕ))
      rw [show (-(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hstep
      have hinv := congrArg (matApp (cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ)))) hstep
      have hmul : cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ)) * scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ))) = 1 := by
        have h1 := cocycleStep_add_one_right A d z (-(k : ℤ)) (-(k + 1 : ℕ))
        rw [show (-(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring, cocycleStep_self] at h1
        have hdet : (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))).det = 1 := by
          simp [scheduleDerivMat, Matrix.det_fin_two]
        have hadjL : Matrix.adjugate (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))) *
            scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ))) = 1 := by
          rw [Matrix.adjugate_mul, hdet, one_smul]
        have heq_adj : cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ)) =
            Matrix.adjugate (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))) := by
          calc cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ))
              = 1 * cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ)) := (Matrix.one_mul _).symm
            _ = (Matrix.adjugate (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))) *
                  scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))) *
                  cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ)) := by rw [hadjL]
            _ = Matrix.adjugate (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))) *
                  (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ))) *
                  cocycleStep A d z (-(k : ℤ)) (-(k + 1 : ℕ))) := Matrix.mul_assoc _ _ _
            _ = Matrix.adjugate (scheduleDerivMat A d (orbitAt A d z (-(k + 1 : ℕ)))) := by
                rw [← h1, Matrix.mul_one]
        rw [heq_adj]; exact hadjL
      rw [← matApp_mul_eq', hmul, matApp_one] at hinv
      rw [← hinv, ih, ← matApp_mul_eq', cocycleStep_comp]
  have hD_coc : ∀ j : ℤ, D j = matApp (cocycleStep A d z 0 j) (D 0) := fun j => by
    by_cases hj : 0 ≤ j
    · set k := j.toNat; have hk : j = (k : ℤ) := by omega
      rw [hk]; exact hD_nat k
    · set k := (-j).toNat; have hk : j = -(k : ℤ) := by omega
      rw [hk]; exact hD_neg k
  have hD0 : D 0 = 0 := by
    have hdet_ne := (unitU_unitS_spec hz).2.2.1
    set α := uCoord (unitU A d z) (unitS A d z) (D 0)
    set β := sCoord (unitU A d z) (unitS A d z) (D 0)
    have hdec : D 0 = α • unitU A d z + β • unitS A d z := frame_decomp hdet_ne (D 0)
    set χ := Classical.choose (unitU_unitS_spec hz).2.2.2
    have hχ : 0 < χ := (Classical.choose_spec (unitU_unitS_spec hz).2.2.2).1
    obtain ⟨_, K, hK1, hK⟩ := regular_unit_growth_bounds hz (show 0 < χ / 4 by positivity)
    have hK_pos : 0 < K := by linarith only [hK1]
    have hKinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
    obtain ⟨C_W, hCW⟩ := hsub (χ / 4) (by positivity)
    obtain ⟨C_V, _, hCV⟩ := scaleVStar_subexp_growth hz (χ / 4) (by positivity)
    have hD_sub : ∀ j : ℤ, norm2 (D j) ≤ (max 0 C_W + C_V) * Real.exp ((χ / 4) * |(j : ℝ)|) := fun j => by
      dsimp only [D]
      have h1 : norm2 (W j - scaleVStar A d (orbitAt A d z j)) ≤ norm2 (W j) + norm2 (scaleVStar A d (orbitAt A d z j)) := by
        rw [sub_eq_add_neg]; refine (norm2_add_le' _ _).trans_eq ?_
        congr 1; have := norm2_smul' (-1 : ℝ) (scaleVStar A d (orbitAt A d z j)); simpa using this
      have h2 := (hCW j).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_W) (Real.exp_nonneg _))
      linarith only [h1, h2, hCV j]
    have hα0 : α = 0 := by
      by_contra hα
      have hα_pos : 0 < |α| := abs_pos.mpr hα
      have hgrow : ∀ k : ℕ, |α| * K⁻¹ * Real.exp ((3 / 4 : ℝ) * χ * (k : ℝ)) ≤
          (max 0 C_W + C_V + |β| * K) * Real.exp ((χ / 4) * (k : ℝ)) := fun k => by
        have h1 : α • matApp (cocycleStep A d z 0 k) (unitU A d z) =
            D k + (-β) • matApp (cocycleStep A d z 0 k) (unitS A d z) := by
          rw [hD_coc k, hdec, matApp_add, matApp_smul, matApp_smul, neg_smul]; abel
        have htri : |α| * norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) ≤
            norm2 (D k) + |β| * norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) := by
          rw [← norm2_smul', h1]; exact (norm2_add_le' _ _).trans_eq (by rw [norm2_smul', abs_neg])
        have hUk : K⁻¹ * Real.exp ((χ - χ / 4) * (k : ℝ)) ≤ norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) :=
          (hK k).1
        have hSk : norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) ≤ K * Real.exp (-(χ - χ / 4) * (k : ℝ)) :=
          (hK k).2.2.2
        have hU : |α| * K⁻¹ * Real.exp ((3 / 4 : ℝ) * χ * (k : ℝ)) ≤
            |α| * norm2 (matApp (cocycleStep A d z 0 k) (unitU A d z)) := by
          rw [mul_assoc, show (3 / 4 : ℝ) * χ * (k : ℝ) = (χ - χ / 4) * (k : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hUk hα_pos.le
        have hS : |β| * norm2 (matApp (cocycleStep A d z 0 k) (unitS A d z)) ≤
            |β| * K * Real.exp ((χ / 4) * (k : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hSk.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith only [hχ, Nat.cast_nonneg (α := ℝ) k])) hK_pos.le)) (abs_nonneg β)
        have hDk := hD_sub k
        rw [show ((k : ℤ) : ℝ) = (k : ℝ) by rfl, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hDk
        have hadd_r : (max 0 C_W + C_V) * Real.exp ((χ / 4) * (k : ℝ)) +
            |β| * K * Real.exp ((χ / 4) * (k : ℝ)) =
            (max 0 C_W + C_V + |β| * K) * Real.exp ((χ / 4) * (k : ℝ)) := by ring
        linarith only [hU, htri, hDk, hS, hadd_r]
      obtain ⟨k, hk⟩ := exists_nat_gt ((max 0 C_W + C_V + |β| * K) / (|α| * K⁻¹ * (χ / 2)))
      have hdiv : |α| * K⁻¹ * Real.exp ((χ / 2) * (k : ℝ)) ≤ max 0 C_W + C_V + |β| * K := by
        have := mul_le_mul_of_nonneg_right (hgrow k) (Real.exp_pos (-(χ / 4) * (k : ℝ))).le
        rw [mul_assoc (|α| * K⁻¹), ← Real.exp_add, mul_assoc (max 0 C_W + C_V + |β| * K), ← Real.exp_add,
          show (3 / 4 : ℝ) * χ * (k : ℝ) + -(χ / 4) * (k : ℝ) = (χ / 2) * (k : ℝ) by ring,
          show (χ / 4) * (k : ℝ) + -(χ / 4) * (k : ℝ) = 0 by ring, Real.exp_zero, mul_one] at this
        exact this
      have hexp : (χ / 2) * (k : ℝ) + 1 ≤ Real.exp ((χ / 2) * (k : ℝ)) := Real.add_one_le_exp _
      have hden : 0 < |α| * K⁻¹ * (χ / 2) := mul_pos (mul_pos hα_pos hKinv_pos) (half_pos hχ)
      have hlt := (div_lt_iff₀ hden).mp hk
      have hprod : |α| * K⁻¹ * ((χ / 2) * (k : ℝ) + 1) ≤ |α| * K⁻¹ * Real.exp ((χ / 2) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (mul_pos hα_pos hKinv_pos).le
      nlinarith only [hdiv, hprod, hlt, hα_pos, hKinv_pos]
    have hβ0 : β = 0 := by
      have hz_rev : scheduleRev d z ∈ scheduleRegSet A d := (mem_scheduleRegSet_scheduleRev_iff A d z).mpr hz
      have hχ_rev : Classical.choose (unitU_unitS_spec hz_rev).2.2.2 = χ := by
        have h1 := isScheduleRegular_scheduleRev (Classical.choose_spec (unitU_unitS_spec hz).2.2.2)
        have h2 := Classical.choose_spec (unitU_unitS_spec hz_rev).2.2.2
        linarith only [(scheduleSel_spec_of_regular h1).1, (scheduleSel_spec_of_regular h2).1]
      obtain ⟨_, K₂, hK2_ge1, hK2⟩ := regular_unit_growth_bounds hz_rev (show 0 < χ / 4 by positivity)
      rw [hχ_rev] at hK2
      have hK2_pos : 0 < K₂ := by linarith only [hK2_ge1]
      have hK2inv_pos : 0 < K₂⁻¹ := inv_pos.mpr hK2_pos
      by_contra hβ
      have hβ_pos : 0 < |β| := abs_pos.mpr hβ
      have hS_lb : ∀ k : ℕ, K₂⁻¹ * Real.exp ((3 / 4 : ℝ) * χ * (k : ℝ)) ≤
          norm2 (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z)) := fun k => by
        have hcol : revLift (unitS A d z) = unitU A d (scheduleRev d z) ∨
            revLift (unitS A d z) = -unitU A d (scheduleRev d z) :=
          eq_or_eq_neg_of_unit_det2_zero (unitU_unitS_spec hz_rev).1
            (by rw [norm2_revLift]; exact (unitU_unitS_spec hz).2.1)
            (by rw [show det2 (unitU A d (scheduleRev d z)) (revLift (unitS A d z)) =
                  -det2 (revLift (unitS A d z)) (unitU A d (scheduleRev d z)) by unfold det2; ring,
                unitU_scheduleRev_collinear hz, neg_zero])
        have heq : norm2 (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z)) =
            norm2 (matApp (cocycleStep A d (scheduleRev d z) 0 k) (unitU A d (scheduleRev d z))) := by
          rw [cocycleStep_scheduleRev, neg_zero, matApp_mul_eq', matApp_mul_eq', matApp_J_rev, matApp_J_rev, norm2_revLift]
          rcases hcol with h | h
          · rw [← h, show revLift (revLift (unitS A d z)) = unitS A d z by ext <;> simp [revLift]]
          · have h' : unitU A d (scheduleRev d z) = -revLift (unitS A d z) := by rw [← neg_eq_iff_eq_neg]; exact h.symm
            rw [h', show revLift (-revLift (unitS A d z)) = -(unitS A d z) by ext <;> simp [revLift],
              show matApp _ (-(unitS A d z)) = -matApp _ (unitS A d z) by
                have := matApp_smul (cocycleStep A d z 0 (-(k : ℤ))) (-1 : ℝ) (unitS A d z); simpa using this,
              show norm2 (-matApp _ _) = norm2 (matApp _ _) by
                have := norm2_smul' (-1 : ℝ) (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z)); simpa using this]
        rw [heq, show (3 / 4 : ℝ) * χ * (k : ℝ) = (χ - χ / 4) * (k : ℝ) by ring]; exact (hK2 k).1
      have hgrow : ∀ k : ℕ, |β| * K₂⁻¹ * Real.exp ((3 / 4 : ℝ) * χ * (k : ℝ)) ≤
          (max 0 C_W + C_V) * Real.exp ((χ / 4) * (k : ℝ)) := fun k => by
        have h1 : D (-(k : ℤ)) = β • matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z) := by
          rw [hD_coc (-(k : ℤ)), hdec, hα0, zero_smul, zero_add, matApp_smul]
        have hDk := hD_sub (-(k : ℤ))
        rw [h1, norm2_smul', show ((-(k : ℤ) : ℤ) : ℝ) = -(k : ℝ) by push_cast; rfl,
          abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hDk
        have hlb' : |β| * K₂⁻¹ * Real.exp ((3 / 4 : ℝ) * χ * (k : ℝ)) ≤
            |β| * norm2 (matApp (cocycleStep A d z 0 (-(k : ℤ))) (unitS A d z)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS_lb k) hβ_pos.le
        exact hlb'.trans hDk
      obtain ⟨k, hk⟩ := exists_nat_gt ((max 0 C_W + C_V) / (|β| * K₂⁻¹ * (χ / 2)))
      have hdiv : |β| * K₂⁻¹ * Real.exp ((χ / 2) * (k : ℝ)) ≤ max 0 C_W + C_V := by
        have := mul_le_mul_of_nonneg_right (hgrow k) (Real.exp_pos (-(χ / 4) * (k : ℝ))).le
        rw [mul_assoc (|β| * K₂⁻¹), ← Real.exp_add, mul_assoc (max 0 C_W + C_V), ← Real.exp_add,
          show (3 / 4 : ℝ) * χ * (k : ℝ) + -(χ / 4) * (k : ℝ) = (χ / 2) * (k : ℝ) by ring,
          show (χ / 4) * (k : ℝ) + -(χ / 4) * (k : ℝ) = 0 by ring, Real.exp_zero, mul_one] at this
        exact this
      have hexp : (χ / 2) * (k : ℝ) + 1 ≤ Real.exp ((χ / 2) * (k : ℝ)) := Real.add_one_le_exp _
      have hden : 0 < |β| * K₂⁻¹ * (χ / 2) := mul_pos (mul_pos hβ_pos hK2inv_pos) (half_pos hχ)
      have hlt := (div_lt_iff₀ hden).mp hk
      have hprod : |β| * K₂⁻¹ * ((χ / 2) * (k : ℝ) + 1) ≤ |β| * K₂⁻¹ * Real.exp ((χ / 2) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (mul_pos hβ_pos hK2inv_pos).le
      nlinarith only [hdiv, hprod, hlt, hβ_pos, hK2inv_pos]
    rw [hdec, hα0, hβ0, zero_smul, zero_smul, add_zero]
  intro j
  have h0 : D j = 0 := by rw [hD_coc j, hD0]; simp [matApp]
  exact sub_eq_zero.mp h0

end SmallParameterStandardMap.Rigidity.R24
