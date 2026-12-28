module

public import SmallParameterStandardMap.Rigidity.R09.Step2c3c_UniformGreenBounds
public import SmallParameterStandardMap.Rigidity.R24.Step1a2_ScaleVStarAndUnique

@[expose] public section

/-!
# Track 5 (`R24`, Stage 2a): Exponential Comparison of `scaleVStar`, `projMatS`, and `scaleResp`

Proves `scaleResp_exp_comparison_along_inserted` (`R24` L108–136): along the inserted orbits
`w M` of any `U : UniformInsertedOrbitBounds S`,
1. `subexp_forced_eq_tsum_green`: any subexponential solution `D` of `D (l + 1) = M_l^w D l + f l`
   with subexponential forcing `f` equals `∑' l, G^w(j, l + 1) f l`.
2. `abs_projMatAlong_01_sub_le`: `|P₁ 0 1 - P₂ 0 1| ≤ |det2 u₂ s₂|⁻¹ * |det2 u₁ s₁|⁻¹ * (|det2 u₁ u₂| + |det2 s₁ s₂|)`,
   giving exponential comparison of `projMatS` directly from `U.hline` + `U.hcon`.
3. Formula `(7)` + `U.hgreen` gives exponential comparison of `scaleVStar` uniformly in `M ≥ 1`.
4. Combining (2) & (3) with Lipschitz bounds on `cosRad`/`sineRad` yields
   `|scaleResp A d (orbitAt A d (w M) j) - scaleResp A d (refOrbit S M j)| ≤ C_R * exp (-c_R * refDist M S.n j)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

/-! ### 1. Lipschitz bounds for `sineRad`, `scaleForcing`, and `projMatAlong` -/

lemma abs_sineRad_sub_le_dist (q₁ q₂ : RadianCircle) :
    |sineRad q₁ - sineRad q₂| ≤ dist q₁ q₂ := by
  induction q₁ using QuotientAddGroup.induction_on with
  | H x₁ =>
    induction q₂ using QuotientAddGroup.induction_on with
    | H x₂ =>
      change |sineRad (x₁ : RadianCircle) - sineRad (x₂ : RadianCircle)| ≤
        dist (x₁ : RadianCircle) (x₂ : RadianCircle)
      have hs1 : sineRad (x₁ : RadianCircle) = Real.sin x₁ := rfl
      have hs2 : sineRad (x₂ : RadianCircle) = Real.sin x₂ := rfl
      rw [hs1, hs2, dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
      refine (Metric.le_infDist ⟨0, (AddSubgroup.zmultiples (2 * Real.pi)).zero_mem⟩).mpr ?_
      rintro s ⟨k, rfl⟩
      dsimp only
      rw [Real.dist_eq, zsmul_eq_mul]
      have hsin : Real.sin (x₂ + (k : ℝ) * (2 * Real.pi)) = Real.sin x₂ := by
        simpa [mul_comm] using Real.sin_add_int_mul_two_pi x₂ k
      rw [← hsin]
      calc |Real.sin x₁ - Real.sin (x₂ + (k : ℝ) * (2 * Real.pi))|
          ≤ |x₁ - (x₂ + (k : ℝ) * (2 * Real.pi))| := Real.abs_sin_sub_sin_le _ _
        _ = |x₁ - x₂ - (k : ℝ) * (2 * Real.pi)| := by ring_nf

lemma norm2_scaleForcing_sub_le (A : ℝ) (d : SineSchedule)
    {z₁ z₂ : Fin d.period × RadianTorus} (hsh : z₁.1 = z₂.1) :
    norm2 (scaleForcing A d z₁ - scaleForcing A d z₂) ≤ |A| * scheduleMaxK d * dist z₁.2 z₂.2 := by
  have heq : norm2 (scaleForcing A d z₁ - scaleForcing A d z₂) =
      |A * d.entry z₁.1.val * (sineRad z₁.2.1 - sineRad z₂.2.1)| := by
    unfold scaleForcing norm2 normSq2
    rw [Prod.fst_sub, Prod.snd_sub, hsh, sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
      Real.sqrt_sq_eq_abs]
    congr 1; ring
  rw [heq, abs_mul, abs_mul]
  have hq : dist z₁.2.1 z₂.2.1 ≤ dist z₁.2 z₂.2 := le_max_left _ _
  calc |A| * |d.entry z₁.1.val| * |sineRad z₁.2.1 - sineRad z₂.2.1|
      ≤ |A| * scheduleMaxK d * dist z₁.2.1 z₂.2.1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg _))
          (abs_sineRad_sub_le_dist _ _) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
    _ ≤ |A| * scheduleMaxK d * dist z₁.2 z₂.2 :=
        mul_le_mul_of_nonneg_left hq (by have := one_le_scheduleMaxK d; positivity)

lemma abs_projMatAlong_01_sub_le {u₁ s₁ u₂ s₂ : ℝ × ℝ}
    (hu1 : norm2 u₁ = 1) (hs1 : norm2 s₁ = 1)
    (hu2 : norm2 u₂ = 1) (hs2 : norm2 s₂ = 1)
    (hdet1 : det2 u₁ s₁ ≠ 0) (hdet2 : det2 u₂ s₂ ≠ 0) :
    |projMatAlong u₁ s₁ 0 1 - projMatAlong u₂ s₂ 0 1| ≤
      |det2 u₂ s₂|⁻¹ * |det2 u₁ s₁|⁻¹ * (|det2 u₁ u₂| + |det2 s₁ s₂|) := by
  have hv01 : norm2 (0, 1) = 1 := by unfold norm2 normSq2; simp
  have hcol : |projMatAlong u₁ s₁ 0 1 - projMatAlong u₂ s₂ 0 1| ≤
      norm2 (matApp (projMatAlong u₁ s₁ - projMatAlong u₂ s₂) (0, 1)) := by
    unfold matApp norm2 normSq2
    simp only [Matrix.sub_apply, mul_zero, mul_one, zero_add]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (projMatAlong u₁ s₁ 1 1 - projMatAlong u₂ s₂ 1 1)])
  have hmat_sub : ∀ w : ℝ × ℝ, matApp (projMatAlong u₁ s₁ - projMatAlong u₂ s₂) w =
      matApp (projMatAlong u₁ s₁) w - matApp (projMatAlong u₂ s₂) w := fun w => by
    ext <;> simp [matApp, Matrix.sub_apply] <;> ring
  have hon_u2 : matApp (projMatAlong u₁ s₁ - projMatAlong u₂ s₂) u₂ =
      (det2 u₁ u₂ / det2 u₁ s₁) • s₁ := by
    rw [hmat_sub, projMatAlong_ker, sub_zero, matApp_projMatAlong]
  have hon_s2 : matApp (projMatAlong u₁ s₁ - projMatAlong u₂ s₂) s₂ =
      (det2 s₁ s₂ / det2 u₁ s₁) • u₁ := by
    rw [hmat_sub, projMatAlong_self hdet2, matApp_projMatAlong]
    have hdec := frame_decomp hdet1 s₂
    unfold uCoord sCoord at hdec
    have hsym : det2 s₂ s₁ = -det2 s₁ s₂ := by unfold det2; ring
    have hsub : (det2 u₁ s₂ / det2 u₁ s₁) • s₁ - s₂ = -((det2 s₂ s₁ / det2 u₁ s₁) • u₁) := by
      conv_lhs => rhs; rw [hdec]
      ext <;> simp
    rw [hsub, hsym, neg_div, neg_smul, neg_neg]
  have hdec01 := frame_decomp hdet2 (0, 1)
  have hlin : matApp (projMatAlong u₁ s₁ - projMatAlong u₂ s₂) (0, 1) =
      uCoord u₂ s₂ (0, 1) • ((det2 u₁ u₂ / det2 u₁ s₁) • s₁) +
      sCoord u₂ s₂ (0, 1) • ((det2 s₁ s₂ / det2 u₁ s₁) • u₁) := by
    conv_lhs => rw [hdec01]
    rw [matApp_add, matApp_smul, matApp_smul, hon_u2, hon_s2]
  have huC : |uCoord u₂ s₂ (0, 1)| ≤ |det2 u₂ s₂|⁻¹ := by
    unfold uCoord; rw [abs_div, div_eq_inv_mul]
    have h1 : |det2 (0, 1) s₂| ≤ 1 := by
      calc |det2 (0, 1) s₂| ≤ norm2 (0, 1) * norm2 s₂ := det2_le_norm2_mul _ _
        _ = 1 := by rw [hv01, hs2, mul_one]
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))).trans_eq (mul_one _)
  have hsC : |sCoord u₂ s₂ (0, 1)| ≤ |det2 u₂ s₂|⁻¹ := by
    unfold sCoord; rw [abs_div, div_eq_inv_mul]
    have h1 : |det2 u₂ (0, 1)| ≤ 1 := by
      calc |det2 u₂ (0, 1)| ≤ norm2 u₂ * norm2 (0, 1) := det2_le_norm2_mul _ _
        _ = 1 := by rw [hu2, hv01, mul_one]
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))).trans_eq (mul_one _)
  have htri : norm2 (matApp (projMatAlong u₁ s₁ - projMatAlong u₂ s₂) (0, 1)) ≤
      |uCoord u₂ s₂ (0, 1)| * (|det2 u₁ u₂| / |det2 u₁ s₁|) +
      |sCoord u₂ s₂ (0, 1)| * (|det2 s₁ s₂| / |det2 u₁ s₁|) := by
    rw [hlin]
    refine (norm2_add_le' _ _).trans_eq ?_
    rw [norm2_smul', norm2_smul', norm2_smul', norm2_smul', hs1, hu1, mul_one, mul_one, abs_div, abs_div]
  have hbd1 : |uCoord u₂ s₂ (0, 1)| * (|det2 u₁ u₂| / |det2 u₁ s₁|) ≤
      |det2 u₂ s₂|⁻¹ * (|det2 u₁ u₂| / |det2 u₁ s₁|) :=
    mul_le_mul_of_nonneg_right huC (by positivity)
  have hbd2 : |sCoord u₂ s₂ (0, 1)| * (|det2 s₁ s₂| / |det2 u₁ s₁|) ≤
      |det2 u₂ s₂|⁻¹ * (|det2 s₁ s₂| / |det2 u₁ s₁|) :=
    mul_le_mul_of_nonneg_right hsC (by positivity)
  have hrhs : |det2 u₂ s₂|⁻¹ * (|det2 u₁ u₂| / |det2 u₁ s₁|) +
      |det2 u₂ s₂|⁻¹ * (|det2 s₁ s₂| / |det2 u₁ s₁|) =
      |det2 u₂ s₂|⁻¹ * |det2 u₁ s₁|⁻¹ * (|det2 u₁ u₂| + |det2 s₁ s₂|) := by
    rw [div_eq_inv_mul, div_eq_inv_mul]; ring
  linarith only [hcol, htri, hbd1, hbd2, hrhs]

/-! ### 2. Green representation for general subexponential forcing -/

private lemma summable_green_subexp_forcing {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw : w ∈ scheduleRegSet A d)
    {f : ℤ → ℝ × ℝ}
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ l : ℤ, norm2 (f l) ≤ C * Real.exp (ε * |(l : ℝ)|))
    (j : ℤ) :
    Summable (fun l : ℤ => norm2 (matApp (greenKernel A d w j (l + 1)) (f l))) := by
  obtain ⟨hχ0, hbd⟩ := pointwise_greenKernel_bound hw
  set χ := Classical.choose (unitU_unitS_spec hw).2.2.2
  have hχ : 0 < χ := hχ0
  obtain ⟨C_g, hCg, hCg_bd⟩ := hbd (χ / 8) (by positivity) (by linarith only [hχ])
  obtain ⟨C_f, hCf⟩ := hf_sub (χ / 8) (by positivity)
  set B_f := max 0 C_f
  have hdom : Summable (fun l : ℤ =>
      (C_g * B_f * Real.exp ((7 / 8 : ℝ) * χ * |(j : ℝ)| + (9 / 8 : ℝ) * χ)) *
        Real.exp (-((3 / 8 : ℝ) * χ) * |(l : ℝ)|)) :=
    (summable_exp_neg_abs_int (by positivity)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm2_nonneg' _) (fun l => ?_) hdom
  have h1 := norm2_matApp_le (greenKernel A d w j (l + 1)) (f l)
  have h2 : matNorm2 (greenKernel A d w j (l + 1)) ≤
      C_g * Real.exp (-(χ - χ / 8) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * (χ / 8) * |((l + 1 : ℤ) : ℝ)|) :=
    hCg_bd j (l + 1)
  have h3 : norm2 (f l) ≤ B_f * Real.exp ((χ / 8) * |(l : ℝ)|) :=
    (hCf l).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_f) (Real.exp_nonneg _))
  have htri1 : |(l : ℝ)| - |(j : ℝ)| - 1 ≤ |((j - (l + 1) : ℤ) : ℝ)| := by
    have ha : (l : ℝ) = (-((j - (l + 1) : ℤ) : ℝ) + (j : ℝ)) + (-1) := by push_cast; ring
    have h1a := abs_add_le (-((j - (l + 1) : ℤ) : ℝ) + (j : ℝ)) (-1)
    have h2a := abs_add_le (-((j - (l + 1) : ℤ) : ℝ)) (j : ℝ)
    rw [abs_neg, abs_one] at h1a; rw [abs_neg] at h2a; rw [← ha] at h1a; linarith only [h1a, h2a]
  have htri2 : |((l + 1 : ℤ) : ℝ)| ≤ |(l : ℝ)| + 1 := by
    push_cast; exact (abs_add_le (l : ℝ) 1).trans_eq (by rw [abs_one])
  calc norm2 (matApp (greenKernel A d w j (l + 1)) (f l))
      ≤ (C_g * Real.exp (-(χ - χ / 8) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * (χ / 8) * |((l + 1 : ℤ) : ℝ)|)) *
          (B_f * Real.exp ((χ / 8) * |(l : ℝ)|)) :=
        h1.trans (mul_le_mul h2 h3 (norm2_nonneg' _) (by positivity))
    _ = (C_g * B_f) * (Real.exp (-(χ - χ / 8) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * (χ / 8) * |((l + 1 : ℤ) : ℝ)|) *
          Real.exp ((χ / 8) * |(l : ℝ)|)) := by ring
    _ = (C_g * B_f) * Real.exp (-(7 / 8 : ℝ) * χ * |((j - (l + 1) : ℤ) : ℝ)| + (χ / 4) * |((l + 1 : ℤ) : ℝ)| +
          (χ / 8) * |(l : ℝ)|) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ (C_g * B_f) * Real.exp (((7 / 8 : ℝ) * χ * |(j : ℝ)| + (9 / 8 : ℝ) * χ) + -((3 / 8 : ℝ) * χ) * |(l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hχ, htri1, htri2, abs_nonneg (l : ℝ)])) (by positivity)
    _ = (C_g * B_f * Real.exp ((7 / 8 : ℝ) * χ * |(j : ℝ)| + (9 / 8 : ℝ) * χ)) *
          Real.exp (-((3 / 8 : ℝ) * χ) * |(l : ℝ)|) := by rw [Real.exp_add]; ring

private lemma green_tsum_rec {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw : w ∈ scheduleRegSet A d)
    {f : ℤ → ℝ × ℝ}
    (hsum : ∀ j : ℤ, Summable (fun l : ℤ => norm2 (matApp (greenKernel A d w j (l + 1)) (f l))))
    (j : ℤ) :
    (∑' l : ℤ, (matApp (greenKernel A d w (j + 1) (l + 1)) (f l)).1,
     ∑' l : ℤ, (matApp (greenKernel A d w (j + 1) (l + 1)) (f l)).2) =
      matApp (scheduleDerivMat A d (orbitAt A d w j))
        (∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).1,
         ∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).2) + f j := by
  set g1 : ℤ → ℝ × ℝ := fun l => matApp (greenKernel A d w (j + 1) (l + 1)) (f l)
  set g0 : ℤ → ℝ × ℝ := fun l => matApp (greenKernel A d w j (l + 1)) (f l)
  set M := scheduleDerivMat A d (orbitAt A d w j)
  have hcomp_sum : ∀ {g : ℤ → ℝ × ℝ}, Summable (fun l => norm2 (g l)) →
      Summable (fun l => (g l).1) ∧ Summable (fun l => (g l).2) := fun {g} hg =>
    ⟨Summable.of_norm_bounded hg fun l => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g l).2]),
     Summable.of_norm_bounded hg fun l => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g l).1])⟩
  obtain ⟨hs1_1, hs1_2⟩ := hcomp_sum (hsum (j + 1))
  obtain ⟨hs0_1, hs0_2⟩ := hcomp_sum (hsum j)
  have hjump : ∀ l : ℤ, g1 l - matApp M (g0 l) = if l = j then f j else 0 := fun l => by
    dsimp only [g1, g0, M]
    have hj := greenKernel_jump (fun m => scheduleRegSet_orbitAt hw m) j (l + 1)
    have hsp : matApp (greenKernel A d w (j + 1) (l + 1)) (f l) -
        matApp (scheduleDerivMat A d (orbitAt A d w j)) (matApp (greenKernel A d w j (l + 1)) (f l)) =
        matApp (greenKernel A d w (j + 1) (l + 1) - scheduleDerivMat A d (orbitAt A d w j) * greenKernel A d w j (l + 1)) (f l) := by
      rw [← matApp_mul_eq']; ext <;> simp [matApp, Matrix.sub_apply] <;> ring
    rw [hsp, hj]
    by_cases hl : l = j
    · subst hl; simp [matApp_one]
    · have hne : l + 1 ≠ j + 1 := by omega
      simp [hl, hne, matApp]
  refine Prod.ext ?_ ?_
  · have h1 : (∑' l : ℤ, (g1 l).1) - (M 0 0 * (∑' l : ℤ, (g0 l).1) + M 0 1 * (∑' l : ℤ, (g0 l).2)) =
        ∑' l : ℤ, ((g1 l).1 - (M 0 0 * (g0 l).1 + M 0 1 * (g0 l).2)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0_1.mul_left (M 0 0)).tsum_add (hs0_2.mul_left (M 0 1)),
        ← hs1_1.tsum_sub ((hs0_1.mul_left (M 0 0)).add (hs0_2.mul_left (M 0 1)))]
    have h2 : (fun l : ℤ => (g1 l).1 - (M 0 0 * (g0 l).1 + M 0 1 * (g0 l).2)) =
        fun l : ℤ => if l = j then (f j).1 else 0 := funext fun l => by
      have h := congrArg Prod.fst (hjump l)
      by_cases hl : l = j <;> simp only [hl, ↓reduceIte, Prod.fst_sub, matApp] at h ⊢ <;> exact h
    rw [h2, tsum_ite_eq] at h1
    change (∑' l : ℤ, (g1 l).1) = (M 0 0 * (∑' l : ℤ, (g0 l).1) + M 0 1 * (∑' l : ℤ, (g0 l).2)) + (f j).1
    linarith only [h1]
  · have h1 : (∑' l : ℤ, (g1 l).2) - (M 1 0 * (∑' l : ℤ, (g0 l).1) + M 1 1 * (∑' l : ℤ, (g0 l).2)) =
        ∑' l : ℤ, ((g1 l).2 - (M 1 0 * (g0 l).1 + M 1 1 * (g0 l).2)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0_1.mul_left (M 1 0)).tsum_add (hs0_2.mul_left (M 1 1)),
        ← hs1_2.tsum_sub ((hs0_1.mul_left (M 1 0)).add (hs0_2.mul_left (M 1 1)))]
    have h2 : (fun l : ℤ => (g1 l).2 - (M 1 0 * (g0 l).1 + M 1 1 * (g0 l).2)) =
        fun l : ℤ => if l = j then (f j).2 else 0 := funext fun l => by
      have h := congrArg Prod.snd (hjump l)
      by_cases hl : l = j <;> simp only [hl, ↓reduceIte, Prod.snd_sub, matApp] at h ⊢ <;> exact h
    rw [h2, tsum_ite_eq] at h1
    change (∑' l : ℤ, (g1 l).2) = (M 1 0 * (∑' l : ℤ, (g0 l).1) + M 1 1 * (∑' l : ℤ, (g0 l).2)) + (f j).2
    linarith only [h1]

lemma norm2_tsum_pair_le {g : ℤ → ℝ × ℝ} (hg : Summable (fun l => norm2 (g l))) :
    norm2 (∑' l : ℤ, (g l).1, ∑' l : ℤ, (g l).2) ≤ 2 * ∑' l : ℤ, norm2 (g l) := by
  have h1 : |∑' l : ℤ, (g l).1| ≤ ∑' l : ℤ, norm2 (g l) := by
    have hs1 : Summable (fun l => ‖(g l).1‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g l).2])) hg
    have hn1 := norm_tsum_le_tsum_norm hs1; rw [Real.norm_eq_abs] at hn1
    exact hn1.trans (hs1.tsum_le_tsum (fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g l).2])) hg)
  have h2 : |∑' l : ℤ, (g l).2| ≤ ∑' l : ℤ, norm2 (g l) := by
    have hs2 : Summable (fun l => ‖(g l).2‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g l).1])) hg
    have hn2 := norm_tsum_le_tsum_norm hs2; rw [Real.norm_eq_abs] at hn2
    exact hn2.trans (hs2.tsum_le_tsum (fun l => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g l).1])) hg)
  have hnn : 0 ≤ ∑' l : ℤ, norm2 (g l) := tsum_nonneg fun _ => norm2_nonneg' _
  conv_rhs => rw [← Real.sqrt_sq (by linarith only [hnn] : 0 ≤ 2 * ∑' l : ℤ, norm2 (g l))]
  have hs1 : (∑' l : ℤ, (g l).1) ^ 2 ≤ (∑' l : ℤ, norm2 (g l)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : (∑' l : ℤ, (g l).2) ^ 2 ≤ (∑' l : ℤ, norm2 (g l)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  exact Real.sqrt_le_sqrt (by unfold normSq2; dsimp only; nlinarith only [hs1, hs2, hnn])

private lemma green_tsum_subexp {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw : w ∈ scheduleRegSet A d)
    {f : ℤ → ℝ × ℝ}
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ l : ℤ, norm2 (f l) ≤ C * Real.exp (ε * |(l : ℝ)|))
    (hsum : ∀ j : ℤ, Summable (fun l : ℤ => norm2 (matApp (greenKernel A d w j (l + 1)) (f l)))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℤ,
      norm2 (∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).1,
             ∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).2) ≤ C * Real.exp (ε * |(j : ℝ)|) := by
  obtain ⟨hχ0, hbd⟩ := pointwise_greenKernel_bound hw
  set χ := Classical.choose (unitU_unitS_spec hw).2.2.2
  have hχ : 0 < χ := hχ0
  intro ε hε
  set δ : ℝ := min (ε / 3) (χ / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ χ / 4 := (min_le_right _ _).trans (by linarith only [hχ])
  obtain ⟨C_g, hCg, hCg_bd⟩ := hbd δ hδ_pos hδ_le
  obtain ⟨C_f, hCf⟩ := hf_sub δ hδ_pos
  set B_f := max 0 C_f
  have hrate : 0 < χ - 4 * δ := by have : δ ≤ χ / 10 := min_le_right _ _; linarith only [hχ, this]
  have hsum_h : Summable (fun h : ℤ => Real.exp (-(χ - 4 * δ) * |(h : ℝ)|)) := summable_exp_neg_abs_int hrate
  set S_h := ∑' h : ℤ, Real.exp (-(χ - 4 * δ) * |(h : ℝ)|)
  refine ⟨2 * C_g * B_f * Real.exp (3 * δ) * S_h + 1, fun j => ?_⟩
  set g : ℤ → ℝ × ℝ := fun l => matApp (greenKernel A d w j (l + 1)) (f l)
  have hg_sum := hsum j
  have hterm : ∀ l : ℤ, norm2 (g l) ≤
      (C_g * B_f * Real.exp (3 * δ) * Real.exp (ε * |(j : ℝ)|)) * Real.exp (-(χ - 4 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) := fun l => by
    have htri1 : |((l + 1 : ℤ) : ℝ)| ≤ |(j : ℝ)| + |((j - (l + 1) : ℤ) : ℝ)| := by
      have ha : ((l + 1 : ℤ) : ℝ) = (j : ℝ) + -((j - (l + 1) : ℤ) : ℝ) := by push_cast; ring
      rw [ha]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have htri2 : |(l : ℝ)| ≤ |(j : ℝ)| + |((j - (l + 1) : ℤ) : ℝ)| + 1 := by
      have ha : (l : ℝ) = ((l + 1 : ℤ) : ℝ) + (-1) := by push_cast; ring
      have h1a := abs_add_le ((l + 1 : ℤ) : ℝ) (-1); rw [abs_neg, abs_one, ← ha] at h1a
      linarith only [h1a, htri1]
    have h3δ : 3 * δ ≤ ε := by have : δ ≤ ε / 3 := min_le_left _ _; linarith only [this]
    have hCbd' : matNorm2 (greenKernel A d w j (l + 1)) ≤
        C_g * Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)|) :=
      hCg_bd j (l + 1)
    have hfl' : norm2 (f l) ≤ B_f * Real.exp (δ * |(l : ℝ)|) :=
      (hCf l).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_f) (Real.exp_nonneg _))
    calc norm2 (g l) ≤ matNorm2 (greenKernel A d w j (l + 1)) * norm2 (f l) := norm2_matApp_le _ _
      _ ≤ (C_g * Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)|)) *
            (B_f * Real.exp (δ * |(l : ℝ)|)) :=
          mul_le_mul hCbd' hfl' (norm2_nonneg' _) (by positivity)
      _ = (C_g * B_f) * (Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)|) *
            Real.exp (δ * |(l : ℝ)|)) := by ring
      _ = (C_g * B_f) * Real.exp (-(χ - δ) * |((j - (l + 1) : ℤ) : ℝ)| + 2 * δ * |((l + 1 : ℤ) : ℝ)| + δ * |(l : ℝ)|) := by
          rw [← Real.exp_add]
      _ ≤ (C_g * B_f) * Real.exp ((3 * δ + ε * |(j : ℝ)|) + -(χ - 4 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith only [hδ_pos, htri1, htri2, h3δ, abs_nonneg (j : ℝ)])) (by positivity)
      _ = (C_g * B_f * Real.exp (3 * δ) * Real.exp (ε * |(j : ℝ)|)) * Real.exp (-(χ - 4 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) := by
          rw [Real.exp_add, Real.exp_add]; ring
  let e_sh : ℤ ≃ ℤ :=
    { toFun := fun l => j - (l + 1)
      invFun := fun h => j - h - 1
      left_inv := fun l => by ring
      right_inv := fun h => by ring }
  have hdom : Summable (fun l : ℤ => (C_g * B_f * Real.exp (3 * δ) * Real.exp (ε * |(j : ℝ)|)) *
      Real.exp (-(χ - 4 * δ) * |((j - (l + 1) : ℤ) : ℝ)|)) :=
    (e_sh.summable_iff.mpr hsum_h).mul_left _
  have hts_eq : (∑' l : ℤ, Real.exp (-(χ - 4 * δ) * |((j - (l + 1) : ℤ) : ℝ)|)) = S_h :=
    e_sh.tsum_eq (fun h => Real.exp (-(χ - 4 * δ) * |(h : ℝ)|))
  have hsum_le : ∑' l : ℤ, norm2 (g l) ≤ (C_g * B_f * Real.exp (3 * δ) * S_h) * Real.exp (ε * |(j : ℝ)|) := by
    calc ∑' l : ℤ, norm2 (g l)
        ≤ ∑' l : ℤ, (C_g * B_f * Real.exp (3 * δ) * Real.exp (ε * |(j : ℝ)|)) *
            Real.exp (-(χ - 4 * δ) * |((j - (l + 1) : ℤ) : ℝ)|) := hg_sum.tsum_le_tsum hterm hdom
      _ = (C_g * B_f * Real.exp (3 * δ) * Real.exp (ε * |(j : ℝ)|)) * S_h := by
          rw [tsum_mul_left, hts_eq]
      _ = (C_g * B_f * Real.exp (3 * δ) * S_h) * Real.exp (ε * |(j : ℝ)|) := by ring
  have h2l : 2 * ∑' l : ℤ, norm2 (g l) ≤ (2 * C_g * B_f * Real.exp (3 * δ) * S_h) * Real.exp (ε * |(j : ℝ)|) := by
    have := mul_le_mul_of_nonneg_left hsum_le zero_le_two; linarith only [this]
  exact (norm2_tsum_pair_le hg_sum).trans (h2l.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)))

lemma subexp_forced_eq_tsum_green {A : ℝ} {d : SineSchedule}
    {w : Fin d.period × RadianTorus} (hw : w ∈ scheduleRegSet A d)
    {f D : ℤ → ℝ × ℝ}
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ l : ℤ, norm2 (f l) ≤ C * Real.exp (ε * |(l : ℝ)|))
    (hD_rec : ∀ l : ℤ, D (l + 1) = matApp (scheduleDerivMat A d (orbitAt A d w l)) (D l) + f l)
    (hD_sub : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ l : ℤ, norm2 (D l) ≤ C * Real.exp (ε * |(l : ℝ)|)) :
    ∀ j : ℤ,
      Summable (fun l : ℤ => norm2 (matApp (greenKernel A d w j (l + 1)) (f l))) ∧
      D j = (∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).1,
             ∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).2) := by
  have hsum_f := summable_green_subexp_forcing hw hf_sub
  let D_G : ℤ → ℝ × ℝ := fun j =>
    (∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).1,
     ∑' l : ℤ, (matApp (greenKernel A d w j (l + 1)) (f l)).2)
  have hDG_rec := green_tsum_rec hw hsum_f
  have hDG_sub := green_tsum_subexp hw hf_sub hsum_f
  let W : ℤ → ℝ × ℝ := fun l => scaleVStar A d (orbitAt A d w l) + (D l - D_G l)
  have hW_eq := subexp_inhomog_unique hw (W := W)
    (fun j => by
      dsimp only [W, D_G]
      have hV := scaleVStar_recurrence (scheduleRegSet_orbitAt hw j)
      rw [show scheduleMap A d (orbitAt A d w j) = orbitAt A d w (j + 1) by rw [← orbitAt_add_one]] at hV
      rw [hV, hD_rec j, hDG_rec j]; ext <;> simp [matApp] <;> ring)
    (fun ε hε => by
      obtain ⟨C_V, _, hCV⟩ := scaleVStar_subexp_growth hw ε hε
      obtain ⟨C_D, hCD⟩ := hD_sub ε hε
      obtain ⟨C_G, hCG⟩ := hDG_sub ε hε
      refine ⟨C_V + max 0 C_D + max 0 C_G, fun j => ?_⟩
      dsimp only [W]
      have h1 := norm2_add_le' (scaleVStar A d (orbitAt A d w j)) (D j - D_G j)
      have h2 : norm2 (D j - D_G j) ≤ norm2 (D j) + norm2 (D_G j) := by
        rw [sub_eq_add_neg]; refine (norm2_add_le' _ _).trans_eq ?_
        congr 1; have := norm2_smul' (-1 : ℝ) (D_G j); simpa using this
      have h3 := (hCD j).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_D) (Real.exp_nonneg _))
      have h4 := (hCG j).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_G) (Real.exp_nonneg _))
      have h5 := hCV j
      linarith only [h1, h2, h3, h4, h5])
  intro j
  refine ⟨hsum_f j, ?_⟩
  have hj := hW_eq j; dsimp only [W] at hj
  have hsub0 : D j - D_G j = 0 := by
    have := congrArg (fun x => x - scaleVStar A d (orbitAt A d w j)) hj
    simpa using this
  exact sub_eq_zero.mp hsub0

end SmallParameterStandardMap.Rigidity.R24
