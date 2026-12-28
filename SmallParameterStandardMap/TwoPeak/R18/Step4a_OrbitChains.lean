module

public import SmallParameterStandardMap.TwoPeak.R18.Step3_SL2Oseledets
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # `R18` Step 4a: Two-Sided Orbits, Unit-Vector Chains & Compact Matrix Squashing (`R04` L17, `R18` L31) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Matrix

/-- Normalized matrix action `u ↦ ‖A u‖⁻¹ • (A u)` on `ℝ × ℝ`. -/
noncomputable def sl2UnitStep (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (sl2Norm2 (sl2MatApp A u))⁻¹ • sl2MatApp A u

lemma sl2UnitStep_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    sl2UnitStep A (-u) = -sl2UnitStep A u := by
  have happ : sl2MatApp A (-u) = (-1 : ℝ) • sl2MatApp A u := by
    ext <;> dsimp only [sl2MatApp, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hnorm : sl2Norm2 (sl2MatApp A (-u)) = sl2Norm2 (sl2MatApp A u) := by
    rw [happ, sl2Norm2_smul]; norm_num
  dsimp only [sl2UnitStep]; rw [hnorm, happ]
  ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring

lemma sl2NormSq2_unitStep {A : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ × ℝ}
    (hA : A.det ^ 2 = 1) (hu : sl2NormSq2 u = 1) :
    sl2NormSq2 (sl2UnitStep A u) = 1 := by
  have hpos : 0 < sl2Norm2 (sl2MatApp A u) :=
    lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hA)))
      (sl2Norm2_matApp_ge_inv_of_unit hA hu)
  have hn : sl2Norm2 (sl2UnitStep A u) = 1 := by
    dsimp only [sl2UnitStep]
    rw [sl2Norm2_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  rw [← sl2Norm2_sq, hn, one_pow]

lemma sl2MatApp_eq_norm_smul_unitStep {A : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ × ℝ}
    (hA : A.det ^ 2 = 1) (hu : sl2NormSq2 u = 1) :
    sl2MatApp A u = sl2Norm2 (sl2MatApp A u) • sl2UnitStep A u := by
  have hpos : 0 < sl2Norm2 (sl2MatApp A u) :=
    lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hA)))
      (sl2Norm2_matApp_ge_inv_of_unit hA hu)
  dsimp only [sl2UnitStep]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

lemma sl2UnitStep_detInv_cancel {A : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ × ℝ}
    (hA : A.det ^ 2 = 1) (hu : sl2NormSq2 u = 1) :
    sl2UnitStep A (sl2UnitStep (sl2DetInv A) u) = u := by
  have hne : A.det ≠ 0 := fun h0 => by rw [h0] at hA; norm_num at hA
  have hAinv : (A⁻¹).det ^ 2 = 1 := by
    have h1 : (A * A⁻¹).det ^ 2 = 1 := by rw [(sl2Mat_mul_inv hne).1]; simp
    rwa [Matrix.det_mul, mul_pow, hA, one_mul] at h1
  rw [sl2DetInv_eq_inv hA]
  have hpos : 0 < sl2Norm2 (sl2MatApp A⁻¹ u) :=
    lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hAinv)))
      (sl2Norm2_matApp_ge_inv_of_unit hAinv hu)
  set w := sl2UnitStep A⁻¹ u
  have happ : sl2MatApp A w = (sl2Norm2 (sl2MatApp A⁻¹ u))⁻¹ • u := by
    dsimp only [w, sl2UnitStep]
    rw [sl2MatApp_smul, ← sl2MatApp_mul, (sl2Mat_mul_inv hne).1, sl2MatApp_one]
  change (sl2Norm2 (sl2MatApp A w))⁻¹ • sl2MatApp A w = u
  rw [happ, sl2Norm2_smul, abs_of_pos (inv_pos.mpr hpos),
    show sl2Norm2 u = 1 by simp [sl2Norm2, hu], mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

lemma measurable_sl2UnitStep_comp {X : Type*} [MeasurableSpace X]
    {A : X → Matrix (Fin 2) (Fin 2) ℝ} {v : X → ℝ × ℝ} (hA : Measurable A) (hv : Measurable v) :
    Measurable fun x => sl2UnitStep (A x) (v x) := by
  rw [measurable_matrix_iff] at hA
  have happ : Measurable fun x => sl2MatApp (A x) (v x) :=
    (((hA 0 0).mul hv.fst).add ((hA 0 1).mul hv.snd)).prodMk
      (((hA 1 0).mul hv.fst).add ((hA 1 1).mul hv.snd))
  have hnorm : Measurable fun x => sl2Norm2 (sl2MatApp (A x) (v x)) :=
    (by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable.comp happ
  exact (hnorm.inv.mul happ.fst).prodMk (hnorm.inv.mul happ.snd)

/-- Compact interval `[-1, 1]` and compact squashed matrix / unit-vector fibers. -/
abbrev I1 := Set.Icc (-1 : ℝ) 1
abbrev SquashedMat := Fin 2 → Fin 2 → I1
abbrev UnitBox := I1 × I1

instance : Nonempty I1 := ⟨⟨0, by norm_num, by norm_num⟩⟩

noncomputable def squashToI1 (z : ℝ) : I1 :=
  ⟨z / (1 + |z|), by
    have hpos : 0 < 1 + |z| := by positivity
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith [neg_abs_le z]
    · rw [div_le_iff₀ hpos]; linarith [le_abs_self z]⟩

lemma measurable_squashToI1 : Measurable squashToI1 := by
  have hc : Continuous fun z : ℝ => z / (1 + |z|) :=
    continuous_id.div (continuous_const.add continuous_abs) fun _ => by positivity
  exact (hc.subtype_mk _).measurable

lemma abs_squashToI1_lt_one (z : ℝ) : |(squashToI1 z : ℝ)| < 1 := by
  dsimp only [squashToI1]
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |z|), div_lt_one (by positivity)]; linarith

noncomputable def unsquashReal (y : ℝ) : ℝ := y / (1 - |y|)

lemma unsquashReal_squashToI1 (z : ℝ) : unsquashReal (squashToI1 z : ℝ) = z := by
  dsimp only [unsquashReal, squashToI1]
  have hpos : 0 < 1 + |z| := by positivity
  rw [abs_div, abs_of_pos hpos]
  have hden : 1 - |z| / (1 + |z|) = 1 / (1 + |z|) := by field_simp [hpos.ne']; ring
  rw [hden]; field_simp [hpos.ne']

lemma continuousAt_unsquashReal {y : ℝ} (hy : |y| < 1) : ContinuousAt unsquashReal y :=
  ContinuousAt.div continuousAt_id (continuousAt_const.sub continuous_abs.continuousAt) (by linarith)

noncomputable def squashMat (M : Matrix (Fin 2) (Fin 2) ℝ) : SquashedMat :=
  fun i j => squashToI1 (M i j)

lemma measurable_squashMat_comp {X : Type*} [MeasurableSpace X]
    {M : X → Matrix (Fin 2) (Fin 2) ℝ} (hM : Measurable M) :
    Measurable fun x => squashMat (M x) := by
  rw [measurable_matrix_iff] at hM
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    measurable_squashToI1.comp (hM i j)

def clampToI1 (z : ℝ) : I1 :=
  ⟨max (-1) (min 1 z), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clampToI1 : Continuous clampToI1 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

def clampBox (v : ℝ × ℝ) : UnitBox := (clampToI1 v.1, clampToI1 v.2)
def unboxVec (u : UnitBox) : ℝ × ℝ := ((u.1 : ℝ), (u.2 : ℝ))

lemma continuous_clampBox : Continuous clampBox :=
  (continuous_clampToI1.comp continuous_fst).prodMk (continuous_clampToI1.comp continuous_snd)

lemma continuous_unboxVec : Continuous unboxVec :=
  (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)

lemma unboxVec_clampBox_of_unit {v : ℝ × ℝ} (hv : sl2NormSq2 v = 1) :
    unboxVec (clampBox v) = v := by
  dsimp only [sl2NormSq2] at hv
  have hv1 : -1 ≤ v.1 ∧ v.1 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg v.2, sq_nonneg (v.1 + 1)],
     by nlinarith [sq_nonneg v.2, sq_nonneg (v.1 - 1)]⟩
  have hv2 : -1 ≤ v.2 ∧ v.2 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg v.1, sq_nonneg (v.2 + 1)],
     by nlinarith [sq_nonneg v.1, sq_nonneg (v.2 - 1)]⟩
  ext
  · dsimp only [unboxVec, clampBox, clampToI1]; rw [min_eq_right hv1.2, max_eq_right hv1.1]
  · dsimp only [unboxVec, clampBox, clampToI1]; rw [min_eq_right hv2.2, max_eq_right hv2.1]

lemma clampToI1_neg (z : ℝ) : (clampToI1 (-z) : ℝ) = -(clampToI1 z : ℝ) := by
  dsimp only [clampToI1]
  rcases le_total z (-1) with h1 | h1
  · have hm1 : min (1 : ℝ) (-z) = 1 := min_eq_left (by linarith)
    have hx1 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    have hm2 : min (1 : ℝ) z = z := min_eq_right (by linarith)
    have hx2 : max (-1 : ℝ) z = -1 := max_eq_left h1
    rw [hm1, hx1, hm2, hx2]; norm_num
  · rcases le_total z 1 with h2 | h2
    · have hm1 : min (1 : ℝ) (-z) = -z := min_eq_right (by linarith)
      have hx1 : max (-1 : ℝ) (-z) = -z := max_eq_right (by linarith)
      have hm2 : min (1 : ℝ) z = z := min_eq_right h2
      have hx2 : max (-1 : ℝ) z = z := max_eq_right h1
      rw [hm1, hx1, hm2, hx2]
    · have hm1 : min (1 : ℝ) (-z) = -z := min_eq_right (by linarith)
      have hx1 : max (-1 : ℝ) (-z) = -1 := max_eq_left (by linarith)
      have hm2 : min (1 : ℝ) z = 1 := min_eq_left h2
      have hx2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
      rw [hm1, hx1, hm2, hx2]

lemma isProb_unif_fin (m : ℕ) :
    IsProbabilityMeasure (((m + 1 : ℝ≥0∞))⁻¹ • (Measure.count : Measure (Fin (m + 1)))) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp) (by finiteness)

lemma isProb_unif_bool :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma integral_unif_fin {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∫ k, f k ∂(((m + 1 : ℝ≥0∞))⁻¹ • (Measure.count : Measure (Fin (m + 1))))) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (m + 1), f k := by
  have hinv : (((m + 1 : ℝ≥0∞))⁻¹).toReal = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv]; norm_cast
  have : Integrable f (Measure.count : Measure (Fin (m + 1))) := Integrable.of_finite
  rw [integral_smul_measure, smul_eq_mul, hinv, integral_fintype]
  · simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  · exact this

lemma integral_unif_bool (f : Bool → ℝ) :
    (∫ b, f b ∂((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))) =
      (2 : ℝ)⁻¹ * (f false + f true) := by
  have : Integrable f (Measure.count : Measure Bool) := Integrable.of_finite
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype]
  · simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fintype.sum_bool, add_comm (f true)]
  · exact this

namespace InvertibleSL2System

variable {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)

/-- Two-sided orbit `t ↦ orb x t` obtained from `T` (`t ≥ 0`) and `T_inv` (`t < 0`). -/
def orb (x : X) : ℤ → X
  | Int.ofNat n => S.T^[n] x
  | Int.negSucc n => S.T_inv^[n + 1] x

@[simp] lemma orb_zero (x : X) : S.orb x 0 = x := rfl

lemma measurable_orb (t : ℤ) : Measurable fun x => S.orb x t := by
  cases t with
  | ofNat n => exact S.measurable_T.iterate n
  | negSucc n => exact S.measurable_T_inv.iterate (n + 1)

lemma orb_mem_G₀ {x : X} (hx : x ∈ S.G₀) (t : ℤ) : S.orb x t ∈ S.G₀ := by
  cases t with
  | ofNat n => exact S.iter_T_mem_G₀ hx n
  | negSucc n => exact S.iter_T_inv_mem_G₀ hx (n + 1)

lemma orb_mem_oseledetsSet {x : X} (hx : x ∈ S.oseledetsSet) (t : ℤ) :
    S.orb x t ∈ S.oseledetsSet := by
  cases t with
  | ofNat n =>
    induction n with
    | zero => exact hx
    | succ _ ih => rw [orb, Function.iterate_succ_apply']; exact S.mapsTo_T_oseledetsSet ih
  | negSucc n =>
    dsimp only [orb]
    induction n with
    | zero => rw [Function.iterate_one]; exact S.mapsTo_T_inv_oseledetsSet hx
    | succ _ ih => rw [Function.iterate_succ_apply']; exact S.mapsTo_T_inv_oseledetsSet ih

lemma orb_add_one {x : X} (hx : x ∈ S.G₀) (t : ℤ) : S.orb x (t + 1) = S.T (S.orb x t) := by
  cases t with
  | ofNat n =>
    change S.T^[n + 1] x = S.T (S.T^[n] x); exact Function.iterate_succ_apply' S.T n x
  | negSucc n =>
    cases n with
    | zero =>
      change S.orb x 0 = S.T (S.T_inv^[1] x)
      rw [orb_zero, Function.iterate_one, S.right_inv x hx]
    | succ m =>
      change S.T_inv^[m + 1] x = S.T (S.T_inv^[m + 2] x)
      rw [Function.iterate_succ_apply' S.T_inv (m + 1) x,
        S.right_inv _ (S.iter_T_inv_mem_G₀ hx (m + 1))]

lemma orb_T {x : X} (hx : x ∈ S.G₀) (t : ℤ) : S.orb (S.T x) t = S.orb x (t + 1) := by
  cases t with
  | ofNat n =>
    change S.T^[n] (S.T x) = S.T^[n + 1] x; exact (Function.iterate_succ_apply S.T n x).symm
  | negSucc n =>
    cases n with
    | zero =>
      change S.T_inv^[1] (S.T x) = S.orb x 0
      rw [Function.iterate_one, orb_zero, S.left_inv x hx]
    | succ m =>
      change S.T_inv^[m + 2] (S.T x) = S.T_inv^[m + 1] x
      rw [Function.iterate_succ_apply S.T_inv (m + 1) (S.T x), S.left_inv x hx]

/-- Forward and backward unit-vector transport chains from date `t₀ : ℤ`. -/
noncomputable def fwdUnitChain (x : X) (t₀ : ℤ) (v₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => v₀
  | n + 1 => sl2UnitStep (S.M_clean (S.orb x (t₀ + (n : ℤ)))) (fwdUnitChain x t₀ v₀ n)

noncomputable def bwdUnitChain (x : X) (t₀ : ℤ) (v₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => v₀
  | n + 1 =>
    sl2UnitStep (sl2DetInv (S.M_clean (S.orb x (t₀ - ((n : ℤ) + 1))))) (bwdUnitChain x t₀ v₀ n)

noncomputable def twoSidedUnitChain (x : X) (t₀ : ℤ) (v₀ : ℝ × ℝ) (t : ℤ) : ℝ × ℝ :=
  if t₀ ≤ t then S.fwdUnitChain x t₀ v₀ (t - t₀).toNat
  else S.bwdUnitChain x t₀ v₀ (t₀ - t).toNat

lemma measurable_twoSidedUnitChain (t₀ : ℤ) {v₀ : X → ℝ × ℝ} (hv₀ : Measurable v₀) (t : ℤ) :
    Measurable fun x => S.twoSidedUnitChain x t₀ (v₀ x) t := by
  have hfwd : ∀ n, Measurable fun x => S.fwdUnitChain x t₀ (v₀ x) n := fun n => by
    induction n with
    | zero => exact hv₀
    | succ _ ih =>
      exact measurable_sl2UnitStep_comp (S.measurable_M_clean.comp (S.measurable_orb _)) ih
  have hbwd : ∀ n, Measurable fun x => S.bwdUnitChain x t₀ (v₀ x) n := fun n => by
    induction n with
    | zero => exact hv₀
    | succ _ ih =>
      exact measurable_sl2UnitStep_comp
        (measurable_sl2DetInv_comp (S.measurable_M_clean.comp (S.measurable_orb _))) ih
  dsimp only [twoSidedUnitChain]; split_ifs
  · exact hfwd _
  · exact hbwd _

lemma normSq2_twoSidedUnitChain (x : X) (t₀ : ℤ) {v₀ : ℝ × ℝ} (hv₀ : sl2NormSq2 v₀ = 1) (t : ℤ) :
    sl2NormSq2 (S.twoSidedUnitChain x t₀ v₀ t) = 1 := by
  have hfwd : ∀ n, sl2NormSq2 (S.fwdUnitChain x t₀ v₀ n) = 1 := fun n => by
    induction n with
    | zero => exact hv₀
    | succ _ ih => exact sl2NormSq2_unitStep (S.det_sq_M_clean _) ih
  have hbwd : ∀ n, sl2NormSq2 (S.bwdUnitChain x t₀ v₀ n) = 1 := fun n => by
    induction n with
    | zero => exact hv₀
    | succ n ih =>
      have hc := S.det_sq_M_clean (S.orb x (t₀ - ((n : ℤ) + 1)))
      have hne : (S.M_clean (S.orb x (t₀ - ((n : ℤ) + 1)))).det ≠ 0 :=
        fun h0 => by rw [h0] at hc; norm_num at hc
      have hd : (sl2DetInv (S.M_clean (S.orb x (t₀ - ((n : ℤ) + 1))))).det ^ 2 = 1 := by
        rw [sl2DetInv_eq_inv hc]
        have h1 : (S.M_clean (S.orb x (t₀ - ((n : ℤ) + 1))) *
            (S.M_clean (S.orb x (t₀ - ((n : ℤ) + 1))))⁻¹).det ^ 2 = 1 := by
          rw [(sl2Mat_mul_inv hne).1]; simp
        rwa [Matrix.det_mul, mul_pow, hc, one_mul] at h1
      exact sl2NormSq2_unitStep hd ih
  dsimp only [twoSidedUnitChain]; split_ifs
  · exact hfwd _
  · exact hbwd _

lemma twoSidedUnitChain_neg (x : X) (t₀ : ℤ) (v₀ : ℝ × ℝ) (t : ℤ) :
    S.twoSidedUnitChain x t₀ (-v₀) t = -S.twoSidedUnitChain x t₀ v₀ t := by
  have hfwd : ∀ n, S.fwdUnitChain x t₀ (-v₀) n = -S.fwdUnitChain x t₀ v₀ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => dsimp only [fwdUnitChain]; rw [ih, sl2UnitStep_neg]
  have hbwd : ∀ n, S.bwdUnitChain x t₀ (-v₀) n = -S.bwdUnitChain x t₀ v₀ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => dsimp only [bwdUnitChain]; rw [ih, sl2UnitStep_neg]
  dsimp only [twoSidedUnitChain]; split_ifs
  · exact hfwd _
  · exact hbwd _

lemma twoSidedUnitChain_step (x : X) (t₀ : ℤ) {v₀ : ℝ × ℝ} (hv₀ : sl2NormSq2 v₀ = 1) (t : ℤ) :
    S.twoSidedUnitChain x t₀ v₀ (t + 1) =
      sl2UnitStep (S.M_clean (S.orb x t)) (S.twoSidedUnitChain x t₀ v₀ t) := by
  dsimp only [twoSidedUnitChain]
  by_cases h1 : t₀ ≤ t
  · have h2 : t₀ ≤ t + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    set m := (t - t₀).toNat
    have hm : (t + 1 - t₀).toNat = m + 1 := by omega
    have htm : t₀ + (m : ℤ) = t := by omega
    rw [hm]; dsimp only [fwdUnitChain]; rw [htm]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t₀ ≤ t + 1
    · have ht_eq : t + 1 = t₀ := by omega
      simp only [h2, ↓reduceIte]
      rw [ht_eq, sub_self, Int.toNat_zero, show (t₀ - t).toNat = 1 by omega]
      dsimp only [fwdUnitChain, bwdUnitChain]
      rw [show t₀ - (((0 : ℕ) : ℤ) + 1) = t by omega,
        sl2UnitStep_detInv_cancel (S.det_sq_M_clean _) hv₀]
    · simp only [h2, ↓reduceIte]
      set m := (t₀ - (t + 1)).toNat
      have hm : (t₀ - t).toNat = m + 1 := by omega
      have htm : t₀ - ((m : ℤ) + 1) = t := by omega
      have hum : sl2NormSq2 (S.bwdUnitChain x t₀ v₀ m) = 1 := by
        have h := S.normSq2_twoSidedUnitChain x t₀ hv₀ (t + 1)
        dsimp only [twoSidedUnitChain] at h; simpa only [h2, ↓reduceIte] using h
      rw [hm]; dsimp only [bwdUnitChain]
      rw [htm, sl2UnitStep_detInv_cancel (S.det_sq_M_clean _) hum]

lemma twoSidedUnitChain_T {x : X} (hx : x ∈ S.G₀) (t₀ : ℤ) (v₀ : ℝ × ℝ) (t : ℤ) :
    S.twoSidedUnitChain (S.T x) (t₀ - 1) v₀ t = S.twoSidedUnitChain x t₀ v₀ (t + 1) := by
  have hfwd : ∀ n, S.fwdUnitChain (S.T x) (t₀ - 1) v₀ n = S.fwdUnitChain x t₀ v₀ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [fwdUnitChain]
      rw [ih, S.orb_T hx, show t₀ - 1 + (n : ℤ) + 1 = t₀ + (n : ℤ) by omega]
  have hbwd : ∀ n, S.bwdUnitChain (S.T x) (t₀ - 1) v₀ n = S.bwdUnitChain x t₀ v₀ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [bwdUnitChain]
      rw [ih, S.orb_T hx, show t₀ - 1 - ((n : ℤ) + 1) + 1 = t₀ - ((n : ℤ) + 1) by omega]
  dsimp only [twoSidedUnitChain]
  by_cases h : t₀ ≤ t + 1
  · have h' : t₀ - 1 ≤ t := by omega
    simp only [h', h, ↓reduceIte, hfwd, show t - (t₀ - 1) = t + 1 - t₀ by omega]
  · have h' : ¬ (t₀ - 1 ≤ t) := by omega
    simp only [h', h, ↓reduceIte, hbwd, show (t₀ - 1) - t = t₀ - (t + 1) by omega]

end InvertibleSL2System

end SmallParameterStandardMap.TwoPeak.R18
