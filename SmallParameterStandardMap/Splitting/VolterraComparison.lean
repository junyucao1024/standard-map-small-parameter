module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.Splitting.BernsteinTables
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Track 4 (`SmallParameterStandardMap/Splitting/VolterraComparison.lean`): Mod-3 Volterra Beta Comparison & Uniqueness (`R03`)

Formalizes the positive convolution comparison, Beta-polynomial super/subsolution bounds,
Neumann-series `Z` resolvent and formula `(A)`, degree-16 trilinear product integration
`0 < D_+ ≤ 0.991 D_-`, Volterra solution uniqueness, and deduction of
`DistinctLimitingStrengthsProp` from `SymmetricSplittingProp` (`R03`).
-/

set_option autoImplicit false

namespace SmallParameterStandardMap
namespace Splitting

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ## 1. Real Beta Integral, Pochhammer Moments, and `R03` Matrix Entries (`c`, `c'`) -/

/-- Rising factorial `(x)_n = ∏_{i=0}^{n-1} (x + i)` on `ℝ`. -/
def pochReal (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochReal x n * (x + (n : ℝ))

@[simp] private lemma beta_q_0 : beta_q 0 = 1 := rfl
@[simp] private lemma beta_q_1 : beta_q 1 = 5 / 3 := rfl
@[simp] private lemma beta_q_2 : beta_q 2 = 7 / 3 := rfl

@[simp] private lemma alpha_q_0 : alpha_q 0 = 2 := rfl
@[simp] private lemma alpha_q_1 : alpha_q 1 = 2 / 3 := rfl
@[simp] private lemma alpha_q_2 : alpha_q 2 = 4 / 3 := rfl

@[simp] private lemma cMat_q_00 : cMat_q 0 0 = 1 / 3 := rfl
@[simp] private lemma cMat_q_01 : cMat_q 0 1 = 1 := rfl
@[simp] private lemma cMat_q_02 : cMat_q 0 2 = 1 / 2 := rfl
@[simp] private lemma cMat_q_10 : cMat_q 1 0 = 3 / 20 := rfl
@[simp] private lemma cMat_q_11 : cMat_q 1 1 = 1 / 2 := rfl
@[simp] private lemma cMat_q_12 : cMat_q 1 2 = 2 / 9 := rfl
@[simp] private lemma cMat_q_20 : cMat_q 2 0 = 3 / 35 := rfl
@[simp] private lemma cMat_q_21 : cMat_q 2 1 = 4 / 9 := rfl
@[simp] private lemma cMat_q_22 : cMat_q 2 2 = 1 / 5 := rfl

@[simp] private lemma cpMat_q_00 : cpMat_q 0 0 = 2 / 3 := rfl
@[simp] private lemma cpMat_q_01 : cpMat_q 0 1 = 2 / 5 := rfl
@[simp] private lemma cpMat_q_02 : cpMat_q 0 2 = 2 / 7 := rfl
@[simp] private lemma cpMat_q_10 : cpMat_q 1 0 = 2 / 5 := rfl
@[simp] private lemma cpMat_q_11 : cpMat_q 1 1 = 1 / 7 := rfl
@[simp] private lemma cpMat_q_12 : cpMat_q 1 2 = 8 / 81 := rfl
@[simp] private lemma cpMat_q_20 : cpMat_q 2 0 = 2 / 7 := rfl
@[simp] private lemma cpMat_q_21 : cpMat_q 2 1 = 8 / 81 := rfl
@[simp] private lemma cpMat_q_22 : cpMat_q 2 2 = 4 / 55 := rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

private lemma le_of_norm_le {a b : ℝ} (h : ‖a‖ ≤ b) : a ≤ b :=
  (le_abs_self a).trans (by rwa [Real.norm_eq_abs] at h)

private lemma abs_le_of_norm_le {a b : ℝ} (h : ‖a‖ ≤ b) : |a| ≤ b := by
  rwa [Real.norm_eq_abs] at h

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

private lemma zmod3_sub_eq_mod (a b : Fin 3) :
    (a.val : ZMod 3) - (b.val : ZMod 3) = (((a.val + 3 - b.val) % 3 : ℕ) : ZMod 3) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod3_sum_eq_fin3 (f : ZMod 3 → ℝ) :
    (∑ jz : ZMod 3, f jz) = ∑ j : Fin 3, f (j.val : ZMod 3) := by
  refine Finset.sum_bij (fun (jz : ZMod 3) _ => (⟨jz.val, ZMod.val_lt jz⟩ : Fin 3))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    have hv : a₁.val = a₂.val := congrArg Fin.val h
    rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv]
  · intro b _
    refine ⟨(b.val : ZMod 3), Finset.mem_univ _, ?_⟩
    ext
    exact ZMod.val_natCast_of_lt b.isLt
  · intro a _
    dsimp
    rw [ZMod.natCast_zmod_val]

lemma poch_q_cast_eq (q : ℚ) (n : ℕ) :
    ((poch_q q n : ℚ) : ℝ) = pochReal (q : ℝ) n := by
  induction n with
  | zero => simp [poch_q, pochReal]
  | succ m ihm =>
    simp only [poch_q, pochReal, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, ihm]

lemma pochReal_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < pochReal x n := by
  induction n with
  | zero => simp [pochReal]
  | succ m ihm =>
    simp only [pochReal]
    have hpos : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)
    exact mul_pos ihm hpos

lemma Gamma_add_nat_eq_mul_pochReal {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + (n : ℝ)) = Real.Gamma x * pochReal x n := by
  induction n with
  | zero => simp [pochReal]
  | succ m ihm =>
    have hpos : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ihm, pochReal]
    ring

/-- Real Euler Beta integral on `Ioo (0 : ℝ) 1` derived from `Complex.betaIntegral_eq_Gamma_mul_div`. -/
lemma real_beta_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume ∧
      (∫ T in Ioo (0 : ℝ) 1, T ^ (u - 1) * (1 - T) ^ (v - 1)) =
        Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  let uc : ℂ := (u : ℂ)
  let vc : ℂ := (v : ℂ)
  have huc : 0 < uc.re := by simpa [uc] using hu
  have hvc : 0 < vc.re := by simpa [vc] using hv
  have hconv := Complex.betaIntegral_convergent (u := uc) (v := vc) huc hvc
  have hint_Ioc :
      IntegrableOn (fun T : ℝ => (T : ℂ) ^ (uc - 1) * (1 - (T : ℂ)) ^ (vc - 1))
        (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hconv
  have hint_Ioo :
      IntegrableOn (fun T : ℝ => (T : ℂ) ^ (uc - 1) * (1 - (T : ℂ)) ^ (vc - 1))
        (Ioo (0 : ℝ) 1) volume :=
    hint_Ioc.mono_set Ioo_subset_Ioc_self
  have hre_int :
      IntegrableOn
        (fun T : ℝ => Complex.reCLM ((T : ℂ) ^ (uc - 1) * (1 - (T : ℂ)) ^ (vc - 1)))
        (Ioo (0 : ℝ) 1) volume :=
    Complex.reCLM.integrable_comp hint_Ioo
  have hpw : ∀ T ∈ Ioo (0 : ℝ) 1,
      Complex.reCLM ((T : ℂ) ^ (uc - 1) * (1 - (T : ℂ)) ^ (vc - 1)) =
        T ^ (u - 1) * (1 - T) ^ (v - 1) := by
    intro T hT
    have hT0 : 0 ≤ T := hT.1.le
    have hT1 : 0 ≤ 1 - T := sub_nonneg.mpr hT.2.le
    have h1 : (T : ℂ) ^ (uc - 1) = ((T ^ (u - 1) : ℝ) : ℂ) := by
      dsimp [uc]
      rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hT0 (u - 1)]
    have h2 : (1 - (T : ℂ)) ^ (vc - 1) = (((1 - T) ^ (v - 1) : ℝ) : ℂ) := by
      dsimp [vc]
      rw [show (1 : ℂ) - (T : ℂ) = ((1 - T : ℝ) : ℂ) by push_cast; rfl,
        show (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hT1 (v - 1)]
    rw [h1, h2, ← Complex.ofReal_mul]
    rfl
  have hreal_int :
      IntegrableOn (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume :=
    hre_int.congr_fun hpw measurableSet_Ioo
  refine ⟨hreal_int, ?_⟩
  have hbeta := congrArg Complex.reCLM (Complex.betaIntegral_eq_Gamma_mul_div uc vc huc hvc)
  have hlhs :
      Complex.reCLM (Complex.betaIntegral uc vc) =
        ∫ T in Ioo (0 : ℝ) 1, T ^ (u - 1) * (1 - T) ^ (v - 1) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcomm := (Complex.reCLM.integral_comp_comm hint_Ioc).symm
    rw [hcomm]
    simp_rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpw
  have hrhs :
      Complex.reCLM (Complex.Gamma uc * Complex.Gamma vc / Complex.Gamma (uc + vc)) =
        Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    dsimp [uc, vc]
    rw [show (u : ℂ) + (v : ℂ) = ((u + v : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div]
    rfl
  linarith

/-- Normalized Beta expectation `E_{T ~ Beta(u, v)}[φ(T)]` on `Ioo (0 : ℝ) 1`. -/
noncomputable def betaExpect (u v : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (Real.Gamma (u + v) / (Real.Gamma u * Real.Gamma v)) *
    ∫ T in Ioo (0 : ℝ) 1, T ^ (u - 1) * (1 - T) ^ (v - 1) * φ T

lemma betaWeight_nonneg {u v T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    0 ≤ T ^ (u - 1) * (1 - T) ^ (v - 1) :=
  mul_nonneg (Real.rpow_nonneg hT.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hT.2.le) _)

lemma betaNorm_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < Real.Gamma (u + v) / (Real.Gamma u * Real.Gamma v) :=
  div_pos (Real.Gamma_pos_of_pos (add_pos hu hv))
    (mul_pos (Real.Gamma_pos_of_pos hu) (Real.Gamma_pos_of_pos hv))

lemma betaExpect_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    betaExpect u v (fun _ => 1) = 1 := by
  unfold betaExpect
  simp only [mul_one]
  rw [(real_beta_integral hu hv).2]
  have hGu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu).ne'
  have hGv : Real.Gamma v ≠ 0 := (Real.Gamma_pos_of_pos hv).ne'
  have hGuv : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hu hv)).ne'
  field_simp [hGu, hGv, hGuv]

lemma betaExpect_monomial {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m n : ℕ) :
    IntegrableOn
        (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) * (T ^ m * (1 - T) ^ n))
        (Ioo (0 : ℝ) 1) volume ∧
      betaExpect u v (fun T => T ^ m * (1 - T) ^ n) =
        pochReal u m * pochReal v n / pochReal (u + v) (m + n) := by
  have hum : 0 < u + (m : ℝ) := add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg m)
  have hvn : 0 < v + (n : ℝ) := add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg n)
  have hpw : ∀ T ∈ Ioo (0 : ℝ) 1,
      T ^ (u - 1) * (1 - T) ^ (v - 1) * (T ^ m * (1 - T) ^ n) =
        T ^ (u + (m : ℝ) - 1) * (1 - T) ^ (v + (n : ℝ) - 1) := by
    intro T hT
    have hT0 : 0 < T := hT.1
    have hT1 : 0 < 1 - T := sub_pos.mpr hT.2
    have h1 : T ^ (u - 1) * T ^ m = T ^ (u + (m : ℝ) - 1) := by
      rw [← Real.rpow_natCast T m, ← Real.rpow_add hT0]
      congr 1; ring
    have h2 : (1 - T) ^ (v - 1) * (1 - T) ^ n = (1 - T) ^ (v + (n : ℝ) - 1) := by
      rw [← Real.rpow_natCast (1 - T) n, ← Real.rpow_add hT1]
      congr 1; ring
    calc
      T ^ (u - 1) * (1 - T) ^ (v - 1) * (T ^ m * (1 - T) ^ n)
        = (T ^ (u - 1) * T ^ m) * ((1 - T) ^ (v - 1) * (1 - T) ^ n) := by ring
      _ = T ^ (u + (m : ℝ) - 1) * (1 - T) ^ (v + (n : ℝ) - 1) := by rw [h1, h2]
  have hbeta_mn := real_beta_integral hum hvn
  refine ⟨hbeta_mn.1.congr_fun (fun T hT => (hpw T hT).symm) measurableSet_Ioo, ?_⟩
  unfold betaExpect
  rw [setIntegral_congr_fun measurableSet_Ioo hpw, hbeta_mn.2]
  have huv_mn : u + (m : ℝ) + (v + (n : ℝ)) = (u + v) + ((m + n : ℕ) : ℝ) := by
    push_cast; ring
  rw [huv_mn, Gamma_add_nat_eq_mul_pochReal hu m, Gamma_add_nat_eq_mul_pochReal hv n,
    Gamma_add_nat_eq_mul_pochReal (add_pos hu hv) (m + n)]
  have hGu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu).ne'
  have hGv : Real.Gamma v ≠ 0 := (Real.Gamma_pos_of_pos hv).ne'
  have hGuv : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hu hv)).ne'
  have hpuv : pochReal (u + v) (m + n) ≠ 0 := (pochReal_pos (add_pos hu hv) (m + n)).ne'
  field_simp [hGu, hGv, hGuv, hpuv]

lemma betaExpect_integrable_of_bounded {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ (volume.restrict (Ioo (0 : ℝ) 1)))
    {B : ℝ} (hB : ∀ T ∈ Ioo (0 : ℝ) 1, |φ T| ≤ B) :
    IntegrableOn (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) * φ T) (Ioo (0 : ℝ) 1) volume := by
  have hw := (real_beta_integral hu hv).1
  refine (hw.mul_const B).mono' ?_ ?_
  · exact hw.aestronglyMeasurable.mul hmeas
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (betaWeight_nonneg hT)]
    exact mul_le_mul_of_nonneg_left (hB T hT) (betaWeight_nonneg hT)

lemma betaExpect_mono {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) * φ T) (Ioo (0 : ℝ) 1) volume)
    (hψ : IntegrableOn (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) * ψ T) (Ioo (0 : ℝ) 1) volume)
    (hle : ∀ T ∈ Ioo (0 : ℝ) 1, φ T ≤ ψ T) :
    betaExpect u v φ ≤ betaExpect u v ψ := by
  unfold betaExpect
  refine mul_le_mul_of_nonneg_left ?_ (betaNorm_pos hu hv).le
  exact setIntegral_mono_on hφ hψ measurableSet_Ioo fun T hT =>
    mul_le_mul_of_nonneg_left (hle T hT) (betaWeight_nonneg hT)

/-- Explicit contraction bound `E_{T ~ Beta(u, v)}[T^{4/3} + (1 - T)^{4/3}] ≤ 51 / 52` for all
`(u, v) = (β_j, α_k)` (`1 ≤ u ≤ 7/3`, `2/3 ≤ v ≤ 2`). -/
lemma betaExpect_four_thirds_le {u v : ℝ}
    (hu_lo : 1 ≤ u) (hu_hi : u ≤ 7 / 3) (hv_lo : 2 / 3 ≤ v) (hv_hi : v ≤ 2) :
    betaExpect u v (fun T => T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) ≤ 51 / 52 := by
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have hcubic : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ ((4 : ℝ) / 3) ≤ x - (1 / 3 : ℝ) * x * (1 - x) := by
    intro x hx
    let a : ℝ := x ^ ((1 : ℝ) / 3)
    have ha0 : 0 ≤ a := Real.rpow_nonneg hx.1.le _
    have ha1 : a ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by norm_num)
    have ha3 : a ^ (3 : ℕ) = x := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      norm_num
    have ha4 : x ^ ((4 : ℝ) / 3) = x * a := by
      dsimp [a]
      rw [← Real.rpow_one_add' hx.1.le (by norm_num)]
      norm_num
    rw [ha4, ← ha3]
    -- `a^3 * a ≤ a^3 - (1/3) * a^3 * (1 - a^3)` since `a^3 ≥ 0`, `1 - a ≥ 0`, and `1 + a + a^2 ≤ 3`:
    have hquad : 1 - a ^ (3 : ℕ) ≤ 3 * (1 - a) := by
      have hfac : 3 * (1 - a) - (1 - a ^ (3 : ℕ)) = (1 - a) ^ 2 * (a + 2) := by ring
      have hnn : 0 ≤ (1 - a) ^ 2 * (a + 2) := by positivity
      linarith
    have ha3_nonneg : 0 ≤ a ^ (3 : ℕ) := pow_nonneg ha0 3
    have hmul := mul_le_mul_of_nonneg_left hquad ha3_nonneg
    linarith
  have hpw : ∀ T ∈ Ioo (0 : ℝ) 1,
      T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3) ≤
        1 - (2 / 3 : ℝ) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ)) := by
    intro T hT
    have h1 := hcubic T hT
    have h2 := hcubic (1 - T) ⟨sub_pos.mpr hT.2, sub_lt_self 1 hT.1⟩
    simp only [sub_sub_cancel, pow_one] at h2 ⊢
    linarith
  have hint_lhs :
      IntegrableOn
        (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) *
          (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)))
        (Ioo (0 : ℝ) 1) volume := by
    refine betaExpect_integrable_of_bounded (B := 2) hu hv ?_ ?_
    · have hc : ContinuousOn (fun T : ℝ => T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))
          (Ioo (0 : ℝ) 1) :=
        (ContinuousOn.rpow_const continuousOn_id fun (T : ℝ) (hT : T ∈ Ioo 0 1) => Or.inl hT.1.ne').add
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun T hT => Or.inl (sub_pos.mpr hT.2).ne')
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · intro T hT
      have h0 : 0 ≤ T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3) :=
        add_nonneg (Real.rpow_nonneg hT.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hT.2.le) _)
      have hle2 : T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3) ≤ 2 := by
        have h1 : T ^ ((4 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hT.1.le hT.2.le (by norm_num)
        have h2 : (1 - T) ^ ((4 : ℝ) / 3) ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hT.2.le) (sub_le_self 1 hT.1.le) (by norm_num)
        linarith
      rw [abs_of_nonneg h0]
      exact hle2
  have h11 := betaExpect_monomial hu hv 1 1
  have hint_rhs :
      IntegrableOn
        (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) *
          (1 - (2 / 3 : ℝ) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ))))
        (Ioo (0 : ℝ) 1) volume := by
    have hsub : IntegrableOn
        (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) -
          (2 / 3 : ℝ) * (T ^ (u - 1) * (1 - T) ^ (v - 1) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ))))
        (Ioo (0 : ℝ) 1) volume :=
      (real_beta_integral hu hv).1.sub (h11.1.const_mul (2 / 3 : ℝ))
    exact hsub.congr_fun (fun T _ => by ring) measurableSet_Ioo
  have hmono := betaExpect_mono hu hv hint_lhs hint_rhs hpw
  have hrhs_val :
      betaExpect u v (fun T => 1 - (2 / 3 : ℝ) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ))) =
        1 - (2 / 3 : ℝ) * (u * v / ((u + v) * (u + v + 1))) := by
    unfold betaExpect
    have hfn :
        (fun T : ℝ => T ^ (u - 1) * (1 - T) ^ (v - 1) *
            (1 - (2 / 3 : ℝ) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ)))) =
          fun T : ℝ =>
            (T ^ (u - 1) * (1 - T) ^ (v - 1)) -
              (2 / 3 : ℝ) * (T ^ (u - 1) * (1 - T) ^ (v - 1) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ))) := by
      ext T; ring
    rw [hfn, integral_sub (real_beta_integral hu hv).1 (h11.1.const_mul _),
      integral_const_mul, mul_sub, ← mul_left_comm (2 / 3 : ℝ)]
    have hb1 : (Real.Gamma (u + v) / (Real.Gamma u * Real.Gamma v)) *
        (∫ T in Ioo (0 : ℝ) 1, T ^ (u - 1) * (1 - T) ^ (v - 1)) = 1 := by
      simpa [betaExpect] using betaExpect_one hu hv
    have hb11 : (Real.Gamma (u + v) / (Real.Gamma u * Real.Gamma v)) *
        (∫ T in Ioo (0 : ℝ) 1,
          T ^ (u - 1) * (1 - T) ^ (v - 1) * (T ^ (1 : ℕ) * (1 - T) ^ (1 : ℕ))) =
        u * v / ((u + v) * (u + v + 1)) := by
      have hm := h11.2
      unfold betaExpect at hm
      rw [hm]
      simp [pochReal]
    rw [hb1, hb11]
  rw [hrhs_val] at hmono
  refine hmono.trans ?_
  have hden_pos : 0 < (u + v) * (u + v + 1) := by positivity
  have hnum_ge : (2 / 3 : ℝ) ≤ u * v := by nlinarith
  have hden_le : (u + v) * (u + v + 1) ≤ (13 / 3 : ℝ) * (16 / 3 : ℝ) := by nlinarith
  have hfrac : (2 / 3 : ℝ) / ((13 / 3 : ℝ) * (16 / 3 : ℝ)) ≤ u * v / ((u + v) * (u + v + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  linarith

lemma beta_q_pos (j : Fin 3) : 0 < ((beta_q j : ℚ) : ℝ) := by
  fin_cases j <;> norm_num

lemma alpha_q_pos (j : Fin 3) : 0 < ((alpha_q j : ℚ) : ℝ) := by
  fin_cases j <;> norm_num

/-- Exact verification of the 9 `c` and 9 `c'` Beta matrix entries (`R03` L100–106):
`b_j b_k Γ(β_j) Γ(a_k) / (b_{(j+k) mod 3} Γ(β_j + a_k)) = C_{jk}`. -/
lemma r03_matrix_entry_eq (isAlpha : Bool) (j k : Fin 3) :
    let l : Fin 3 := ⟨(j.val + k.val) % 3, Nat.mod_lt _ (by decide)⟩
    let a_k : ℝ := if isAlpha then (alpha_q k : ℝ) else (beta_q k : ℝ)
    let C_jk : ℝ := if isAlpha then (cMat_q j k : ℝ) else (cpMat_q j k : ℝ)
    bVec_r03 j * bVec_r03 k * Real.Gamma (beta_q j : ℝ) * Real.Gamma a_k /
        (bVec_r03 l * Real.Gamma ((beta_q j : ℝ) + a_k)) =
      C_jk := by
  let μ : ℝ := (4 / 9 : ℝ) ^ ((1 : ℝ) / 3)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (by norm_num) _
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hμ3 : μ ^ (3 : ℕ) = 4 / 9 := by
    dsimp [μ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h163 : (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) = 3 * μ ^ (2 : ℕ) := by
    have hpow : (3 * μ ^ (2 : ℕ)) ^ (3 : ℕ) = 16 / 3 := by
      calc
        (3 * μ ^ (2 : ℕ)) ^ (3 : ℕ) = 27 * (μ ^ (3 : ℕ)) ^ (2 : ℕ) := by ring
        _ = 27 * (4 / 9 : ℝ) ^ (2 : ℕ) := by rw [hμ3]
        _ = 16 / 3 := by norm_num
    have hcube16 : ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 16 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
      (hcube16.trans hpow.symm)
  let G1 : ℝ := Real.Gamma (1 / 3)
  let G2 : ℝ := Real.Gamma (2 / 3)
  have hG1_ne : G1 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2_ne : G2 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  -- Express every `Γ(m / 3)` (`m ∈ 1..14`) explicitly in terms of `1`, `G1`, `G2`:
  have hG_1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
  have hG_2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, hG_1, mul_one]
  have hG_3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_2, mul_one]
  have hG_4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_3]; norm_num
  have hG_4_3 : Real.Gamma (4 / 3 : ℝ) = (1 / 3 : ℝ) * G1 := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG_5_3 : Real.Gamma (5 / 3 : ℝ) = (2 / 3 : ℝ) * G2 := by
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG_7_3 : Real.Gamma (7 / 3 : ℝ) = (4 / 9 : ℝ) * G1 := by
    rw [show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_4_3]; ring
  have hG_8_3 : Real.Gamma (8 / 3 : ℝ) = (10 / 9 : ℝ) * G2 := by
    rw [show (8 / 3 : ℝ) = 5 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_5_3]; ring
  have hG_10_3 : Real.Gamma (10 / 3 : ℝ) = (28 / 27 : ℝ) * G1 := by
    rw [show (10 / 3 : ℝ) = 7 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_7_3]; ring
  have hG_11_3 : Real.Gamma (11 / 3 : ℝ) = (80 / 27 : ℝ) * G2 := by
    rw [show (11 / 3 : ℝ) = 8 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_8_3]; ring
  have hG_13_3 : Real.Gamma (13 / 3 : ℝ) = (280 / 81 : ℝ) * G1 := by
    rw [show (13 / 3 : ℝ) = 10 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_10_3]; ring
  have hG_14_3 : Real.Gamma (14 / 3 : ℝ) = (880 / 81 : ℝ) * G2 := by
    rw [show (14 / 3 : ℝ) = 11 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG_11_3]; ring
  have hG_1_3 : Real.Gamma (1 / 3 : ℝ) = G1 := rfl
  have hG_2_3 : Real.Gamma (2 / 3 : ℝ) = G2 := rfl
  have hb0 : bVec_r03 0 = 2 / 3 := rfl
  have hb1 : bVec_r03 1 = μ / G2 := rfl
  have hb2 : bVec_r03 2 = 3 * μ ^ (2 : ℕ) / G1 := by
    change (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) / G1 = 3 * μ ^ (2 : ℕ) / G1
    rw [h163]
  have hfin_eq : ∀ x : Fin 3,
      bVec_r03 x = if x.val = 0 then 2 / 3 else if x.val = 1 then μ / G2 else 3 * μ ^ (2 : ℕ) / G1 :=
    fun x => by fin_cases x <;> [exact hb0; exact hb1; exact hb2]
  cases isAlpha <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    · dsimp only
      change bVec_r03 _ * bVec_r03 _ * _ * _ / (bVec_r03 _ * _) = _
      simp_rw [hfin_eq]
      simp only [beta_q_0, beta_q_1, beta_q_2, alpha_q_0, alpha_q_1, alpha_q_2,
        cMat_q_00, cMat_q_01, cMat_q_02, cMat_q_10, cMat_q_11, cMat_q_12,
        cMat_q_20, cMat_q_21, cMat_q_22,
        cpMat_q_00, cpMat_q_01, cpMat_q_02, cpMat_q_10, cpMat_q_11, cpMat_q_12,
        cpMat_q_20, cpMat_q_21, cpMat_q_22]
      dsimp
      push_cast
      norm_num [hG_1_3, hG_2_3, hG_1, hG_2, hG_3, hG_4, hG_4_3, hG_5_3, hG_7_3, hG_8_3,
        hG_10_3, hG_11_3, hG_13_3, hG_14_3]
      try (field_simp [hμ_ne, hG1_ne, hG2_ne])
      try rw [hμ3]
      try ring

/-! ## 2. Real Beta Operator `betaOpReal` and Agreement with `betaOp_eval` -/

/-- Real Beta integral operator `B_{a, C}(P, F)_l(y)` (`R03` L90–93). -/
noncomputable def betaOpReal (isAlpha : Bool) (P F : Fin 3 → ℝ → ℝ) (l : Fin 3) (y : ℝ) : ℝ :=
  let a_fn := if isAlpha then alpha_q else beta_q
  let C_fn := if isAlpha then cMat_q else cpMat_q
  ∑ j : Fin 3, ∑ k : Fin 3,
    if (j.val + k.val) % 3 = l.val then
      let djk := dShift isAlpha j k
      ((C_fn j k : ℚ) : ℝ) * (L_r03 * y) ^ djk *
        betaExpect (beta_q j : ℝ) (a_fn k : ℝ) (fun T => P j (y * T) * F k (y * (1 - T)))
    else 0

/-- On degree-4 rational polynomial families `P_q, F_q`, `betaOpReal` agrees identically with
`betaOp_eval` (`R03` L160–166). -/
lemma betaOpReal_eq_betaOp_eval (isAlpha : Bool) (P_q F_q : Fin 3 → ℕ → ℚ) (l : Fin 3) (y : ℝ) :
    betaOpReal isAlpha
        (fun j w => ∑ m ∈ Finset.range 5, ((P_q j m : ℚ) : ℝ) * w ^ m)
        (fun k w => ∑ n ∈ Finset.range 5, ((F_q k n : ℚ) : ℝ) * w ^ n) l y =
      betaOp_eval isAlpha P_q F_q l y := by
  let a_fn := if isAlpha then alpha_q else beta_q
  let C_fn := if isAlpha then cMat_q else cpMat_q
  have ha_pos : ∀ k : Fin 3, 0 < ((a_fn k : ℚ) : ℝ) := by
    intro k; cases isAlpha <;> [exact beta_q_pos k; exact alpha_q_pos k]
  unfold betaOp_eval betaOpCoeff_q
  simp_rw [qSum_cast_eq_finset_sum]
  -- Rewrite `∑ deg ∈ range 13, (∑ jv ∈ range 3, ∑ kv ∈ range 3, ...) * y ^ deg` by swapping sums:
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range _ 3]
  unfold betaOpReal
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range _ 3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hj_mod : (⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j := by
    ext; exact Nat.mod_eq_of_lt j.isLt
  have hk_mod : (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = k := by
    ext; exact Nat.mod_eq_of_lt k.isLt
  by_cases hmod : (j.val + k.val) % 3 = l.val
  · simp only [hmod, ↓reduceIte, hj_mod, hk_mod]
    let djk := dShift isAlpha j k
    have hdjk_le : djk ≤ 2 := by
      cases isAlpha <;> fin_cases j <;> fin_cases k <;> decide
    have hexpect :
        betaExpect (beta_q j : ℝ) (a_fn k : ℝ)
          (fun T =>
            (∑ m ∈ Finset.range 5, ((P_q j m : ℚ) : ℝ) * (y * T) ^ m) *
            (∑ n ∈ Finset.range 5, ((F_q k n : ℚ) : ℝ) * (y * (1 - T)) ^ n)) =
        ∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
          ((P_q j m : ℚ) : ℝ) * ((F_q k n : ℚ) : ℝ) * y ^ (m + n) *
            (pochReal (beta_q j : ℝ) m * pochReal (a_fn k : ℝ) n /
              pochReal ((beta_q j : ℝ) + (a_fn k : ℝ)) (m + n)) := by
      unfold betaExpect
      have hprod_fn :
          (fun T : ℝ =>
            T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((a_fn k : ℝ) - 1) *
              ((∑ m ∈ Finset.range 5, ((P_q j m : ℚ) : ℝ) * (y * T) ^ m) *
                (∑ n ∈ Finset.range 5, ((F_q k n : ℚ) : ℝ) * (y * (1 - T)) ^ n))) =
          fun T : ℝ =>
            ∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
              (((P_q j m : ℚ) : ℝ) * ((F_q k n : ℚ) : ℝ) * y ^ (m + n)) *
                (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((a_fn k : ℝ) - 1) *
                  (T ^ m * (1 - T) ^ n)) := by
        ext T
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_pow, mul_pow, pow_add]
        ring
      rw [hprod_fn, integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [integral_finsetSum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [integral_const_mul]
          have hm := (betaExpect_monomial (beta_q_pos j) (ha_pos k) m n).2
          unfold betaExpect at hm
          calc
            (Real.Gamma ((beta_q j : ℝ) + (a_fn k : ℝ)) /
                (Real.Gamma (beta_q j : ℝ) * Real.Gamma (a_fn k : ℝ))) *
              ((((P_q j m : ℚ) : ℝ) * ((F_q k n : ℚ) : ℝ) * y ^ (m + n)) *
                ∫ T in Ioo (0 : ℝ) 1,
                  T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((a_fn k : ℝ) - 1) *
                    (T ^ m * (1 - T) ^ n))
              = (((P_q j m : ℚ) : ℝ) * ((F_q k n : ℚ) : ℝ) * y ^ (m + n)) *
                  ((Real.Gamma ((beta_q j : ℝ) + (a_fn k : ℝ)) /
                      (Real.Gamma (beta_q j : ℝ) * Real.Gamma (a_fn k : ℝ))) *
                    ∫ T in Ioo (0 : ℝ) 1,
                      T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((a_fn k : ℝ) - 1) *
                        (T ^ m * (1 - T) ^ n)) := by ring
            _ = _ := by rw [hm]
        · intro n _
          exact ((betaExpect_monomial (beta_q_pos j) (ha_pos k) m n).1).const_mul _
      · intro m _
        exact integrable_finsetSum _ fun n _ =>
          ((betaExpect_monomial (beta_q_pos j) (ha_pos k) m n).1).const_mul _
    change ((C_fn j k : ℚ) : ℝ) * (L_r03 * y) ^ djk *
        betaExpect (beta_q j : ℝ) (a_fn k : ℝ) _ = _
    rw [hexpect, mul_pow, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    -- Swap `∑ deg ∈ range 13` on RHS inside `∑ m ∈ range 5, ∑ n ∈ range 5`:
    symm
    calc
      (∑ deg ∈ Finset.range 13,
          (((qSum 5 fun m => qSum 5 fun n =>
            if djk + m + n = deg then
              (if isAlpha then cMat_q else cpMat_q) j k * L_q ^ djk * P_q j m * F_q k n *
                poch_q (beta_q j) m * poch_q ((if isAlpha then alpha_q else beta_q) k) n /
                poch_q (beta_q j + (if isAlpha then alpha_q else beta_q) k) (m + n)
            else 0) : ℚ) : ℝ) * y ^ deg)
        = ∑ deg ∈ Finset.range 13, ∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
            ((if djk + m + n = deg then
              C_fn j k * L_q ^ djk * P_q j m * F_q k n *
                poch_q (beta_q j) m * poch_q (a_fn k) n /
                poch_q (beta_q j + a_fn k) (m + n)
            else 0 : ℚ) : ℝ) * y ^ deg := by
          refine Finset.sum_congr rfl fun deg _ => ?_
          rw [qSum_cast_eq_finset_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [qSum_cast_eq_finset_sum, Finset.sum_mul]
      _ = ∑ m ∈ Finset.range 5, ∑ deg ∈ Finset.range 13, ∑ n ∈ Finset.range 5, _ := Finset.sum_comm
      _ = ∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5, ∑ deg ∈ Finset.range 13, _ :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
          have hm5 : m < 5 := Finset.mem_range.mp hm
          have hn5 : n < 5 := Finset.mem_range.mp hn
          have hdeg_lt : djk + m + n < 13 := by omega
          rw [Finset.sum_eq_single (djk + m + n)]
          · simp only [↓reduceIte]
            have hL : L_r03 = (L_q : ℝ) := by unfold L_r03 L_q; norm_num
            push_cast
            rw [poch_q_cast_eq, poch_q_cast_eq, poch_q_cast_eq, Rat.cast_add, hL,
              show djk + m + n = djk + (m + n) by omega, pow_add y djk (m + n)]
            ring
          · intro deg _ hne
            simp [hne.symm]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hdeg_lt) hnot
  · simp only [hmod, ↓reduceIte, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

/-! ## 3. Normalization of a `VolterraSolution` and Exact Scaling Identities -/

/-- Upper `y`-cutoff `y_max = r / (2 L) ∈ (0, 1)` corresponding to `t = 1/2`. -/
noncomputable def yMax_r03 : ℝ := r_r03 / (2 * L_r03)

lemma yMax_r03_bounds : 0 < yMax_r03 ∧ yMax_r03 < 1 := by
  unfold yMax_r03
  have hr := r_r03_pos
  have hL : 0 < L_r03 := by unfold L_r03; norm_num
  have hLr := L_div_r_bounds.1
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  rw [lt_div_iff₀ hr] at hLr
  linarith

/-- Time `t(y) = (L / r) y` and inverse `y(t) = (r / L) t`. -/
noncomputable def tOfY (y : ℝ) : ℝ := (L_r03 / r_r03) * y
noncomputable def yOfT (t : ℝ) : ℝ := (r_r03 / L_r03) * t

lemma tOfY_yOfT (t : ℝ) : tOfY (yOfT t) = t := by
  unfold tOfY yOfT
  have hr : r_r03 ≠ 0 := r_r03_pos.ne'
  have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
  field_simp [hr, hL]

lemma yOfT_tOfY (y : ℝ) : yOfT (tOfY y) = y := by
  unfold tOfY yOfT
  have hr : r_r03 ≠ 0 := r_r03_pos.ne'
  have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
  field_simp [hr, hL]

lemma r_mul_tOfY (y : ℝ) : r_r03 * tOfY y = L_r03 * y := by
  unfold tOfY
  have hr : r_r03 ≠ 0 := r_r03_pos.ne'
  field_simp [hr]

lemma L_mul_yOfT (t : ℝ) : L_r03 * yOfT t = r_r03 * t := by
  unfold yOfT
  have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
  field_simp [hL]

lemma eps_mul_p_sub_t_nonneg (pos : Bool) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ ((eps_q pos : ℚ) : ℝ) * (((p_q pos : ℚ) : ℝ) * y - tOfY y) := by
  have hLr := L_div_r_bounds
  unfold tOfY
  cases pos <;> (unfold eps_q p_q; norm_num at hLr ⊢; nlinarith)

/-- Exact algebraic identity `r * A_j * t^{α_j - 1} = b_j * (r * t)^{α_j - 1}` for `t > 0`. -/
lemma r_mul_volterraCoeffA_eq (j : Fin 3) {t : ℝ} (ht : 0 < t) :
    r_r03 * (volterraCoeffA (j.val : ZMod 3) * t ^ (volterraAlpha (j.val : ZMod 3) - 1)) =
      bVec_r03 j * (r_r03 * t) ^ ((alpha_q j : ℝ) - 1) := by
  have hr : 0 < r_r03 := r_r03_pos
  have hω : 0 < ω := by unfold ω; positivity
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hω_eq : ω = Real.sqrt 3 * r_r03 := by
    unfold r_r03; field_simp [hs3.ne']
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
  · change r_r03 * (volterraCoeffA 0 * t ^ (volterraAlpha 0 - 1)) =
      bVec_r03 0 * (r_r03 * t) ^ ((alpha_q 0 : ℝ) - 1)
    have hvA : volterraCoeffA 0 = 2 / 3 := rfl
    have hva : volterraAlpha 0 = 2 := rfl
    have hb0 : bVec_r03 0 = 2 / 3 := rfl
    have ha0 : (alpha_q 0 : ℝ) = 2 := by norm_num
    rw [hvA, hva, hb0, ha0]
    norm_num
    ring
  · change r_r03 * (volterraCoeffA 1 * t ^ (volterraAlpha 1 - 1)) =
      bVec_r03 1 * (r_r03 * t) ^ ((alpha_q 1 : ℝ) - 1)
    have hvA : volterraCoeffA 1 =
        (4 : ℝ) ^ ((1 : ℝ) / 3) / (Real.Gamma (2 / 3) * ω ^ ((4 : ℝ) / 3)) := rfl
    have hva : volterraAlpha 1 = 2 / 3 := rfl
    have hb1 : bVec_r03 1 = (4 / 9 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) := rfl
    have ha1 : (alpha_q 1 : ℝ) = 2 / 3 := by norm_num
    rw [hvA, hva, hb1, ha1, Real.mul_rpow hr.le ht.le]
    have hω_pow : ω ^ ((4 : ℝ) / 3) = (9 : ℝ) ^ ((1 : ℝ) / 3) * r_r03 ^ ((4 : ℝ) / 3) := by
      rw [hω_eq, Real.mul_rpow hs3.le hr.le]
      congr 1
      have hs3_rpow : Real.sqrt 3 = (3 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 3
      rw [hs3_rpow, ← Real.rpow_mul (by norm_num),
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h49 : (4 / 9 : ℝ) ^ ((1 : ℝ) / 3) =
        (4 : ℝ) ^ ((1 : ℝ) / 3) / (9 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.div_rpow (by norm_num) (by norm_num) _
    have hr_combine : r_r03 / r_r03 ^ ((4 : ℝ) / 3) = r_r03 ^ ((2 / 3 : ℝ) - 1) := by
      nth_rw 1 [← Real.rpow_one r_r03]
      rw [← Real.rpow_sub hr]
      congr 1; norm_num
    rw [hω_pow, h49]
    have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h9 : (9 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hr43 : r_r03 ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    calc
      r_r03 * ((4 : ℝ) ^ ((1 : ℝ) / 3) /
          (Real.Gamma (2 / 3) * ((9 : ℝ) ^ ((1 : ℝ) / 3) * r_r03 ^ ((4 : ℝ) / 3))) *
          t ^ ((2 / 3 : ℝ) - 1))
        = ((4 : ℝ) ^ ((1 : ℝ) / 3) / (9 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3)) *
            ((r_r03 / r_r03 ^ ((4 : ℝ) / 3)) * t ^ ((2 / 3 : ℝ) - 1)) := by
          field_simp [hG2, h9, hr43]
      _ = _ := by rw [hr_combine]
  · change r_r03 * (volterraCoeffA 2 * t ^ (volterraAlpha 2 - 1)) =
      bVec_r03 2 * (r_r03 * t) ^ ((alpha_q 2 : ℝ) - 1)
    have hvA : volterraCoeffA 2 =
        (4 : ℝ) ^ ((2 : ℝ) / 3) / (Real.Gamma (1 / 3) * ω ^ ((2 : ℝ) / 3)) := rfl
    have hva : volterraAlpha 2 = 4 / 3 := rfl
    have hb2 : bVec_r03 2 = (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (1 / 3) := by
      simp [bVec_r03]
    have ha2 : (alpha_q 2 : ℝ) = 4 / 3 := by norm_num
    rw [hvA, hva, hb2, ha2, Real.mul_rpow hr.le ht.le]
    have hω_pow : ω ^ ((2 : ℝ) / 3) = (3 : ℝ) ^ ((1 : ℝ) / 3) * r_r03 ^ ((2 : ℝ) / 3) := by
      rw [hω_eq, Real.mul_rpow hs3.le hr.le]
      congr 1
      rw [Real.sqrt_eq_rpow 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h163 : (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) =
        (4 : ℝ) ^ ((2 : ℝ) / 3) / (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow (by norm_num) (by norm_num)]
      congr 1
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hr_combine : r_r03 / r_r03 ^ ((2 : ℝ) / 3) = r_r03 ^ ((4 / 3 : ℝ) - 1) := by
      nth_rw 1 [← Real.rpow_one r_r03]
      rw [← Real.rpow_sub hr]
      congr 1; norm_num
    rw [hω_pow, h163]
    have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hr23 : r_r03 ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    calc
      r_r03 * ((4 : ℝ) ^ ((2 : ℝ) / 3) /
          (Real.Gamma (1 / 3) * ((3 : ℝ) ^ ((1 : ℝ) / 3) * r_r03 ^ ((2 : ℝ) / 3))) *
          t ^ ((4 / 3 : ℝ) - 1))
        = ((4 : ℝ) ^ ((2 : ℝ) / 3) / (3 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (1 / 3)) *
            ((r_r03 / r_r03 ^ ((2 : ℝ) / 3)) * t ^ ((4 / 3 : ℝ) - 1)) := by
          field_simp [hG1, h3, hr23]
      _ = _ := by rw [hr_combine]

/-- Normalized solution `V_j(y)` on `[0, y_max]` (`V_j(0) = 1`, `r g_j(t) = b_j u^{α_j - 1} V_j(y)`). -/
noncomputable def solV {eps D : ℝ} (S : VolterraSolution eps D) (j : Fin 3) (y : ℝ) : ℝ :=
  if y ≤ 0 then 1
  else
    r_r03 * S.g (j.val : ZMod 3) (tOfY y) /
      (bVec_r03 j * (L_r03 * y) ^ ((alpha_q j : ℝ) - 1))

/-- Normalized kernel `P_j(y) = m_j(L y) V_j(y)` on `[0, y_max]`. -/
noncomputable def solP (pos : Bool) {eps D : ℝ} (S : VolterraSolution eps D)
    (j : Fin 3) (y : ℝ) : ℝ :=
  (invM pos j (L_r03 * y))⁻¹ * solV S j y

lemma solV_initial_diff {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin 3) {y : ℝ}, 0 < y → y ≤ yMax_r03 →
      |solV S j y - (1 - (if j = 2 then eps * L_r03 * y / 2 else 0))| ≤
        M * y ^ ((4 : ℝ) / 3) ∧
      |solV S j y - barV_eval pos j y| ≤ M * y ^ ((4 : ℝ) / 3) := by
  -- Extract initial constants `M_j` for `j = 0, 1, 2` from `S.initial_asymp`:
  obtain ⟨M0, hM0_nn, hM0⟩ := S.initial_asymp 0
  obtain ⟨M1, hM1_nn, hM1⟩ := S.initial_asymp 1
  obtain ⟨M2, hM2_nn, hM2⟩ := S.initial_asymp 2
  let M_base : ℝ := max M0 (max M1 M2)
  have hMb_nn : 0 ≤ M_base := le_max_of_le_left hM0_nn
  have hLr_pos : 0 < L_r03 / r_r03 := div_pos (by unfold L_r03; norm_num) r_r03_pos
  -- Quadratic tail of `barV_eval` on `y ∈ (0, 1]` is bounded by `10 * y^2 ≤ 10 * y^{4/3}`:
  let M : ℝ := M_base * (L_r03 / r_r03) ^ ((4 : ℝ) / 3) + 10
  refine ⟨M, by positivity, fun j {y} hy0 hymax => ?_⟩
  have hy1 : y ≤ 1 := hymax.trans yMax_r03_bounds.2.le
  have ht0 : 0 < tOfY y := mul_pos hLr_pos hy0
  have ht1 : tOfY y ≤ 1 := by
    have h12 : tOfY y ≤ 1 / 2 := by
      calc
        tOfY y ≤ tOfY yMax_r03 := mul_le_mul_of_nonneg_left hymax hLr_pos.le
        _ = 1 / 2 := by
          unfold tOfY yMax_r03
          have hr : r_r03 ≠ 0 := r_r03_pos.ne'
          have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
          field_simp [hr, hL]
    linarith
  have hsol_eq :
      solV S j y =
        S.g (j.val : ZMod 3) (tOfY y) /
          (volterraCoeffA (j.val : ZMod 3) * (tOfY y) ^ (volterraAlpha (j.val : ZMod 3) - 1)) := by
    unfold solV
    simp only [not_le.mpr hy0, ↓reduceIte, ← r_mul_tOfY y, ← r_mul_volterraCoeffA_eq j ht0]
    have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
    field_simp [hr_ne]
  have hlin_eq :
      (if (j.val : ZMod 3) = 2 then eps * ω * (tOfY y) / (2 * Real.sqrt 3) else 0) =
        (if j = 2 then eps * L_r03 * y / 2 else 0) := by
    have hj2 : ((j.val : ZMod 3) = 2) ↔ (j = 2) := by
      fin_cases j <;> decide
    by_cases h2 : j = 2
    · simp only [h2, ↓reduceIte]
      have hωt : ω * tOfY y / Real.sqrt 3 = L_r03 * y := by
        calc
          ω * tOfY y / Real.sqrt 3 = r_r03 * tOfY y := by unfold r_r03; ring
          _ = L_r03 * y := r_mul_tOfY y
      calc
        eps * ω * tOfY y / (2 * Real.sqrt 3) = eps * (ω * tOfY y / Real.sqrt 3) / 2 := by ring
        _ = eps * L_r03 * y / 2 := by rw [hωt]; ring
    · have hnz2 : (j.val : ZMod 3) ≠ 2 := fun hc => h2 (hj2.mp hc)
      simp only [hnz2, h2, ↓reduceIte]
  have hasymp_j :
      |solV S j y - (1 - (if j = 2 then eps * L_r03 * y / 2 else 0))| ≤
        M_base * (tOfY y) ^ ((4 : ℝ) / 3) := by
    rw [hsol_eq, ← hlin_eq]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
    · exact (hM0 (tOfY y) ht0 ht1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
    · exact (hM1 (tOfY y) ht0 ht1).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg ht0.le _))
    · exact (hM2 (tOfY y) ht0 ht1).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg ht0.le _))
  have ht_pow : (tOfY y) ^ ((4 : ℝ) / 3) =
      (L_r03 / r_r03) ^ ((4 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) := by
    unfold tOfY
    exact Real.mul_rpow hLr_pos.le hy0.le
  have h1 : |solV S j y - (1 - (if j = 2 then eps * L_r03 * y / 2 else 0))| ≤
      M_base * (L_r03 / r_r03) ^ ((4 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) := by
    rw [ht_pow, ← mul_assoc] at hasymp_j
    exact hasymp_j
  have hbar_tail :
      |(1 - (if j = 2 then eps * L_r03 * y / 2 else 0)) - barV_eval pos j y| ≤
        10 * y ^ ((4 : ℝ) / 3) := by
    have hy2_le : y ^ (2 : ℕ) ≤ y ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
    have hq_bound :
        |(1 - (if j = 2 then eps * L_r03 * y / 2 else 0)) - barV_eval pos j y| ≤
          10 * y ^ (2 : ℕ) := by
      rw [heps]
      have hq_cert : ∀ (p : Bool) (m : Fin 3),
          barV_q p m 0 = 1 ∧
          barV_q p m 1 = -(if m = 2 then eps_q p * L_q / 2 else 0) ∧
          (-3 : ℚ) ≤ barV_q p m 2 ∧ barV_q p m 2 ≤ 3 ∧
          (-3 : ℚ) ≤ barV_q p m 3 ∧ barV_q p m 3 ≤ 3 ∧
          (-3 : ℚ) ≤ barV_q p m 4 ∧ barV_q p m 4 ≤ 3 := by
        decide +kernel
      have hc := hq_cert pos j
      have h0 : ((barV_q pos j 0 : ℚ) : ℝ) = 1 := by exact_mod_cast hc.1
      have h1 : ((barV_q pos j 1 : ℚ) : ℝ) =
          -(if j = 2 then (eps_q pos : ℝ) * L_r03 / 2 else 0) := by
        have h1q := congrArg (Rat.cast : ℚ → ℝ) hc.2.1
        have hL : ((L_q : ℚ) : ℝ) = L_r03 := by unfold L_q L_r03; norm_num
        push_cast at h1q
        split_ifs at h1q ⊢ <;> simpa [hL] using h1q
      have h2_abs : |((barV_q pos j 2 : ℚ) : ℝ)| ≤ 3 :=
        abs_le.mpr ⟨by exact_mod_cast hc.2.2.1, by exact_mod_cast hc.2.2.2.1⟩
      have h3_abs : |((barV_q pos j 3 : ℚ) : ℝ)| ≤ 3 :=
        abs_le.mpr ⟨by exact_mod_cast hc.2.2.2.2.1, by exact_mod_cast hc.2.2.2.2.2.1⟩
      have h4_abs : |((barV_q pos j 4 : ℚ) : ℝ)| ≤ 3 :=
        abs_le.mpr ⟨by exact_mod_cast hc.2.2.2.2.2.2.1, by exact_mod_cast hc.2.2.2.2.2.2.2⟩
      have hy_p3 : y ^ 3 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by omega)
      have hy_p4 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by omega)
      have hexp :
          (1 - (if j = 2 then ((eps_q pos : ℚ) : ℝ) * L_r03 * y / 2 else 0)) -
              barV_eval pos j y =
            -(((barV_q pos j 2 : ℚ) : ℝ) * y ^ 2 +
              ((barV_q pos j 3 : ℚ) : ℝ) * y ^ 3 +
              ((barV_q pos j 4 : ℚ) : ℝ) * y ^ 4) := by
        unfold barV_eval
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [h0, h1]
        split_ifs <;> ring
      rw [hexp, abs_neg]
      calc
        |((barV_q pos j 2 : ℚ) : ℝ) * y ^ 2 + ((barV_q pos j 3 : ℚ) : ℝ) * y ^ 3 +
            ((barV_q pos j 4 : ℚ) : ℝ) * y ^ 4|
          ≤ |((barV_q pos j 2 : ℚ) : ℝ) * y ^ 2 + ((barV_q pos j 3 : ℚ) : ℝ) * y ^ 3| +
              |((barV_q pos j 4 : ℚ) : ℝ) * y ^ 4| := abs_add_le _ _
        _ ≤ |((barV_q pos j 2 : ℚ) : ℝ) * y ^ 2| + |((barV_q pos j 3 : ℚ) : ℝ) * y ^ 3| +
              |((barV_q pos j 4 : ℚ) : ℝ) * y ^ 4| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ 3 * y ^ 2 + 3 * y ^ 3 + 3 * y ^ 4 := by
            simp only [abs_mul, abs_of_pos (pow_pos hy0 _)]
            exact add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right h2_abs (by positivity))
              (mul_le_mul_of_nonneg_right h3_abs (by positivity)))
              (mul_le_mul_of_nonneg_right h4_abs (by positivity))
        _ ≤ 10 * y ^ 2 := by nlinarith [sq_nonneg y]
    exact hq_bound.trans (mul_le_mul_of_nonneg_left hy2_le (by norm_num))
  refine ⟨h1.trans ?_, ?_⟩
  · dsimp [M]
    nlinarith [Real.rpow_nonneg hy0.le ((4 : ℝ) / 3)]
  · calc
      |solV S j y - barV_eval pos j y|
        ≤ |solV S j y - (1 - (if j = 2 then eps * L_r03 * y / 2 else 0))| +
            |(1 - (if j = 2 then eps * L_r03 * y / 2 else 0)) - barV_eval pos j y| :=
          abs_sub_le _ _ _
      _ ≤ M_base * (L_r03 / r_r03) ^ ((4 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) +
            10 * y ^ ((4 : ℝ) / 3) := add_le_add h1 hbar_tail
      _ = M * y ^ ((4 : ℝ) / 3) := by dsimp [M]; ring

lemma continuousOn_solV {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (j : Fin 3) :
    ContinuousOn (solV S j) (Icc 0 yMax_r03) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    rw [ContinuousWithinAt]
    obtain ⟨M, _, hM⟩ := solV_initial_diff pos heps S
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hsol0 : solV S j 0 = 1 := by simp [solV]
    rw [hsol0]
    -- Choose `δ > 0` small enough that `(L_r03 * δ) / 2 + M * δ^{4/3} < ε`:
    let C1 : ℝ := L_r03 / 2 + M + 1
    have hC1_pos : 0 < C1 := by unfold C1 L_r03; linarith [‹0 ≤ M›]
    let δ : ℝ := min yMax_r03 (min 1 (ε / (2 * C1)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact lt_min yMax_r03_bounds.1 (lt_min zero_lt_one (div_pos hε (by positivity)))
    refine ⟨δ, hδ_pos, fun w hw hdist => ?_⟩
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · simpa [solV] using hε
    · rw [Real.dist_eq, sub_zero, abs_of_pos hw_pos] at hdist
      have hw_max : w ≤ yMax_r03 := hdist.le.trans (min_le_left _ _)
      have hw_le1 : w ≤ 1 := hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hw_eps : w < ε / (2 * C1) :=
        lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
      have hd1 := (hM j hw_pos hw_max).1
      have hw43_le : w ^ ((4 : ℝ) / 3) ≤ w := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
      have hlin_le : |(if j = 2 then eps * L_r03 * w / 2 else 0)| ≤ (L_r03 / 2) * w := by
        split_ifs
        · have he1 : |eps| = 1 := by rw [heps]; cases pos <;> (unfold eps_q; norm_num)
          rw [abs_div, abs_mul, abs_mul, he1, one_mul,
            abs_of_pos (by unfold L_r03; norm_num), abs_of_pos hw_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · rw [abs_zero]
          unfold L_r03; positivity
      rw [Real.dist_eq]
      calc
        |solV S j w - 1|
          ≤ |solV S j w - (1 - (if j = 2 then eps * L_r03 * w / 2 else 0))| +
              |(1 - (if j = 2 then eps * L_r03 * w / 2 else 0)) - 1| := abs_sub_le _ _ _
        _ ≤ M * w ^ ((4 : ℝ) / 3) + (L_r03 / 2) * w := by
            refine add_le_add hd1 ?_
            simpa using hlin_le
        _ ≤ M * w + (L_r03 / 2) * w :=
            add_le_add_left (mul_le_mul_of_nonneg_left hw43_le ‹0 ≤ M›) _
        _ ≤ C1 * w := by dsimp [C1]; linarith
        _ < C1 * (ε / (2 * C1)) := mul_lt_mul_of_pos_left hw_eps hC1_pos
        _ = ε / 2 := by field_simp [hC1_pos.ne']
        _ < ε := half_lt_self hε
  · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hLr_pos : 0 < L_r03 / r_r03 := div_pos (by unfold L_r03; norm_num) r_r03_pos
    -- On `Ioc 0 yMax_r03`, `solV S j` agrees with the quotient of continuous functions:
    have hcont_g : ContinuousWithinAt (fun w : ℝ => S.g (j.val : ZMod 3) (tOfY w))
        (Ioc 0 yMax_r03) y := by
      have ht_mem : tOfY y ∈ Ioc (0 : ℝ) 1 := by
        refine ⟨mul_pos hLr_pos hy_pos, ?_⟩
        have h12 : tOfY y ≤ 1 / 2 := by
          calc
            tOfY y ≤ tOfY yMax_r03 := mul_le_mul_of_nonneg_left hy.2 hLr_pos.le
            _ = 1 / 2 := by
              unfold tOfY yMax_r03
              have hr : r_r03 ≠ 0 := r_r03_pos.ne'
              have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
              field_simp [hr, hL]
        linarith
      have hmaps : MapsTo tOfY (Ioc 0 yMax_r03) (Ioc (0 : ℝ) 1) := by
        intro w hw
        refine ⟨mul_pos hLr_pos hw.1, ?_⟩
        have h12 : tOfY w ≤ 1 / 2 := by
          calc
            tOfY w ≤ tOfY yMax_r03 := mul_le_mul_of_nonneg_left hw.2 hLr_pos.le
            _ = 1 / 2 := by
              unfold tOfY yMax_r03
              have hr : r_r03 ≠ 0 := r_r03_pos.ne'
              have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
              field_simp [hr, hL]
        linarith
      exact (S.cont (j.val : ZMod 3) (tOfY y) ht_mem).comp
        ((continuous_const.mul continuous_id).continuousWithinAt) hmaps
    have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
    have hcont_den :
        ContinuousWithinAt (fun w : ℝ => bVec_r03 j * (L_r03 * w) ^ ((alpha_q j : ℝ) - 1))
          (Ioc 0 yMax_r03) y :=
      continuousWithinAt_const.mul
        (((continuous_const.mul continuous_id).continuousWithinAt).rpow_const
          (Or.inl (mul_pos hL_pos hy_pos).ne'))
    have hden_ne : bVec_r03 j * (L_r03 * y) ^ ((alpha_q j : ℝ) - 1) ≠ 0 :=
      (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos (mul_pos hL_pos hy_pos) _)).ne'
    have hquot :
        ContinuousWithinAt
          (fun w : ℝ =>
            r_r03 * S.g (j.val : ZMod 3) (tOfY w) /
              (bVec_r03 j * (L_r03 * w) ^ ((alpha_q j : ℝ) - 1)))
          (Ioc 0 yMax_r03) y :=
      (continuousWithinAt_const.mul hcont_g).div hcont_den hden_ne
    have hnhds : Ioc 0 yMax_r03 ∈ 𝓝[Icc 0 yMax_r03] y := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi 0, isOpen_Ioi, hy_pos, fun w hw => ⟨hw.1, hw.2.2⟩⟩
    have hquot_Icc :
        ContinuousWithinAt
          (fun w : ℝ =>
            r_r03 * S.g (j.val : ZMod 3) (tOfY w) /
              (bVec_r03 j * (L_r03 * w) ^ ((alpha_q j : ℝ) - 1)))
          (Icc 0 yMax_r03) y :=
      continuousWithinAt_inter' hnhds |>.mp
        (hquot.mono (by intro w hw; exact hw.2))
    refine hquot_Icc.congr_of_eventuallyEq ?_ (by simp [solV, not_le.mpr hy_pos])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy_pos)] with w (hw_pos : 0 < w)
    simp [solV, not_le.mpr hw_pos]

/-- Exact trigonometric & scaling relation between `volterraKernel eps S.g` and `invM` / `solP`
on `t ∈ (0, 1/2]` (`R03` L80–87). -/
lemma volterraKernel_eq_bVec_mul_solP {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (j : Fin 3) {t : ℝ} (ht0 : 0 < t) (ht12 : t ≤ 1 / 2) :
    volterraKernel eps S.g (j.val : ZMod 3) t =
      bVec_r03 j * (r_r03 * t) ^ ((beta_q j : ℝ) - 1) * solP pos S j (yOfT t) := by
  have hy0 : 0 < yOfT t := by
    unfold yOfT; exact mul_pos (div_pos r_r03_pos (by unfold L_r03; norm_num)) ht0
  have hy_le1 : yOfT t ≤ 1 := by
    have h : yOfT t ≤ yMax_r03 := by
      unfold yOfT yMax_r03
      have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos (by unfold L_r03; norm_num)).le
      have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left ht12 hpos
    exact h.trans yMax_r03_bounds.2.le
  let u : ℝ := r_r03 * t
  have hu_pos : 0 < u := mul_pos r_r03_pos ht0
  have hu_eq : L_r03 * yOfT t = u := L_mul_yOfT t
  have ht_eq : tOfY (yOfT t) = t := tOfY_yOfT t
  have hωt : ω * t = Real.sqrt 3 * u := by
    dsimp [u]; unfold r_r03
    have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs3]
  have hω2t : ω ^ 2 * t = 3 * r_r03 * u := by
    calc
      ω ^ 2 * t = ω * (ω * t) := by ring
      _ = (Real.sqrt 3 * r_r03) * (Real.sqrt 3 * u) := by
          rw [hωt]; unfold r_r03
          have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          congr 1; field_simp [hs3]
      _ = (Real.sqrt 3 * Real.sqrt 3) * r_r03 * u := by ring
      _ = 3 * r_r03 * u := by rw [Real.mul_self_sqrt (by norm_num)]
  have hinv_pos : 0 < invM pos j u := by
    rw [← hu_eq]; exact invM_pos pos j ⟨hy0.le, hy_le1⟩
  have hrg : r_r03 * S.g (j.val : ZMod 3) t =
      bVec_r03 j * u ^ ((alpha_q j : ℝ) - 1) * solV S j (yOfT t) := by
    unfold solV
    simp only [not_le.mpr hy0, ↓reduceIte, ht_eq, hu_eq]
    have hden_ne : bVec_r03 j * u ^ ((alpha_q j : ℝ) - 1) ≠ 0 :=
      (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos hu_pos _)).ne'
    exact (mul_div_cancel₀ _ hden_ne).symm
  -- Double-angle identity `4 sin²(φ / 2) = 2 (1 - cos φ)`:
  have hsin_sq : ∀ φ : ℝ, 4 * Real.sin (φ / 2) ^ 2 = 2 * (1 - Real.cos φ) := by
    intro φ
    have hc := Real.cos_two_mul (φ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc
    have hpy := Real.sin_sq_add_cos_sq (φ / 2)
    linarith
  unfold volterraKernel solP
  have hmem_t : 0 < t ∧ t ≤ 1 / 2 := ⟨ht0, ht12⟩
  simp only [hmem_t, hu_eq]
  rcases fin3_cases j with rfl | rfl | rfl
  · change (ω ^ 2 * t) / (4 * Real.sin ((ω * t + eps * ((0 : ZMod 3).val : ℝ) * ω) / 2) ^ 2) *
        S.g 0 t = bVec_r03 0 * u ^ ((beta_q 0 : ℝ) - 1) * ((invM pos 0 u)⁻¹ * solV S 0 (yOfT t))
    have hval0 : ((0 : ZMod 3).val : ℝ) = 0 := by
      have : (0 : ZMod 3).val = 0 := by decide
      simp [this]
    rw [hval0, mul_zero, zero_mul, add_zero, hsin_sq, hωt, hω2t]
    have hinv0 : invM pos 0 u = 2 * (1 - Real.cos (Real.sqrt 3 * u)) / (3 * u ^ 2) := by
      simp [invM, hu_pos.ne']
    have hden0_ne : 2 * (1 - Real.cos (Real.sqrt 3 * u)) ≠ 0 := by
      intro hzero
      rw [hzero, zero_div] at hinv0
      linarith
    have ha0 : (alpha_q 0 : ℝ) - 1 = 1 := by norm_num
    have hb0 : (beta_q 0 : ℝ) - 1 = 0 := by norm_num
    rw [hb0, Real.rpow_zero, mul_one, hinv0]
    rw [ha0, Real.rpow_one] at hrg
    have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
    have hSg : S.g 0 t = bVec_r03 0 * u * solV S 0 (yOfT t) / r_r03 := by
      rw [eq_div_iff hr_ne, mul_comm _ r_r03]; exact hrg
    rw [hSg]
    field_simp [hden0_ne, hr_ne, hu_pos.ne']
  · change (ω ^ 2 * t) / (4 * Real.sin ((ω * t + eps * ((1 : ZMod 3).val : ℝ) * ω) / 2) ^ 2) *
        S.g 1 t = bVec_r03 1 * u ^ ((beta_q 1 : ℝ) - 1) * ((invM pos 1 u)⁻¹ * solV S 1 (yOfT t))
    have hval1 : ((1 : ZMod 3).val : ℝ) = 1 := by
      have : (1 : ZMod 3).val = 1 := by decide
      simp [this]
    rw [hval1, mul_one, hsin_sq, hωt, hω2t]
    have hcos_shift :
        2 * (1 - Real.cos (Real.sqrt 3 * u + eps * ω)) = 3 * invM pos 1 u := by
      rw [Real.cos_add, heps]
      have hcos_ω : Real.cos ω = -1 / 2 := by
        unfold ω
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
        ring
      have hsin_ω : Real.sin ω = Real.sqrt 3 / 2 := by
        unfold ω
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      cases pos <;>
        · unfold invM eps_q
          dsimp
          push_cast
          simp only [one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg, hcos_ω, hsin_ω]
          ring
    rw [hcos_shift]
    have ha1 : (alpha_q 1 : ℝ) - 1 = -1 / 3 := by norm_num
    have hb1 : (beta_q 1 : ℝ) - 1 = 2 / 3 := by norm_num
    rw [hb1]
    rw [ha1] at hrg
    have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
    have hSg : S.g 1 t = bVec_r03 1 * u ^ (-1 / 3 : ℝ) * solV S 1 (yOfT t) / r_r03 := by
      rw [eq_div_iff hr_ne, mul_comm _ r_r03]; exact hrg
    have hu_pow : u * u ^ (-1 / 3 : ℝ) = u ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hu_pos.le (by norm_num)]
      congr 1; norm_num
    rw [hSg]
    calc
      3 * r_r03 * u / (3 * invM pos 1 u) *
          (bVec_r03 1 * u ^ (-1 / 3 : ℝ) * solV S 1 (yOfT t) / r_r03)
        = bVec_r03 1 * (u * u ^ (-1 / 3 : ℝ)) * ((invM pos 1 u)⁻¹ * solV S 1 (yOfT t)) := by
          field_simp [hinv_pos.ne', hr_ne]
      _ = _ := by rw [hu_pow]
  · change (ω ^ 2 * t) / (4 * Real.sin ((ω * t + eps * ((2 : ZMod 3).val : ℝ) * ω) / 2) ^ 2) *
        S.g 2 t = bVec_r03 2 * u ^ ((beta_q 2 : ℝ) - 1) * ((invM pos 2 u)⁻¹ * solV S 2 (yOfT t))
    have hval2 : ((2 : ZMod 3).val : ℝ) = 2 := by
      have : (2 : ZMod 3).val = 2 := by decide
      simp [this]
    rw [hval2, hsin_sq, hωt, hω2t]
    have hcos_shift :
        2 * (1 - Real.cos (Real.sqrt 3 * u + eps * 2 * ω)) = 3 * invM pos 2 u := by
      rw [Real.cos_add, heps]
      have hcos_2ω : Real.cos (2 * ω) = -1 / 2 := by
        unfold ω
        rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three]
        ring
      have hsin_2ω : Real.sin (2 * ω) = -(Real.sqrt 3 / 2) := by
        unfold ω
        rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_three]
      cases pos <;>
        · unfold invM eps_q
          dsimp
          push_cast
          simp only [one_mul, neg_mul, Real.cos_neg, Real.sin_neg, hcos_2ω, hsin_2ω]
          ring
    rw [hcos_shift]
    have ha2 : (alpha_q 2 : ℝ) - 1 = 1 / 3 := by norm_num
    have hb2 : (beta_q 2 : ℝ) - 1 = 4 / 3 := by norm_num
    rw [hb2]
    rw [ha2] at hrg
    have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
    have hSg : S.g 2 t = bVec_r03 2 * u ^ (1 / 3 : ℝ) * solV S 2 (yOfT t) / r_r03 := by
      rw [eq_div_iff hr_ne, mul_comm _ r_r03]; exact hrg
    have hu_pow : u * u ^ (1 / 3 : ℝ) = u ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hu_pos.le (by norm_num)]
      congr 1; norm_num
    rw [hSg]
    calc
      3 * r_r03 * u / (3 * invM pos 2 u) *
          (bVec_r03 2 * u ^ (1 / 3 : ℝ) * solV S 2 (yOfT t) / r_r03)
        = bVec_r03 2 * (u * u ^ (1 / 3 : ℝ)) * ((invM pos 2 u)⁻¹ * solV S 2 (yOfT t)) := by
          field_simp [hinv_pos.ne', hr_ne]
      _ = _ := by rw [hu_pow]

lemma continuousOn_invM (pos : Bool) (j : Fin 3) :
    ContinuousOn (fun y : ℝ => invM pos j (L_r03 * y)) (Icc (0 : ℝ) 1) := by
  by_cases hj0 : j.val = 0
  · -- On `[0, 1]`, `invM pos 0 (L_r03 * y)` is the uniform limit of Taylor polynomials, or use
    -- `invM_sub_dPoly_le` at `y = 0` + quotient continuity on `(0, 1]`!
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      have hd_cont : ContinuousAt (dPoly_eval pos j) 0 := by
        unfold dPoly_eval
        exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)).continuousAt
      have hd0 : dPoly_eval pos j 0 = 1 := by
        have h := invM_sub_dPoly_le pos j ⟨le_rfl, zero_le_one⟩
        have hi0 : invM pos j (L_r03 * 0) = 1 := by simp [invM, hj0]
        rw [hi0] at h
        have h0 : |1 - dPoly_eval pos j 0| ≤ 0 := by simpa using h
        linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
      have hi0 : invM pos j (L_r03 * 0) = 1 := by simp [invM, hj0]
      rw [hi0]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hd_close⟩ := Metric.continuousAt_iff.mp hd_cont (ε / 2) (half_pos hε)
      let δ := min 1 (min δ₁ (Real.sqrt (ε / 2)))
      have hδ_pos : 0 < δ :=
        lt_min zero_lt_one (lt_min hδ₁ (Real.sqrt_pos.mpr (half_pos hε)))
      refine ⟨δ, hδ_pos, fun w hw hdist => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1] at hdist
      have hw_d1 : dist w 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1]
        exact lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
      have hw_sq : w ^ 2 < ε / 2 := by
        have hw_lt : w < Real.sqrt (ε / 2) :=
          lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
        calc
          w ^ 2 < (Real.sqrt (ε / 2)) ^ 2 := sq_lt_sq' (by linarith [hw.1]) hw_lt
          _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
      have herr := invM_sub_dPoly_le pos j hw
      have hd1 := hd_close hw_d1
      rw [Real.dist_eq, hd0] at hd1
      rw [Real.dist_eq]
      calc
        |invM pos j (L_r03 * w) - 1|
          ≤ |invM pos j (L_r03 * w) - dPoly_eval pos j w| + |dPoly_eval pos j w - 1| :=
            abs_sub_le _ _ _
        _ ≤ (1 / 100000 : ℝ) * w ^ 2 + ε / 2 := add_le_add herr hd1.le
        _ < ε / 2 + ε / 2 := by linarith [sq_nonneg w]
        _ = ε := add_halves ε
    · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
      have hquot :
          ContinuousAt
            (fun w : ℝ => 2 * (1 - Real.cos (Real.sqrt 3 * (L_r03 * w))) / (3 * (L_r03 * w) ^ 2))
            y := by
        refine ContinuousAt.div ?_ ?_ (by positivity)
        · fun_prop
        · fun_prop
      have hnhds : Ioi (0 : ℝ) ∈ 𝓝 y := Ioi_mem_nhds hy_pos
      refine hquot.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hnhds] with w hw
        have hLw_ne : L_r03 * w ≠ 0 := (mul_pos hL_pos hw).ne'
        simp [invM, hj0, hLw_ne]
      · have hLy_ne : L_r03 * y ≠ 0 := (mul_pos hL_pos hy_pos).ne'
        simp [invM, hj0, hLy_ne]
  · have hcont : Continuous (fun y : ℝ => invM pos j (L_r03 * y)) := by
      unfold invM
      simp only [hj0, ↓reduceIte]
      fun_prop
    exact hcont.continuousOn

lemma continuousOn_solP {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (j : Fin 3) :
    ContinuousOn (solP pos S j) (Icc 0 yMax_r03) := by
  have hsub : Icc 0 yMax_r03 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right yMax_r03_bounds.2.le
  refine ContinuousOn.mul ?_ (continuousOn_solV pos heps S j)
  exact ((continuousOn_invM pos j).mono hsub).inv₀ fun y hy =>
    (invM_pos pos j (hsub hy)).ne'

/-- Convolution scaling lemma on `Ioo (0 : ℝ) t` (`s = t * T`, `T ∈ Ioo (0 : ℝ) 1`). -/
lemma integral_Ioo_comp_mul_scale {t : ℝ} (ht : 0 < t) (F : ℝ → ℝ) :
    (∫ s in Ioo (0 : ℝ) t, F s) = t * ∫ T in Ioo (0 : ℝ) 1, F (t * T) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.smul_integral_comp_mul_left F t (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  exact h.symm

/-- For every `y ∈ (0, y_max]`, `solV S l y = betaOpReal true (solP pos S) (solV S) l y`
(`R03` L96). -/
lemma solV_eq_betaOpReal {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (l : Fin 3) {y : ℝ} (hy0 : 0 < y) (hymax : y ≤ yMax_r03) :
    solV S l y = betaOpReal true (solP pos S) (solV S) l y := by
  let t : ℝ := tOfY y
  have hLr_pos : 0 < L_r03 / r_r03 := div_pos (by unfold L_r03; norm_num) r_r03_pos
  have ht0 : 0 < t := mul_pos hLr_pos hy0
  have ht12 : t ≤ 1 / 2 := by
    calc
      t ≤ tOfY yMax_r03 := mul_le_mul_of_nonneg_left hymax hLr_pos.le
      _ = 1 / 2 := by
        unfold tOfY yMax_r03
        have hr : r_r03 ≠ 0 := r_r03_pos.ne'
        have hL : L_r03 ≠ 0 := by unfold L_r03; norm_num
        field_simp [hr, hL]
  have ht1 : t ≤ 1 := by linarith
  let u : ℝ := L_r03 * y
  have hu_eq : r_r03 * t = u := r_mul_tOfY y
  have hu_pos : 0 < u := by dsimp [u]; exact mul_pos (by unfold L_r03; norm_num) hy0
  -- Start from `S.eq_conv (l.val : ZMod 3) t ht0 ht1`:
  have heq := S.eq_conv (l.val : ZMod 3) t ht0 ht1
  have hlhs :
      r_r03 ^ 2 * (t * S.g (l.val : ZMod 3) t) =
        bVec_r03 l * u ^ (alpha_q l : ℝ) * solV S l y := by
    unfold solV
    simp only [not_le.mpr hy0, ↓reduceIte]
    have hpow : u * u ^ ((alpha_q l : ℝ) - 1) = u ^ (alpha_q l : ℝ) := by
      rw [← Real.rpow_one_add' hu_pos.le]
      · congr 1; ring
      · have := alpha_q_pos l; linarith
    have hden_ne : bVec_r03 l * u ^ ((alpha_q l : ℝ) - 1) ≠ 0 :=
      (mul_pos (bVec_r03_pos l) (Real.rpow_pos_of_pos hu_pos _)).ne'
    calc
      r_r03 ^ 2 * (t * S.g (l.val : ZMod 3) t)
        = (r_r03 * t) * (r_r03 * S.g (l.val : ZMod 3) t) := by ring
      _ = u * (r_r03 * S.g (l.val : ZMod 3) t) := by rw [hu_eq]
      _ = bVec_r03 l * (u * u ^ ((alpha_q l : ℝ) - 1)) *
            (r_r03 * S.g (l.val : ZMod 3) t / (bVec_r03 l * u ^ ((alpha_q l : ℝ) - 1))) := by
          have hb_ne : bVec_r03 l ≠ 0 := (bVec_r03_pos l).ne'
          have hu_ne : u ^ ((alpha_q l : ℝ) - 1) ≠ 0 :=
            (Real.rpow_pos_of_pos hu_pos ((alpha_q l : ℝ) - 1)).ne'
          field_simp [hb_ne, hu_ne]
      _ = bVec_r03 l * u ^ (alpha_q l : ℝ) *
            (r_r03 * S.g (l.val : ZMod 3) t /
              (bVec_r03 l * (L_r03 * y) ^ ((alpha_q l : ℝ) - 1))) := by
          rw [hpow]
  -- Rewrite the cyclic sum `mod3Conv` over `ZMod 3` into `∑ j : Fin 3, ∑ k : Fin 3` with `(j+k)%3 = l`:
  have hrhs :
      r_r03 ^ 2 * mod3Conv (volterraKernel eps S.g) S.g (l.val : ZMod 3) t =
        (bVec_r03 l * u ^ (alpha_q l : ℝ)) *
          betaOpReal true (solP pos S) (solV S) l y := by
    unfold mod3Conv betaOpReal
    simp only [↓reduceIte]
    rw [zmod3_sum_eq_fin3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k0 : Fin 3 := ⟨(l.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hk_single :
        (∑ k : Fin 3,
          if (j.val + k.val) % 3 = l.val then
            ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
              betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                (fun T => solP pos S j (y * T) * solV S k (y * (1 - T)))
          else 0) =
        ((cMat_q j k0 : ℚ) : ℝ) * u ^ dShift true j k0 *
          betaExpect (beta_q j : ℝ) (alpha_q k0 : ℝ)
            (fun T => solP pos S j (y * T) * solV S k0 (y * (1 - T))) := by
      rw [Finset.sum_eq_single k0]
      · have hmod : (j.val + k0.val) % 3 = l.val := by
          dsimp [k0]; have := j.isLt; have := l.isLt; omega
        simp only [hmod, ↓reduceIte]
        rfl
      · intro k _ hne
        have hnot : (j.val + k.val) % 3 ≠ l.val := by
          intro heq
          apply hne
          ext
          dsimp [k0]
          have := j.isLt; have := k.isLt; have := l.isLt
          omega
        simp [hnot]
      · intro hnot
        exact absurd (Finset.mem_univ k0) hnot
    rw [hk_single]
    have hsub_zmod : (l.val : ZMod 3) - (j.val : ZMod 3) = (k0.val : ZMod 3) :=
      zmod3_sub_eq_mod l j
    rw [hsub_zmod, integral_Ioo_comp_mul_scale ht0]
    -- Rewrite integrand at `s = t * T` for `T ∈ Ioo 0 1`:
    have hint_congr :
        (∫ T in Ioo (0 : ℝ) 1,
            volterraKernel eps S.g (j.val : ZMod 3) (t * T) *
              S.g (k0.val : ZMod 3) (t - t * T)) =
          bVec_r03 j * bVec_r03 k0 * r_r03⁻¹ *
            u ^ ((beta_q j : ℝ) + (alpha_q k0 : ℝ) - 2) *
            ∫ T in Ioo (0 : ℝ) 1,
              T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k0 : ℝ) - 1) *
                (solP pos S j (y * T) * solV S k0 (y * (1 - T))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun T hT => ?_
      have hs0 : 0 < t * T := mul_pos ht0 hT.1
      have hs12 : t * T ≤ 1 / 2 := (mul_le_of_le_one_right ht0.le hT.2.le).trans ht12
      have hv0 : 0 < t - t * T := by nlinarith [hT.2]
      have hyT : yOfT (t * T) = y * T := by
        calc
          yOfT (t * T) = yOfT t * T := by unfold yOfT; ring
          _ = y * T := by rw [yOfT_tOfY]
      have hy1T : yOfT (t - t * T) = y * (1 - T) := by
        calc
          yOfT (t - t * T) = yOfT t * (1 - T) := by unfold yOfT; ring
          _ = y * (1 - T) := by rw [yOfT_tOfY]
      have hH := volterraKernel_eq_bVec_mul_solP pos heps S j hs0 hs12
      rw [hyT, show r_r03 * (t * T) = u * T by rw [← mul_assoc, hu_eq]] at hH
      have hg_val :
          S.g (k0.val : ZMod 3) (t - t * T) =
            r_r03⁻¹ * bVec_r03 k0 * (u * (1 - T)) ^ ((alpha_q k0 : ℝ) - 1) *
              solV S k0 (y * (1 - T)) := by
        have hy1T_pos : 0 < y * (1 - T) := mul_pos hy0 (sub_pos.mpr hT.2)
        unfold solV
        simp only [not_le.mpr hy1T_pos, ↓reduceIte]
        have ht1T : tOfY (y * (1 - T)) = t - t * T := by
          unfold tOfY; dsimp [t]; unfold tOfY; ring
        rw [ht1T, show L_r03 * (y * (1 - T)) = u * (1 - T) by dsimp [u]; ring]
        have hden_ne : bVec_r03 k0 * (u * (1 - T)) ^ ((alpha_q k0 : ℝ) - 1) ≠ 0 :=
          mul_ne_zero (bVec_r03_pos k0).ne'
            (Real.rpow_pos_of_pos (mul_pos hu_pos (sub_pos.mpr hT.2)) _).ne'
        have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
        rw [mul_assoc r_r03⁻¹, mul_assoc r_r03⁻¹, mul_div_cancel₀ _ hden_ne,
          ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
      rw [hH, hg_val, Real.mul_rpow hu_pos.le hT.1.le,
        Real.mul_rpow hu_pos.le (sub_pos.mpr hT.2).le]
      have hu_comb :
          u ^ ((beta_q j : ℝ) - 1) * u ^ ((alpha_q k0 : ℝ) - 1) =
            u ^ ((beta_q j : ℝ) + (alpha_q k0 : ℝ) - 2) := by
        rw [← Real.rpow_add hu_pos]
        congr 1; ring
      calc
        bVec_r03 j * (u ^ ((beta_q j : ℝ) - 1) * T ^ ((beta_q j : ℝ) - 1)) *
            solP pos S j (y * T) *
            (r_r03⁻¹ * bVec_r03 k0 *
              (u ^ ((alpha_q k0 : ℝ) - 1) * (1 - T) ^ ((alpha_q k0 : ℝ) - 1)) *
              solV S k0 (y * (1 - T)))
          = bVec_r03 j * bVec_r03 k0 * r_r03⁻¹ *
              (u ^ ((beta_q j : ℝ) - 1) * u ^ ((alpha_q k0 : ℝ) - 1)) *
              (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k0 : ℝ) - 1) *
                (solP pos S j (y * T) * solV S k0 (y * (1 - T)))) := by ring
        _ = _ := by rw [hu_comb]
    rw [hint_congr]
    -- Combine `r_r03^2 * t * r_r03⁻¹ = r_r03 * t = u`, power of `u`, and `r03_matrix_entry_eq true j k0`:
    have hmat := r03_matrix_entry_eq true j k0
    simp only [↓reduceIte] at hmat
    have hl_eq : (⟨(j.val + k0.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = l := by
      ext; dsimp [k0]; have := j.isLt; have := l.isLt; omega
    rw [hl_eq] at hmat
    have hd_spec :
        (beta_q j : ℝ) + (alpha_q k0 : ℝ) - 1 - (alpha_q l : ℝ) =
          (dShift true j k0 : ℝ) := by
      have hq := dShift_spec_alpha j k0
      rw [hl_eq] at hq
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
      push_cast at hcast
      exact hcast
    have hu_exp :
        u * u ^ ((beta_q j : ℝ) + (alpha_q k0 : ℝ) - 2) =
          u ^ (alpha_q l : ℝ) * u ^ dShift true j k0 := by
      rw [← Real.rpow_one_add' hu_pos.le, ← Real.rpow_natCast, ← Real.rpow_add hu_pos]
      · congr 1; linarith [hd_spec]
      · have hb := beta_q_pos j; have ha := alpha_q_pos k0
        have hb1 : 1 ≤ (beta_q j : ℝ) := by fin_cases j <;> norm_num
        have ha23 : 2 / 3 ≤ (alpha_q k0 : ℝ) := by
          have : ∀ m : Fin 3, 2 / 3 ≤ (alpha_q m : ℝ) := fun m => by fin_cases m <;> norm_num
          exact this k0
        linarith
    have hr2t : r_r03 ^ 2 * t * r_r03⁻¹ = u := by
      have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
      calc
        r_r03 ^ 2 * t * r_r03⁻¹ = r_r03 * t := by field_simp [hr_ne]
        _ = u := hu_eq
    unfold betaExpect
    have hG_ne : Real.Gamma ((beta_q j : ℝ) + (alpha_q k0 : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos (beta_q_pos j) (alpha_q_pos k0))).ne'
    have hGj_ne : Real.Gamma (beta_q j : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (beta_q_pos j)).ne'
    have hGk_ne : Real.Gamma (alpha_q k0 : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (alpha_q_pos k0)).ne'
    have hbl_ne : bVec_r03 l ≠ 0 := (bVec_r03_pos l).ne'
    have hbj_bk :
        bVec_r03 j * bVec_r03 k0 =
          ((cMat_q j k0 : ℚ) : ℝ) * bVec_r03 l *
            (Real.Gamma ((beta_q j : ℝ) + (alpha_q k0 : ℝ)) /
              (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k0 : ℝ))) := by
      rw [← hmat]
      field_simp [hG_ne, hGj_ne, hGk_ne, hbl_ne]
    calc
      r_r03 ^ 2 *
          (t * (bVec_r03 j * bVec_r03 k0 * r_r03⁻¹ *
            u ^ ((beta_q j : ℝ) + (alpha_q k0 : ℝ) - 2) *
            ∫ T in Ioo (0 : ℝ) 1,
              T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k0 : ℝ) - 1) *
                (solP pos S j (y * T) * solV S k0 (y * (1 - T)))))
        = (bVec_r03 j * bVec_r03 k0) *
            ((r_r03 ^ 2 * t * r_r03⁻¹) * u ^ ((beta_q j : ℝ) + (alpha_q k0 : ℝ) - 2)) *
            ∫ T in Ioo (0 : ℝ) 1,
              T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k0 : ℝ) - 1) *
                (solP pos S j (y * T) * solV S k0 (y * (1 - T))) := by ring
      _ = _ := by rw [hr2t, hu_exp, hbj_bk]; ring
  have hcomb : bVec_r03 l * u ^ (alpha_q l : ℝ) * solV S l y =
      (bVec_r03 l * u ^ (alpha_q l : ℝ)) *
        betaOpReal true (solP pos S) (solV S) l y := by
    rw [← hlhs, ← hrhs, heq]
  have hfac_pos : 0 < bVec_r03 l * u ^ (alpha_q l : ℝ) :=
    mul_pos (bVec_r03_pos l) (Real.rpow_pos_of_pos hu_pos _)
  exact mul_left_cancel₀ hfac_pos.ne' hcomb

/-! ## 4. Near-Zero Contraction and First-Contact Comparison for `V` and `P` (`R03` L170–178) -/

private lemma cMat_dShift_zero_sum_one (l : Fin 3) :
    (∑ j : Fin 3, ∑ k : Fin 3,
      if (j.val + k.val) % 3 = l.val then
        if dShift true j k = 0 then ((cMat_q j k : ℚ) : ℝ) else 0
      else 0) = 1 := by
  have hq :
      ∀ l0 : Fin 3,
        (∑ j : Fin 3, ∑ k : Fin 3,
          if (j.val + k.val) % 3 = l0.val then
            if dShift true j k = 0 then cMat_q j k else 0
          else 0) = (1 : ℚ) := by
    decide +kernel
  have hcast := congrArg (Rat.cast : ℚ → ℝ) (hq l)
  push_cast at hcast
  simpa [apply_ite (Rat.cast : ℚ → ℝ)] using hcast

/-- Monotone polynomial bounds for `V` and `P` on `[0, y_max]`:
`eps * (solV S l y - barV_eval pos l y) ≤ 0` and `eps * (solP pos S l y - barP_eval pos l y) ≤ 0`. -/
lemma solVP_comparison {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) :
    ∀ (l : Fin 3) {y : ℝ}, y ∈ Icc 0 yMax_r03 →
      eps * (solV S l y - barV_eval pos l y) ≤ 0 ∧
      eps * (solP pos S l y - barP_eval pos l y) ≤ 0 := by
  let mReal : Fin 3 → ℝ → ℝ := fun j w => (invM pos j (L_r03 * w))⁻¹
  let barMV : Fin 3 → ℝ → ℝ := fun j w => mReal j w * barV_eval pos j w
  have hm_pos : ∀ j : Fin 3, ∀ w ∈ Icc (0 : ℝ) 1, 0 < mReal j w := fun j w hw =>
    inv_pos.mpr (invM_pos pos j hw)
  have hm_cont : ∀ j : Fin 3, ContinuousOn (mReal j) (Icc (0 : ℝ) 1) := fun j =>
    (continuousOn_invM pos j).inv₀ fun w hw => (invM_pos pos j hw).ne'
  -- Step 1: Pointwise strict polynomial inequality `eps * (betaOpReal true barMV barV l y - barV l y) ≤ -(122/100000) y^2`.
  have hbarP_vs_barMV : ∀ j : Fin 3, ∀ w ∈ Icc (0 : ℝ) 1,
      eps * (barMV j w - barP_eval pos j w) ≤ 0 := by
    intro j w hw
    have h2 := res2_invM_eval_strict pos j hw
    rw [← heps] at h2
    have hinv_pos := invM_pos pos j hw
    have hdiv : 0 ≤ eps * (invM pos j (L_r03 * w) * barP_eval pos j w - barV_eval pos j w) /
        invM pos j (L_r03 * w) :=
      div_nonneg ((by positivity : (0 : ℝ) ≤ (2 / 100000 : ℝ) * w ^ 2).trans h2) hinv_pos.le
    have hsimp :
        eps * (invM pos j (L_r03 * w) * barP_eval pos j w - barV_eval pos j w) /
            invM pos j (L_r03 * w) =
          -(eps * (barMV j w - barP_eval pos j w)) := by
      dsimp [barMV, mReal]
      field_simp [hinv_pos.ne']
      ring
    linarith
  have hres_barMV : ∀ l : Fin 3, ∀ y ∈ Icc (0 : ℝ) 1,
      eps * (betaOpReal true barMV (barV_eval pos) l y - barV_eval pos l y) ≤
        -((122 / 100000 : ℝ) * y ^ 2) := by
    intro l y hy
    have hr3 := res3_eval_strict pos l hy
    rw [← heps, ← betaOpReal_eq_betaOp_eval true (barP_q pos) (barV_q pos) l y] at hr3
    change (122 / 100000 : ℝ) * y ^ 2 ≤
      eps * (barV_eval pos l y - betaOpReal true (barP_eval pos) (barV_eval pos) l y) at hr3
    -- Compare `betaOpReal true barMV barV` with `betaOpReal true barP barV`:
    have hdiff_nonpos :
        eps * (betaOpReal true barMV (barV_eval pos) l y -
            betaOpReal true (barP_eval pos) (barV_eval pos) l y) ≤ 0 := by
      unfold betaOpReal
      simp only [↓reduceIte]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hmod : (j.val + k.val) % 3 = l.val
      · simp only [hmod, ↓reduceIte]
        have hc_nonneg : 0 ≤ ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k := by
          have hc0 : (0 : ℝ) ≤ (cMat_q j k : ℝ) := by fin_cases j <;> fin_cases k <;> norm_num
          have hLy0 : 0 ≤ L_r03 * y := mul_nonneg (by unfold L_r03; norm_num) hy.1
          exact mul_nonneg hc0 (pow_nonneg hLy0 _)
        -- Pull `eps` inside `betaExpect`:
        unfold betaExpect
        have hexp_pull :
            eps * (((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                ((Real.Gamma ((beta_q j : ℝ) + (alpha_q k : ℝ)) /
                    (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k : ℝ))) *
                  ∫ T in Ioo (0 : ℝ) 1,
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      (barMV j (y * T) * barV_eval pos k (y * (1 - T)))) -
              ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                ((Real.Gamma ((beta_q j : ℝ) + (alpha_q k : ℝ)) /
                    (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k : ℝ))) *
                  ∫ T in Ioo (0 : ℝ) 1,
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      (barP_eval pos j (y * T) * barV_eval pos k (y * (1 - T))))) =
            ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
              (Real.Gamma ((beta_q j : ℝ) + (alpha_q k : ℝ)) /
                (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k : ℝ))) *
              (eps * ((∫ T in Ioo (0 : ℝ) 1,
                  T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                    (barMV j (y * T) * barV_eval pos k (y * (1 - T)))) -
                ∫ T in Ioo (0 : ℝ) 1,
                  T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                    (barP_eval pos j (y * T) * barV_eval pos k (y * (1 - T))))) := by ring
        rw [hexp_pull]
        refine mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hc_nonneg (betaNorm_pos (beta_q_pos j) (alpha_q_pos k)).le) ?_
        -- Bound both integrands on `Ioo 0 1` by continuity on `[0, 1]`:
        have hcont1 : ContinuousOn (fun T : ℝ => barMV j (y * T) * barV_eval pos k (y * (1 - T)))
            (Icc (0 : ℝ) 1) := by
          have hm1 : MapsTo (fun T : ℝ => y * T) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun T hT =>
            ⟨mul_nonneg hy.1 hT.1, (mul_le_of_le_one_right hy.1 hT.2).trans hy.2⟩
          have hm2 : MapsTo (fun T : ℝ => y * (1 - T)) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
            fun T hT => ⟨mul_nonneg hy.1 (sub_nonneg.mpr hT.2),
              (mul_le_of_le_one_right hy.1 (sub_le_self 1 hT.1)).trans hy.2⟩
          have hc_barV : ∀ r : Fin 3, Continuous (barV_eval pos r) := fun r => by
            unfold barV_eval
            exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
          exact (((hm_cont j).comp (continuous_const.mul continuous_id).continuousOn hm1).mul
            ((hc_barV j).comp (continuous_const.mul continuous_id)).continuousOn).mul
            ((hc_barV k).comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
        have hint1 := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
          ((hcont1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (fun T hT => by simpa [Real.norm_eq_abs] using hB1 T (Ioo_subset_Icc_self hT))
        have hcont2 : Continuous (fun T : ℝ =>
            barP_eval pos j (y * T) * barV_eval pos k (y * (1 - T))) := by
          unfold barP_eval barV_eval
          fun_prop
        obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2.continuousOn
        have hint2 := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
          (hcont2.continuousOn.aestronglyMeasurable measurableSet_Ioo)
          (fun T hT => by simpa [Real.norm_eq_abs] using hB2 T (Ioo_subset_Icc_self hT))
        rw [← integral_sub hint1 hint2, ← integral_const_mul]
        refine setIntegral_nonpos measurableSet_Ioo fun T hT => ?_
        have hyT : y * T ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hy.1 hT.1.le, (mul_le_of_le_one_right hy.1 hT.2.le).trans hy.2⟩
        have hy1T : y * (1 - T) ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hy.1 (sub_nonneg.mpr hT.2.le),
            (mul_le_of_le_one_right hy.1 (sub_le_self 1 hT.1.le)).trans hy.2⟩
        have hV_pos := (barXPV_eval_bounds pos k hy1T).2.2.1
        have hp_le := hbarP_vs_barMV j (y * T) hyT
        have hfac :
            eps * (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                (barMV j (y * T) * barV_eval pos k (y * (1 - T))) -
              T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                (barP_eval pos j (y * T) * barV_eval pos k (y * (1 - T)))) =
            (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
              barV_eval pos k (y * (1 - T))) *
              (eps * (barMV j (y * T) - barP_eval pos j (y * T))) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (betaWeight_nonneg hT) hV_pos.le) hp_le
      · simp [hmod]
    linarith
  -- Step 2: Near-zero contraction (`0 < δ₀ ≤ yMax_r03`) using `betaExpect_four_thirds_le` (`51/52 < 1`).
  have hnear_zero :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ yMax_r03 ∧
        ∀ (l : Fin 3) {y : ℝ}, y ∈ Icc 0 δ₀ →
          eps * (solV S l y - barV_eval pos l y) ≤ 0 := by
    obtain ⟨M0, hM0_nn, hM0⟩ := solV_initial_diff pos heps S
    -- Continuity at `0` of `mReal j`, `solV S k`, and `barV_eval pos j`:
    -- At `w = 0`, `mReal j 0 = 1`, `solV S k 0 = 1`, `barV_eval pos j 0 = 1`!
    let η : ℝ := 1 / 200
    have hη_pos : 0 < η := by dsimp [η]; norm_num
    have hex_δ :
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ yMax_r03 ∧
          (L_r03 * δ₀) ^ 2 ≤ η ∧
          ∀ (j k : Fin 3) {w₁ w₂ : ℝ}, w₁ ∈ Icc 0 δ₀ → w₂ ∈ Icc 0 δ₀ →
            mReal j w₁ * solV S k w₂ ≤ 1 + η ∧
            mReal j w₁ * barV_eval pos j w₁ ≤ 1 + η := by
      -- For each `(j, k)`, `(w₁, w₂) ↦ mReal j w₁ * solV S k w₂` is continuous at `(0, 0)` with value `1`:
      have hsub_max : Icc 0 yMax_r03 ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc_right yMax_r03_bounds.2.le
      have hm0 : ∀ j : Fin 3, ContinuousWithinAt (mReal j) (Icc 0 yMax_r03) 0 ∧ mReal j 0 = 1 := by
        intro j
        refine ⟨((hm_cont j).mono hsub_max) 0 ⟨le_rfl, yMax_r03_bounds.1.le⟩, ?_⟩
        dsimp [mReal]
        rw [mul_zero]
        fin_cases j <;> (unfold invM; dsimp; norm_num)
      have hv0 : ∀ k : Fin 3,
          ContinuousWithinAt (solV S k) (Icc 0 yMax_r03) 0 ∧ solV S k 0 = 1 := fun k =>
        ⟨(continuousOn_solV pos heps S k) 0 ⟨le_rfl, yMax_r03_bounds.1.le⟩, by simp [solV]⟩
      have hbv0 : ∀ j : Fin 3,
          ContinuousWithinAt (barV_eval pos j) (Icc 0 yMax_r03) 0 ∧ barV_eval pos j 0 = 1 := by
        intro j
        have hc : Continuous (barV_eval pos j) := by
          unfold barV_eval
          exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
        refine ⟨hc.continuousWithinAt, ?_⟩
        unfold barV_eval barV_q
        simp [Finset.sum_range_succ]
      -- Pick `δ_m` so each of `mReal j`, `solV S k`, `barV_eval pos j` is `< √(1 + η) = 1 + 1/500`:
      let τ : ℝ := 1 / 500
      have hτ_pos : 0 < τ := by dsimp [τ]; norm_num
      have h1τ : (1 + τ) * (1 + τ) ≤ 1 + η := by dsimp [τ, η]; norm_num
      have hex_all : ∀ j : Fin 3, ∃ δj > 0, ∀ w ∈ Icc 0 yMax_r03, w ≤ δj →
          mReal j w ≤ 1 + τ ∧ solV S j w ≤ 1 + τ ∧ barV_eval pos j w ≤ 1 + τ := by
        intro j
        obtain ⟨d1, hd1_pos, hd1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hm0 j).1 τ hτ_pos
        obtain ⟨d2, hd2_pos, hd2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hv0 j).1 τ hτ_pos
        obtain ⟨d3, hd3_pos, hd3⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hbv0 j).1 τ hτ_pos
        refine ⟨min d1 (min d2 d3) / 2, by positivity, fun w hw hle => ?_⟩
        have hw_lt : ∀ d : ℝ, min d1 (min d2 d3) ≤ d → dist w 0 < d := by
          intro d hd
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1]
          have hpos : 0 < min d1 (min d2 d3) := lt_min hd1_pos (lt_min hd2_pos hd3_pos)
          linarith
        have h_m := hd1 hw (hw_lt d1 (min_le_left _ _))
        have h_v := hd2 hw (hw_lt d2 ((min_le_right _ _).trans (min_le_left _ _)))
        have h_b := hd3 hw (hw_lt d3 ((min_le_right _ _).trans (min_le_right _ _)))
        rw [Real.dist_eq, (hm0 j).2] at h_m
        rw [Real.dist_eq, (hv0 j).2] at h_v
        rw [Real.dist_eq, (hbv0 j).2] at h_b
        exact ⟨by linarith [(abs_lt.mp h_m).2], by linarith [(abs_lt.mp h_v).2],
          by linarith [(abs_lt.mp h_b).2]⟩
      obtain ⟨δ_0, hδ0_pos, h0⟩ := hex_all 0
      obtain ⟨δ_1, hδ1_pos, h1⟩ := hex_all 1
      obtain ⟨δ_2, hδ2_pos, h2⟩ := hex_all 2
      let δ₀ : ℝ := min yMax_r03 (min (Real.sqrt η / L_r03) (min δ_0 (min δ_1 δ_2)))
      have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
      have hδ_pos : 0 < δ₀ := lt_min yMax_r03_bounds.1
        (lt_min (div_pos (Real.sqrt_pos.mpr hη_pos) hL_pos)
          (lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos)))
      have hall : ∀ j : Fin 3, ∀ w ∈ Icc 0 δ₀,
          0 ≤ mReal j w ∧ mReal j w ≤ 1 + τ ∧
          0 ≤ solV S j w ∧ solV S j w ≤ 1 + τ ∧
          0 ≤ barV_eval pos j w ∧ barV_eval pos j w ≤ 1 + τ := by
        intro j w hw
        have hw_max : w ∈ Icc 0 yMax_r03 := ⟨hw.1, hw.2.trans (min_le_left _ _)⟩
        have hw1 : w ∈ Icc (0 : ℝ) 1 := hsub_max hw_max
        have hm_nn : 0 ≤ mReal j w := (hm_pos j w hw1).le
        have hv_nn : 0 ≤ solV S j w := by
          unfold solV
          split_ifs with hle0
          · norm_num
          · have hw_pos : 0 < w := not_le.mp hle0
            have ht0 : 0 < tOfY w :=
              mul_pos (div_pos hL_pos r_r03_pos) hw_pos
            have ht1 : tOfY w ≤ 1 := by
              have h12 : tOfY w ≤ tOfY yMax_r03 :=
                mul_le_mul_of_nonneg_left hw_max.2 (div_pos hL_pos r_r03_pos).le
              have heq12 : tOfY yMax_r03 = 1 / 2 := by
                unfold tOfY yMax_r03
                field_simp [r_r03_pos.ne', hL_pos.ne']
              linarith
            exact div_nonneg (mul_pos r_r03_pos (S.pos (j.val : ZMod 3) (tOfY w) ht0 ht1)).le
              (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos (mul_pos hL_pos hw_pos) _)).le
        have hb_nn : 0 ≤ barV_eval pos j w := (barXPV_eval_bounds pos j hw1).2.2.1.le
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl | rfl | rfl
        · have h := h0 w hw_max (hw.2.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
          exact ⟨hm_nn, h.1, hv_nn, h.2.1, hb_nn, h.2.2⟩
        · have h := h1 w hw_max (hw.2.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
          exact ⟨hm_nn, h.1, hv_nn, h.2.1, hb_nn, h.2.2⟩
        · have h := h2 w hw_max (hw.2.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
          exact ⟨hm_nn, h.1, hv_nn, h.2.1, hb_nn, h.2.2⟩
      refine ⟨δ₀, hδ_pos, min_le_left _ _, ?_, fun j k {w₁ w₂} hw₁ hw₂ => ?_⟩
      · have hle_sq : L_r03 * δ₀ ≤ Real.sqrt η := by
          rw [← le_div_iff₀' hL_pos]
          exact (min_le_right _ _).trans (min_le_left _ _)
        calc
          (L_r03 * δ₀) ^ 2 ≤ (Real.sqrt η) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hL_pos.le hδ_pos.le) hle_sq 2
          _ = η := Real.sq_sqrt hη_pos.le
      · have hj1 := hall j w₁ hw₁
        have hk2 := hall k w₂ hw₂
        refine ⟨(mul_le_mul hj1.2.1 hk2.2.2.2.1 hk2.2.2.1 (by positivity)).trans h1τ,
          (mul_le_mul hj1.2.1 hj1.2.2.2.2.2 hj1.2.2.2.2.1 (by positivity)).trans h1τ⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀_max, hLδ_sq, hnear_one⟩ := hex_δ
    refine ⟨δ₀, hδ₀_pos, hδ₀_max, ?_⟩
    -- Take weighted supremum `Sup_val` of `max 0 (eps * (solV S l y - barV pos l y)) / y^{4/3}` on `(0, δ₀]`:
    let W_set : Set ℝ :=
      { q | ∃ (l : Fin 3) (y : ℝ), 0 < y ∧ y ≤ δ₀ ∧
        q = max 0 (eps * (solV S l y - barV_eval pos l y)) / y ^ ((4 : ℝ) / 3) }
    have hW_ne : W_set.Nonempty := by
      refine ⟨max 0 (eps * (solV S 0 δ₀ - barV_eval pos 0 δ₀)) / δ₀ ^ ((4 : ℝ) / 3),
        0, δ₀, hδ₀_pos, le_rfl, rfl⟩
    have hW_bdd : BddAbove W_set := by
      refine ⟨M0, ?_⟩
      rintro q ⟨l, y, hy0, hyδ, rfl⟩
      have hy_pos_pow : 0 < y ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hy0 _
      rw [div_le_iff₀ hy_pos_pow]
      have hd := (hM0 l hy0 (hyδ.trans hδ₀_max)).2
      have he1 : |eps| = 1 := by rw [heps]; cases pos <;> (unfold eps_q; norm_num)
      have hle_abs : eps * (solV S l y - barV_eval pos l y) ≤ M0 * y ^ ((4 : ℝ) / 3) := by
        calc
          eps * (solV S l y - barV_eval pos l y)
            ≤ |eps * (solV S l y - barV_eval pos l y)| := le_abs_self _
          _ = |solV S l y - barV_eval pos l y| := by rw [abs_mul, he1, one_mul]
          _ ≤ M0 * y ^ ((4 : ℝ) / 3) := hd
      exact max_le (mul_nonneg hM0_nn hy_pos_pow.le) hle_abs
    let S_sup : ℝ := sSup W_set
    have hS_nonneg : 0 ≤ S_sup := by
      rcases hW_ne with ⟨q, l, y, hy0, hyδ, rfl⟩
      exact le_trans (div_nonneg (le_max_left _ _) (Real.rpow_nonneg hy0.le _))
        (le_csSup hW_bdd ⟨l, y, hy0, hyδ, rfl⟩)
    -- Show every element of `W_set` is `≤ (996 / 1000) * S_sup`, forcing `S_sup = 0`!
    have hS_contract : S_sup ≤ (996 / 1000 : ℝ) * S_sup := by
      refine csSup_le hW_ne ?_
      rintro q ⟨l, y, hy0, hyδ, rfl⟩
      have hy_pow_pos : 0 < y ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hy0 _
      rw [div_le_iff₀ hy_pow_pos]
      refine max_le (by positivity) ?_
      have hy_max : y ≤ yMax_r03 := hyδ.trans hδ₀_max
      have hy_Icc1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy_max.trans yMax_r03_bounds.2.le⟩
      rw [solV_eq_betaOpReal pos heps S l hy0 hy_max]
      have hbar_ineq := hres_barMV l y hy_Icc1
      have hstep1 :
          eps * (betaOpReal true (solP pos S) (solV S) l y - barV_eval pos l y) ≤
            eps * (betaOpReal true (solP pos S) (solV S) l y -
              betaOpReal true barMV (barV_eval pos) l y) := by
        have hsq : 0 ≤ (122 / 100000 : ℝ) * y ^ 2 := by positivity
        linarith
      refine hstep1.trans ?_
      -- Bound each `(j, k)` term inside `betaOpReal true`:
      unfold betaOpReal
      simp only [↓reduceIte]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hterm_bound : ∀ j k : Fin 3,
          eps * ((if (j.val + k.val) % 3 = l.val then
              ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => solP pos S j (y * T) * solV S k (y * (1 - T)))
            else 0) -
            (if (j.val + k.val) % 3 = l.val then
              ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T)))
            else 0)) ≤
          (if (j.val + k.val) % 3 = l.val then
            (if dShift true j k = 0 then ((cMat_q j k : ℚ) : ℝ) * (1 + η) * (51 / 52 : ℝ)
             else ((cMat_q j k : ℚ) : ℝ) * η * (1 + η) * (51 / 52 : ℝ))
          else 0) * (S_sup * y ^ ((4 : ℝ) / 3)) := by
        intro j k
        by_cases hmod : (j.val + k.val) % 3 = l.val
        · simp only [hmod, ↓reduceIte]
          have hc_pos : (0 : ℝ) ≤ (cMat_q j k : ℝ) := by fin_cases j <;> fin_cases k <;> norm_num
          have hLy_nn : 0 ≤ L_r03 * y := mul_nonneg (by unfold L_r03; norm_num) hy0.le
          -- Bound `eps * (betaExpect ... - betaExpect ...)` by `(1 + η) * S_sup * y^{4/3} * betaExpect (T^{4/3} + (1-T)^{4/3})`:
          have hexp_diff :
              eps * (betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => solP pos S j (y * T) * solV S k (y * (1 - T))) -
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T)))) ≤
              (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) * (51 / 52 : ℝ) := by
            have hcontA : ContinuousOn
                (fun T : ℝ => solP pos S j (y * T) * solV S k (y * (1 - T))) (Icc (0 : ℝ) 1) := by
              have hm1 : MapsTo (fun T : ℝ => y * T) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
                fun T hT => ⟨mul_nonneg hy0.le hT.1, (mul_le_of_le_one_right hy0.le hT.2).trans hy_max⟩
              have hm2 : MapsTo (fun T : ℝ => y * (1 - T)) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
                fun T hT => ⟨mul_nonneg hy0.le (sub_nonneg.mpr hT.2),
                  (mul_le_of_le_one_right hy0.le (sub_le_self 1 hT.1)).trans hy_max⟩
              exact ((continuousOn_solP pos heps S j).comp
                (continuous_const.mul continuous_id).continuousOn hm1).mul
                ((continuousOn_solV pos heps S k).comp
                  (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn hm2)
            obtain ⟨BA, hBA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA
            have hintA := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
              ((hcontA.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
              (fun T hT => by simpa [Real.norm_eq_abs] using hBA T (Ioo_subset_Icc_self hT))
            have hcontB : ContinuousOn
                (fun T : ℝ => barMV j (y * T) * barV_eval pos k (y * (1 - T))) (Icc (0 : ℝ) 1) := by
              have hm1 : MapsTo (fun T : ℝ => y * T) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
                fun T hT => ⟨mul_nonneg hy0.le hT.1, (mul_le_of_le_one_right hy0.le hT.2).trans hy_Icc1.2⟩
              have hc_barV : ∀ r : Fin 3, Continuous (barV_eval pos r) := fun r => by
                unfold barV_eval
                exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
              exact (((hm_cont j).comp (continuous_const.mul continuous_id).continuousOn hm1).mul
                ((hc_barV j).comp (continuous_const.mul continuous_id)).continuousOn).mul
                ((hc_barV k).comp
                  (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
            obtain ⟨BB, hBB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontB
            have hintB := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
              ((hcontB.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
              (fun T hT => by simpa [Real.norm_eq_abs] using hBB T (Ioo_subset_Icc_self hT))
            have hcontC : ContinuousOn
                (fun T : ℝ => T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) (Ioo (0 : ℝ) 1) :=
              (ContinuousOn.rpow_const continuousOn_id fun (T : ℝ) (hT : T ∈ Ioo 0 1) => Or.inl hT.1.ne').add
                (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                  fun T hT => Or.inl (sub_pos.mpr hT.2).ne')
            have hintC := betaExpect_integrable_of_bounded (B := 2) (beta_q_pos j) (alpha_q_pos k)
              (hcontC.aestronglyMeasurable measurableSet_Ioo) (fun T hT => by
                rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg hT.1.le _)
                  (Real.rpow_nonneg (sub_nonneg.mpr hT.2.le) _))]
                have h1 : T ^ ((4 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hT.1.le hT.2.le (by norm_num)
                have h2 : (1 - T) ^ ((4 : ℝ) / 3) ≤ 1 :=
                  Real.rpow_le_one (sub_nonneg.mpr hT.2.le) (sub_le_self 1 hT.1.le) (by norm_num)
                linarith)
            have hpw : ∀ T ∈ Ioo (0 : ℝ) 1,
                eps * (solP pos S j (y * T) * solV S k (y * (1 - T)) -
                    barMV j (y * T) * barV_eval pos k (y * (1 - T))) ≤
                  (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                    (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) := by
              intro T hT
              have hyT_pos : 0 < y * T := mul_pos hy0 hT.1
              have hyT_δ : y * T ≤ δ₀ := (mul_le_of_le_one_right hy0.le hT.2.le).trans hyδ
              have hy1T_pos : 0 < y * (1 - T) := mul_pos hy0 (sub_pos.mpr hT.2)
              have hy1T_δ : y * (1 - T) ≤ δ₀ :=
                (mul_le_of_le_one_right hy0.le (sub_le_self 1 hT.1.le)).trans hyδ
              have hsplit :
                  eps * (solP pos S j (y * T) * solV S k (y * (1 - T)) -
                      barMV j (y * T) * barV_eval pos k (y * (1 - T))) =
                    (mReal j (y * T) * solV S k (y * (1 - T))) *
                      (eps * (solV S j (y * T) - barV_eval pos j (y * T))) +
                    (mReal j (y * T) * barV_eval pos j (y * T)) *
                      (eps * (solV S k (y * (1 - T)) - barV_eval pos k (y * (1 - T)))) := by
                dsimp [solP, barMV]; ring
              rw [hsplit]
              have hn1 := hnear_one j k ⟨hyT_pos.le, hyT_δ⟩ ⟨hy1T_pos.le, hy1T_δ⟩
              have hm_nn1 : 0 ≤ mReal j (y * T) * solV S k (y * (1 - T)) := by
                have ht_pos : 0 < tOfY (y * (1 - T)) :=
                  mul_pos (div_pos (by unfold L_r03; norm_num) r_r03_pos) hy1T_pos
                have ht_le1 : tOfY (y * (1 - T)) ≤ 1 := by
                  have h12 : tOfY (y * (1 - T)) ≤ tOfY yMax_r03 :=
                    mul_le_mul_of_nonneg_left (hy1T_δ.trans hδ₀_max)
                      (div_pos (by unfold L_r03; norm_num) r_r03_pos).le
                  have heq12 : tOfY yMax_r03 = 1 / 2 := by
                    unfold tOfY yMax_r03
                    field_simp [r_r03_pos.ne', (show L_r03 ≠ 0 by unfold L_r03; norm_num)]
                  linarith
                have hv_nn : 0 ≤ solV S k (y * (1 - T)) := by
                  unfold solV
                  simp only [not_le.mpr hy1T_pos, ↓reduceIte]
                  exact div_nonneg (mul_pos r_r03_pos (S.pos _ _ ht_pos ht_le1)).le
                    (mul_pos (bVec_r03_pos k)
                      (Real.rpow_pos_of_pos (mul_pos (by unfold L_r03; norm_num) hy1T_pos) _)).le
                exact mul_nonneg (hm_pos j (y * T)
                  ⟨hyT_pos.le, (hyT_δ.trans hδ₀_max).trans yMax_r03_bounds.2.le⟩).le hv_nn
              have hm_nn2 : 0 ≤ mReal j (y * T) * barV_eval pos j (y * T) :=
                mul_nonneg (hm_pos j (y * T)
                  ⟨hyT_pos.le, (hyT_δ.trans hδ₀_max).trans yMax_r03_bounds.2.le⟩).le
                  (barXPV_eval_bounds pos j
                    ⟨hyT_pos.le, (hyT_δ.trans hδ₀_max).trans yMax_r03_bounds.2.le⟩).2.2.1.le
              have hS1 :
                  max 0 (eps * (solV S j (y * T) - barV_eval pos j (y * T))) ≤
                    S_sup * (y * T) ^ ((4 : ℝ) / 3) := by
                have hpow : 0 < (y * T) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hyT_pos _
                rw [← div_le_iff₀ hpow]
                exact le_csSup hW_bdd ⟨j, y * T, hyT_pos, hyT_δ, rfl⟩
              have hS2 :
                  max 0 (eps * (solV S k (y * (1 - T)) - barV_eval pos k (y * (1 - T)))) ≤
                    S_sup * (y * (1 - T)) ^ ((4 : ℝ) / 3) := by
                have hpow : 0 < (y * (1 - T)) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hy1T_pos _
                rw [← div_le_iff₀ hpow]
                exact le_csSup hW_bdd ⟨k, y * (1 - T), hy1T_pos, hy1T_δ, rfl⟩
              rw [Real.mul_rpow hy0.le hT.1.le] at hS1
              rw [Real.mul_rpow hy0.le (sub_pos.mpr hT.2).le] at hS2
              calc
                (mReal j (y * T) * solV S k (y * (1 - T))) *
                    (eps * (solV S j (y * T) - barV_eval pos j (y * T))) +
                  (mReal j (y * T) * barV_eval pos j (y * T)) *
                    (eps * (solV S k (y * (1 - T)) - barV_eval pos k (y * (1 - T))))
                  ≤ (mReal j (y * T) * solV S k (y * (1 - T))) *
                      max 0 (eps * (solV S j (y * T) - barV_eval pos j (y * T))) +
                    (mReal j (y * T) * barV_eval pos j (y * T)) *
                      max 0 (eps * (solV S k (y * (1 - T)) - barV_eval pos k (y * (1 - T)))) :=
                    add_le_add
                      (mul_le_mul_of_nonneg_left (le_max_right _ _) hm_nn1)
                      (mul_le_mul_of_nonneg_left (le_max_right _ _) hm_nn2)
                _ ≤ (1 + η) * (S_sup * (y ^ ((4 : ℝ) / 3) * T ^ ((4 : ℝ) / 3))) +
                    (1 + η) * (S_sup * (y ^ ((4 : ℝ) / 3) * (1 - T) ^ ((4 : ℝ) / 3))) :=
                    add_le_add
                      (mul_le_mul hn1.1 hS1 (le_max_left _ _) (by positivity))
                      (mul_le_mul hn1.2 hS2 (le_max_left _ _) (by positivity))
                _ = (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                      (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) := by ring
            have hlin_beta :
                eps * (betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S j (y * T) * solV S k (y * (1 - T))) -
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T)))) =
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => eps * (solP pos S j (y * T) * solV S k (y * (1 - T)) -
                    barMV j (y * T) * barV_eval pos k (y * (1 - T)))) := by
              unfold betaExpect
              have hfn :
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      (eps * (solP pos S j (y * T) * solV S k (y * (1 - T)) -
                        barMV j (y * T) * barV_eval pos k (y * (1 - T))))) =
                  fun T : ℝ =>
                    eps * ((T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                        (solP pos S j (y * T) * solV S k (y * (1 - T)))) -
                      (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                        (barMV j (y * T) * barV_eval pos k (y * (1 - T))))) := by
                ext T; ring
              rw [hfn, integral_const_mul, integral_sub hintA hintB]
              ring
            have hscale_beta :
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                    (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))) =
                (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) := by
              unfold betaExpect
              have hfn :
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                        (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)))) =
                  fun T : ℝ =>
                    ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3))) *
                      (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                        (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))) := by
                ext T; ring
              rw [hfn, integral_const_mul]
              ring
            have hintLHS :
                IntegrableOn
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      (eps * (solP pos S j (y * T) * solV S k (y * (1 - T)) -
                        barMV j (y * T) * barV_eval pos k (y * (1 - T)))))
                  (Ioo (0 : ℝ) 1) volume :=
              (show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from (hintA.sub hintB).const_mul eps).congr_fun
                (fun T _ => by dsimp; ring) measurableSet_Ioo
            have hintRHS :
                IntegrableOn
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                        (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))))
                  (Ioo (0 : ℝ) 1) volume :=
              (show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from
                hintC.const_mul ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)))).congr_fun
                (fun T _ => by dsimp; ring) measurableSet_Ioo
            rw [hlin_beta]
            refine (betaExpect_mono (beta_q_pos j) (alpha_q_pos k) hintLHS hintRHS hpw).trans ?_
            rw [hscale_beta]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine betaExpect_four_thirds_le ?_ ?_ ?_ ?_
            · fin_cases j <;> norm_num
            · fin_cases j <;> norm_num
            · fin_cases k <;> norm_num
            · fin_cases k <;> norm_num
          have hd_cases : dShift true j k = 0 ∨ dShift true j k = 2 := by
            fin_cases j <;> fin_cases k <;> decide
          rcases hd_cases with hd0 | hd2
          · simp only [hd0, ↓reduceIte, pow_zero, mul_one]
            calc
              eps * (((cMat_q j k : ℚ) : ℝ) * betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => solP pos S j (y * T) * solV S k (y * (1 - T))) -
                ((cMat_q j k : ℚ) : ℝ) * betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T))))
                = ((cMat_q j k : ℚ) : ℝ) *
                    (eps * (betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                        (fun T => solP pos S j (y * T) * solV S k (y * (1 - T))) -
                      betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                        (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T))))) := by ring
              _ ≤ ((cMat_q j k : ℚ) : ℝ) *
                    ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) * (51 / 52 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hexp_diff hc_pos
              _ = _ := by ring
          · simp only [hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
            have hLy_sq : (L_r03 * y) ^ 2 ≤ η := by
              calc
                (L_r03 * y) ^ 2 ≤ (L_r03 * δ₀) ^ 2 :=
                  pow_le_pow_left₀ hLy_nn
                    (mul_le_mul_of_nonneg_left hyδ (by unfold L_r03; norm_num)) 2
                _ ≤ η := hLδ_sq
            calc
              eps * (((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ 2 *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S j (y * T) * solV S k (y * (1 - T))) -
                ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ 2 *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T))))
                = ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ 2 *
                    (eps * (betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                        (fun T => solP pos S j (y * T) * solV S k (y * (1 - T))) -
                      betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                        (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T))))) := by ring
              _ ≤ (((cMat_q j k : ℚ) : ℝ) * η) *
                    ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) * (51 / 52 : ℝ)) := by
                  have h1 := mul_le_mul_of_nonneg_left hexp_diff
                    (mul_nonneg hc_pos (sq_nonneg (L_r03 * y)))
                  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
                  exact mul_le_mul_of_nonneg_left hLy_sq hc_pos
              _ = _ := by ring
        · simp [hmod]
      have hstep_j : ∀ j : Fin 3,
          eps * ((∑ k : Fin 3,
              if (j.val + k.val) % 3 = l.val then
                ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S j (y * T) * solV S k (y * (1 - T)))
              else 0) -
            (∑ k : Fin 3,
              if (j.val + k.val) % 3 = l.val then
                ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => barMV j (y * T) * barV_eval pos k (y * (1 - T)))
              else 0)) ≤
          ∑ k : Fin 3,
            (if (j.val + k.val) % 3 = l.val then
              (if dShift true j k = 0 then ((cMat_q j k : ℚ) : ℝ) * (1 + η) * (51 / 52 : ℝ)
               else ((cMat_q j k : ℚ) : ℝ) * η * (1 + η) * (51 / 52 : ℝ))
            else 0) * (S_sup * y ^ ((4 : ℝ) / 3)) := by
        intro j
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hterm_bound j k
      refine (Finset.sum_le_sum fun j _ => hstep_j j).trans ?_
      simp_rw [← Finset.sum_mul]
      rw [mul_assoc (996 / 1000 : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hS_nonneg hy_pow_pos.le)
      dsimp [η]
      fin_cases l <;>
        · simp only [Fin.sum_univ_three]
          dsimp [dShift]
          norm_num
    have hS_zero : S_sup = 0 := by linarith
    intro l y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · have hv0 : solV S l 0 = 1 := by simp [solV]
      have hbv0 : barV_eval pos l 0 = 1 := by
        unfold barV_eval barV_q; simp [Finset.sum_range_succ]
      simp [hv0, hbv0]
    · have hpow_pos : 0 < y ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hy0 _
      have hmem : max 0 (eps * (solV S l y - barV_eval pos l y)) / y ^ ((4 : ℝ) / 3) ≤ S_sup :=
        le_csSup hW_bdd ⟨l, y, hy0, hy.2, rfl⟩
      rw [hS_zero, div_le_iff₀ hpow_pos, zero_mul] at hmem
      exact (le_max_right _ _).trans hmem
  -- Step 3: First-contact extension from `[0, δ₀]` to `[0, yMax_r03]` (`R03` L177–178).
  obtain ⟨δ₀, hδ₀_pos, hδ₀_max, hδ₀_le⟩ := hnear_zero
  let g_comp : Fin 3 → ℝ → ℝ := fun l y => eps * (solV S l y - barV_eval pos l y)
  let φ : ℝ → ℝ := fun y => max (g_comp 0 y) (max (g_comp 1 y) (g_comp 2 y))
  have hg_le_φ : ∀ (l : Fin 3) (y : ℝ), g_comp l y ≤ φ y := by
    intro l y
    rcases fin3_cases l with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hφ_cont : ContinuousOn φ (Icc 0 yMax_r03) := by
    have hgc : ∀ l : Fin 3, ContinuousOn (g_comp l) (Icc 0 yMax_r03) := fun l => by
      have hc_bar : Continuous (barV_eval pos l) := by
        unfold barV_eval
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
      exact continuousOn_const.mul ((continuousOn_solV pos heps S l).sub hc_bar.continuousOn)
    exact fun y hy => (hgc 0 y hy).max ((hgc 1 y hy).max (hgc 2 y hy))
  have hV_all : ∀ y ∈ Icc 0 yMax_r03, φ y ≤ 0 := by
    let G : Set ℝ := { y ∈ Icc 0 yMax_r03 | ∀ w ∈ Icc 0 y, φ w ≤ 0 }
    have hδ_in_G : δ₀ ∈ G := by
      refine ⟨⟨hδ₀_pos.le, hδ₀_max⟩, fun w hw => ?_⟩
      exact max_le (hδ₀_le 0 hw) (max_le (hδ₀_le 1 hw) (hδ₀_le 2 hw))
    have hG_ne : G.Nonempty := ⟨δ₀, hδ_in_G⟩
    have hG_bdd : BddAbove G := ⟨yMax_r03, fun y hy => hy.1.2⟩
    let y_star : ℝ := sSup G
    have hy_star_ge : δ₀ ≤ y_star := le_csSup hG_bdd hδ_in_G
    have hy_star_le : y_star ≤ yMax_r03 := csSup_le hG_ne fun y hy => hy.1.2
    have hy_star_pos : 0 < y_star := lt_of_lt_of_le hδ₀_pos hy_star_ge
    -- Show `y_star ∈ G` by continuity of `φ` at `y_star`:
    have hy_star_in_G : y_star ∈ G := by
      refine ⟨⟨hy_star_pos.le, hy_star_le⟩, fun w hw => ?_⟩
      rcases lt_or_eq_of_le hw.2 with hw_lt | rfl
      · obtain ⟨y_g, hy_g, hwy⟩ := exists_lt_of_lt_csSup hG_ne hw_lt
        exact hy_g.2 w ⟨hw.1, hwy.le⟩
      · by_contra hpos
        have hpos' : 0 < φ y_star := not_le.mp hpos
        obtain ⟨r, hr_pos, hr_close⟩ :=
          Metric.tendsto_nhdsWithin_nhds.mp
            (hφ_cont y_star ⟨hy_star_pos.le, hy_star_le⟩) (φ y_star / 2) (half_pos hpos')
        have hlt_sup : y_star - min r (y_star / 2) < y_star :=
          sub_lt_self y_star (lt_min hr_pos (half_pos hy_star_pos))
        obtain ⟨y_g, hy_g, hyg_gt⟩ := exists_lt_of_lt_csSup hG_ne hlt_sup
        have hdist : dist y_g y_star < r := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hG_bdd hy_g))]
          linarith [min_le_left r (y_star / 2)]
        have hφ_close := hr_close hy_g.1 hdist
        rw [Real.dist_eq] at hφ_close
        have hφ_yg_pos : 0 < φ y_g := by linarith [(abs_lt.mp hφ_close).1]
        have hφ_yg_le : φ y_g ≤ 0 := hy_g.2 y_g ⟨hy_g.1.1, le_rfl⟩
        linarith
    -- Now prove `y_star = yMax_r03`! If `y_star < yMax_r03`, then `φ y_star < 0`, extending `G`!
    have hy_star_eq : y_star = yMax_r03 := by
      by_contra hne
      have hy_lt : y_star < yMax_r03 := lt_of_le_of_ne hy_star_le hne
      have hφ_neg : φ y_star < 0 := by
        have hl_neg : ∀ l : Fin 3, g_comp l y_star < 0 := by
          intro l
          dsimp [g_comp]
          rw [solV_eq_betaOpReal pos heps S l hy_star_pos hy_star_le]
          have hy_Icc1 : y_star ∈ Icc (0 : ℝ) 1 :=
            ⟨hy_star_pos.le, hy_star_le.trans yMax_r03_bounds.2.le⟩
          have hres := hres_barMV l y_star hy_Icc1
          have hdiff_nonpos :
              eps * (betaOpReal true (solP pos S) (solV S) l y_star -
                betaOpReal true barMV (barV_eval pos) l y_star) ≤ 0 := by
            unfold betaOpReal
            simp only [↓reduceIte]
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_nonpos fun j _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_nonpos fun k _ => ?_
            by_cases hmod : (j.val + k.val) % 3 = l.val
            · simp only [hmod, ↓reduceIte]
              have hc_nn : 0 ≤ ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y_star) ^ dShift true j k := by
                have hc0 : (0 : ℝ) ≤ (cMat_q j k : ℝ) := by fin_cases j <;> fin_cases k <;> norm_num
                exact mul_nonneg hc0
                  (pow_nonneg (mul_nonneg (by unfold L_r03; norm_num) hy_star_pos.le) _)
              have hcontA : ContinuousOn
                  (fun T : ℝ => solP pos S j (y_star * T) * solV S k (y_star * (1 - T)))
                  (Icc (0 : ℝ) 1) := by
                have hm1 : MapsTo (fun T : ℝ => y_star * T) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
                  fun T hT => ⟨mul_nonneg hy_star_pos.le hT.1,
                    (mul_le_of_le_one_right hy_star_pos.le hT.2).trans hy_star_le⟩
                have hm2 : MapsTo (fun T : ℝ => y_star * (1 - T)) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
                  fun T hT => ⟨mul_nonneg hy_star_pos.le (sub_nonneg.mpr hT.2),
                    (mul_le_of_le_one_right hy_star_pos.le (sub_le_self 1 hT.1)).trans hy_star_le⟩
                exact ((continuousOn_solP pos heps S j).comp
                  (continuous_const.mul continuous_id).continuousOn hm1).mul
                  ((continuousOn_solV pos heps S k).comp
                    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn hm2)
              obtain ⟨BA, hBA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA
              have hintA := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
                ((hcontA.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
                (fun T hT => by simpa [Real.norm_eq_abs] using hBA T (Ioo_subset_Icc_self hT))
              have hcontB : ContinuousOn
                  (fun T : ℝ => barMV j (y_star * T) * barV_eval pos k (y_star * (1 - T)))
                  (Icc (0 : ℝ) 1) := by
                have hm1 : MapsTo (fun T : ℝ => y_star * T) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
                  fun T hT => ⟨mul_nonneg hy_star_pos.le hT.1,
                    (mul_le_of_le_one_right hy_star_pos.le hT.2).trans hy_Icc1.2⟩
                have hc_barV : ∀ r : Fin 3, Continuous (barV_eval pos r) := fun r => by
                  unfold barV_eval
                  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
                exact (((hm_cont j).comp (continuous_const.mul continuous_id).continuousOn hm1).mul
                  ((hc_barV j).comp (continuous_const.mul continuous_id)).continuousOn).mul
                  ((hc_barV k).comp
                    (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
              obtain ⟨BB, hBB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontB
              have hintB := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
                ((hcontB.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
                (fun T hT => by simpa [Real.norm_eq_abs] using hBB T (Ioo_subset_Icc_self hT))
              unfold betaExpect
              have hexp_pull :
                  eps * (((cMat_q j k : ℚ) : ℝ) * (L_r03 * y_star) ^ dShift true j k *
                      ((Real.Gamma ((beta_q j : ℝ) + (alpha_q k : ℝ)) /
                          (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k : ℝ))) *
                        ∫ T in Ioo (0 : ℝ) 1,
                          T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                            (solP pos S j (y_star * T) * solV S k (y_star * (1 - T)))) -
                    ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y_star) ^ dShift true j k *
                      ((Real.Gamma ((beta_q j : ℝ) + (alpha_q k : ℝ)) /
                          (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k : ℝ))) *
                        ∫ T in Ioo (0 : ℝ) 1,
                          T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                            (barMV j (y_star * T) * barV_eval pos k (y_star * (1 - T))))) =
                  ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y_star) ^ dShift true j k *
                    (Real.Gamma ((beta_q j : ℝ) + (alpha_q k : ℝ)) /
                      (Real.Gamma (beta_q j : ℝ) * Real.Gamma (alpha_q k : ℝ))) *
                    (eps * ((∫ T in Ioo (0 : ℝ) 1,
                        T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                          (solP pos S j (y_star * T) * solV S k (y_star * (1 - T)))) -
                      ∫ T in Ioo (0 : ℝ) 1,
                        T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                          (barMV j (y_star * T) * barV_eval pos k (y_star * (1 - T))))) := by ring
              rw [hexp_pull]
              refine mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg hc_nn (betaNorm_pos (beta_q_pos j) (alpha_q_pos k)).le) ?_
              rw [← integral_sub hintA hintB, ← integral_const_mul]
              refine setIntegral_nonpos measurableSet_Ioo fun T hT => ?_
              have hyT : y_star * T ∈ Icc 0 y_star :=
                ⟨mul_nonneg hy_star_pos.le hT.1.le, mul_le_of_le_one_right hy_star_pos.le hT.2.le⟩
              have hy1T : y_star * (1 - T) ∈ Icc 0 y_star :=
                ⟨mul_nonneg hy_star_pos.le (sub_nonneg.mpr hT.2.le),
                  mul_le_of_le_one_right hy_star_pos.le (sub_le_self 1 hT.1.le)⟩
              have hle1 : eps * (solV S j (y_star * T) - barV_eval pos j (y_star * T)) ≤ 0 :=
                (hg_le_φ j (y_star * T)).trans (hy_star_in_G.2 _ hyT)
              have hle2 :
                  eps * (solV S k (y_star * (1 - T)) - barV_eval pos k (y_star * (1 - T))) ≤ 0 :=
                (hg_le_φ k (y_star * (1 - T))).trans (hy_star_in_G.2 _ hy1T)
              have hsolV_nn : 0 ≤ solV S k (y_star * (1 - T)) := by
                have hpos_arg : 0 < y_star * (1 - T) := mul_pos hy_star_pos (sub_pos.mpr hT.2)
                unfold solV
                simp only [not_le.mpr hpos_arg, ↓reduceIte]
                have ht0 : 0 < tOfY (y_star * (1 - T)) :=
                  mul_pos (div_pos (by unfold L_r03; norm_num) r_r03_pos) hpos_arg
                have ht1 : tOfY (y_star * (1 - T)) ≤ 1 := by
                  have h12 : tOfY (y_star * (1 - T)) ≤ tOfY yMax_r03 :=
                    mul_le_mul_of_nonneg_left (hy1T.2.trans hy_star_le)
                      (div_pos (by unfold L_r03; norm_num) r_r03_pos).le
                  have heq12 : tOfY yMax_r03 = 1 / 2 := by
                    unfold tOfY yMax_r03
                    field_simp [r_r03_pos.ne', (show L_r03 ≠ 0 by unfold L_r03; norm_num)]
                  linarith
                exact div_nonneg (mul_pos r_r03_pos (S.pos _ _ ht0 ht1)).le
                  (mul_pos (bVec_r03_pos k)
                    (Real.rpow_pos_of_pos (mul_pos (by unfold L_r03; norm_num) hpos_arg) _)).le
              have hbarV_nn : 0 ≤ barV_eval pos j (y_star * T) :=
                (barXPV_eval_bounds pos j
                  ⟨hyT.1, (hyT.2.trans hy_star_le).trans yMax_r03_bounds.2.le⟩).2.2.1.le
              have hm_nn : 0 ≤ mReal j (y_star * T) :=
                (hm_pos j (y_star * T)
                  ⟨hyT.1, (hyT.2.trans hy_star_le).trans yMax_r03_bounds.2.le⟩).le
              have hsplit :
                  eps * (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      (solP pos S j (y_star * T) * solV S k (y_star * (1 - T))) -
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      (barMV j (y_star * T) * barV_eval pos k (y_star * (1 - T)))) =
                  (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1)) *
                    ((mReal j (y_star * T) * solV S k (y_star * (1 - T))) *
                        (eps * (solV S j (y_star * T) - barV_eval pos j (y_star * T))) +
                      (mReal j (y_star * T) * barV_eval pos j (y_star * T)) *
                        (eps * (solV S k (y_star * (1 - T)) -
                          barV_eval pos k (y_star * (1 - T))))) := by
                dsimp [solP, barMV]; ring
              rw [hsplit]
              exact mul_nonpos_of_nonneg_of_nonpos (betaWeight_nonneg hT)
                (add_nonpos
                  (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm_nn hsolV_nn) hle1)
                  (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm_nn hbarV_nn) hle2))
            · simp [hmod]
          have hsq_pos : 0 < (122 / 100000 : ℝ) * y_star ^ 2 := by positivity
          linarith
        exact max_lt (hl_neg 0) (max_lt (hl_neg 1) (hl_neg 2))
      -- Since `φ y_star < 0` and `φ` is continuous on `Icc 0 yMax_r03`, `φ ≤ 0` on `[y_star, y_star + r']`:
      obtain ⟨r, hr_pos, hr_close⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp
          (hφ_cont y_star ⟨hy_star_pos.le, hy_star_le⟩) ((-φ y_star) / 2)
          (half_pos (neg_pos.mpr hφ_neg))
      let step := min (r / 2) (yMax_r03 - y_star)
      have hstep_pos : 0 < step := lt_min (half_pos hr_pos) (sub_pos.mpr hy_lt)
      have hext_in_G : y_star + step ∈ G := by
        refine ⟨⟨by linarith, by linarith [min_le_right (r / 2) (yMax_r03 - y_star)]⟩,
          fun w hw => ?_⟩
        rcases le_or_gt w y_star with hle | hgt
        · exact hy_star_in_G.2 w ⟨hw.1, hle⟩
        · have hw_Icc : w ∈ Icc 0 yMax_r03 :=
            ⟨hw.1, hw.2.trans (by linarith [min_le_right (r / 2) (yMax_r03 - y_star)])⟩
          have hdist : dist w y_star < r := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
            have hstep_le : step ≤ r / 2 := min_le_left _ _
            linarith [hw.2]
          have hc := hr_close hw_Icc hdist
          rw [Real.dist_eq] at hc
          linarith [(abs_lt.mp hc).2]
      have hle_sup : y_star + step ≤ y_star := le_csSup hG_bdd hext_in_G
      linarith
    rw [hy_star_eq] at hy_star_in_G
    exact hy_star_in_G.2
  intro l y hy
  have hV : eps * (solV S l y - barV_eval pos l y) ≤ 0 :=
    (hg_le_φ l y).trans (hV_all y hy)
  refine ⟨hV, ?_⟩
  have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans yMax_r03_bounds.2.le⟩
  have hm_nn : 0 ≤ mReal l y := (hm_pos l y hy1).le
  have hp_vs_m := hbarP_vs_barMV l y hy1
  have hsplit :
      eps * (solP pos S l y - barP_eval pos l y) =
        mReal l y * (eps * (solV S l y - barV_eval pos l y)) +
          eps * (barMV l y - barP_eval pos l y) := by
    dsimp [solP, barMV]; ring
  rw [hsplit]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm_nn hV) hp_vs_m

/-! ## 5. Neumann Series Solution `Z` of `(1 - t) Z = H + H * Z` and Integral `(A)` (`R03` L63–72) -/

/-- Continuous extension `H_ext` of `volterraKernel eps S.g` to `[0, 1/2]` (`0` outside `[0, 1/2]`). -/
noncomputable def kernelExt {eps D : ℝ} (pos : Bool) (S : VolterraSolution eps D)
    (l : ZMod 3) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 / 2 then
    let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
    bVec_r03 j * (r_r03 * t) ^ ((beta_q j : ℝ) - 1) * solP pos S j (yOfT t)
  else 0

lemma kernelExt_eq_volterraKernel {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (l : ZMod 3) {t : ℝ} (ht : t ≠ 0) :
    kernelExt pos S l t = volterraKernel eps S.g l t := by
  unfold kernelExt
  by_cases hmem : 0 ≤ t ∧ t ≤ 1 / 2
  · have ht_pos : 0 < t := lt_of_le_of_ne hmem.1 (Ne.symm ht)
    simp only [hmem]
    let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
    have hjl : (j.val : ZMod 3) = l := ZMod.natCast_zmod_val l
    have h := volterraKernel_eq_bVec_mul_solP pos heps S j ht_pos hmem.2
    rw [hjl] at h
    exact h.symm
  · simp only [hmem, ↓reduceIte]
    unfold volterraKernel
    have hnot : ¬ (0 < t ∧ t ≤ 1 / 2) := fun hc => hmem ⟨hc.1.le, hc.2⟩
    simp only [hnot, ↓reduceIte]

private lemma continuousOn_bVec_rpow (j : Fin 3) :
    ContinuousOn (fun t : ℝ => bVec_r03 j * (r_r03 * t) ^ ((beta_q j : ℝ) - 1))
      (Icc (0 : ℝ) (1 / 2)) := by
  rcases fin3_cases j with rfl | rfl | rfl
  · have hb0 : (beta_q 0 : ℝ) - 1 = 0 := by norm_num
    have hfn : (fun t : ℝ => bVec_r03 0 * (r_r03 * t) ^ ((beta_q 0 : ℝ) - 1)) =
        fun _ => bVec_r03 0 := by ext t; rw [hb0, Real.rpow_zero, mul_one]
    rw [hfn]; exact continuousOn_const
  · have hb1 : (beta_q 1 : ℝ) - 1 = 2 / 3 := by norm_num
    refine continuousOn_const.mul
      (((continuous_const.mul continuous_id).continuousOn).rpow_const fun _ _ => Or.inr ?_)
    rw [hb1]; norm_num
  · have hb2 : (beta_q 2 : ℝ) - 1 = 4 / 3 := by norm_num
    refine continuousOn_const.mul
      (((continuous_const.mul continuous_id).continuousOn).rpow_const fun _ _ => Or.inr ?_)
    rw [hb2]; norm_num

lemma continuousOn_kernelExt {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (l : ZMod 3) :
    ContinuousOn (kernelExt pos S l) (Icc (0 : ℝ) (1 / 2)) := by
  let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
  have hmaps_y : MapsTo yOfT (Icc (0 : ℝ) (1 / 2)) (Icc 0 yMax_r03) := by
    intro t ht
    unfold yOfT yMax_r03
    have hpos : 0 < r_r03 / L_r03 := div_pos r_r03_pos (by unfold L_r03; norm_num)
    refine ⟨mul_nonneg hpos.le ht.1, ?_⟩
    have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ht.2 hpos.le
  have hcont_P : ContinuousOn (fun t : ℝ => solP pos S j (yOfT t)) (Icc (0 : ℝ) (1 / 2)) :=
    (continuousOn_solP pos heps S j).comp (continuous_const.mul continuous_id).continuousOn hmaps_y
  refine ((continuousOn_bVec_rpow j).mul hcont_P).congr fun t ht => ?_
  unfold kernelExt
  have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
  simp only [hht, and_self, ↓reduceIte]
  rfl

lemma kernelExt_nonneg_and_bdd {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) :
    ∃ M_H : ℝ, 0 ≤ M_H ∧ ∀ (l : ZMod 3) (t : ℝ),
      0 ≤ kernelExt pos S l t ∧ kernelExt pos S l t ≤ M_H ∧
      0 ≤ volterraKernel eps S.g l t ∧ volterraKernel eps S.g l t ≤ M_H := by
  have hb0 := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_kernelExt pos heps S 0)
  have hb1 := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_kernelExt pos heps S 1)
  have hb2 := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_kernelExt pos heps S 2)
  rcases hb0 with ⟨B0, hB0⟩
  rcases hb1 with ⟨B1, hB1⟩
  rcases hb2 with ⟨B2, hB2⟩
  let M_H : ℝ := max 0 (max B0 (max B1 B2))
  refine ⟨M_H, le_max_left _ _, fun l t => ?_⟩
  have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
  have hnn : 0 ≤ kernelExt pos S l t := by
    unfold kernelExt
    split_ifs with hmem
    · let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
      have hy_le1 : yOfT t ≤ 1 := by
        have h : yOfT t ≤ yMax_r03 := by
          unfold yOfT yMax_r03
          have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
          have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hmem.2 hpos
        exact h.trans yMax_r03_bounds.2.le
      have hy_nn : 0 ≤ yOfT t := mul_nonneg (div_pos r_r03_pos hL_pos).le hmem.1
      have hP_nn : 0 ≤ solP pos S j (yOfT t) := by
        unfold solP solV
        refine mul_nonneg (inv_pos.mpr (invM_pos pos j ⟨hy_nn, hy_le1⟩)).le ?_
        split_ifs with hy0
        · norm_num
        · have hy_pos : 0 < yOfT t := not_le.mp hy0
          have ht_pos : 0 < t := by
            unfold yOfT at hy_pos
            exact pos_of_mul_pos_right hy_pos (div_pos r_r03_pos hL_pos).le
          rw [tOfY_yOfT]
          exact div_nonneg
            (mul_pos r_r03_pos (S.pos (j.val : ZMod 3) t ht_pos (by linarith [hmem.2]))).le
            (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos (mul_pos hL_pos hy_pos) _)).le
      exact mul_nonneg
        (mul_nonneg (bVec_r03_pos j).le
          (Real.rpow_nonneg (mul_nonneg r_r03_pos.le hmem.1) _))
        hP_nn
    · exact le_rfl
  have hle : kernelExt pos S l t ≤ M_H := by
    by_cases hmem : t ∈ Icc (0 : ℝ) (1 / 2)
    · rcases zmod3_cases l with rfl | rfl | rfl
      · exact (le_of_norm_le (hB0 t hmem)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (le_of_norm_le (hB1 t hmem)).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · exact (le_of_norm_le (hB2 t hmem)).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · unfold kernelExt
      have hnot : ¬ (0 ≤ t ∧ t ≤ 1 / 2) := hmem
      simp only [hnot, ↓reduceIte]
      exact le_max_left _ _
  by_cases ht0 : t = 0
  · subst ht0
    have hv0 : volterraKernel eps S.g l 0 = 0 := by simp [volterraKernel]
    rw [hv0]
    exact ⟨hnn, hle, le_rfl, le_max_left _ _⟩
  · rw [← kernelExt_eq_volterraKernel pos heps S l ht0]
    exact ⟨hnn, hle, hnn, hle⟩

/-- Continuity on `[0, 1/2]` of `t ↦ (u * v)_l(t)` when `u, v` are continuous on `[0, 1/2]`. -/
private lemma continuousOn_mod3Conv_Icc {u v : ZMod 3 → ℝ → ℝ}
    (hu : ∀ j, ContinuousOn (u j) (Icc (0 : ℝ) (1 / 2)))
    (hv : ∀ k, ContinuousOn (v k) (Icc (0 : ℝ) (1 / 2))) (l : ZMod 3) :
    ContinuousOn (mod3Conv u v l) (Icc (0 : ℝ) (1 / 2)) := by
  have hterm : ∀ j : ZMod 3,
      ContinuousOn (fun t : ℝ => ∫ s in Ioo 0 t, u j s * v (l - j) (t - s))
        (Icc (0 : ℝ) (1 / 2)) := by
    intro j
    -- Express `∫ s in Ioo 0 t, u j s * v (l - j) (t - s)` as `t * ∫ T in Ioo 0 1, u j (t * T) * v (l - j) (t * (1 - T))`!
    let Φ : ℝ → ℝ → ℝ := fun t T => u j (t * T) * v (l - j) (t * (1 - T))
    have hΦ_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (∫ s in Ioo 0 t, u j s * v (l - j) (t - s)) =
          t * ∫ T in Ioo (0 : ℝ) 1, Φ t T := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · rw [integral_Ioo_comp_mul_scale ht_pos]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun T _ => ?_
        dsimp [Φ]
        congr 2; ring
    refine ContinuousOn.congr (f := fun t => t * ∫ T in Ioo (0 : ℝ) 1, Φ t T) ?_ hΦ_eq
    refine continuousOn_id.mul ?_
    -- Continuity of parametric integral `t ↦ ∫ T in Ioo 0 1, Φ t T` on `[0, 1/2]` by dominated convergence:
    obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu j)
    obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv (l - j))
    let B : ℝ := |Bu| * |Bv|
    have hcont_joint : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
        (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) := by
      have hm1 : MapsTo (fun p : ℝ × ℝ => p.1 * p.2)
          (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) (1 / 2)) :=
        fun p hp => ⟨mul_nonneg hp.1.1 hp.2.1, (mul_le_of_le_one_right hp.1.1 hp.2.2).trans hp.1.2⟩
      have hm2 : MapsTo (fun p : ℝ × ℝ => p.1 * (1 - p.2))
          (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) (1 / 2)) :=
        fun p hp => ⟨mul_nonneg hp.1.1 (sub_nonneg.mpr hp.2.2),
          (mul_le_of_le_one_right hp.1.1 (sub_le_self 1 hp.2.1)).trans hp.1.2⟩
      exact ((hu j).comp (continuous_fst.mul continuous_snd).continuousOn hm1).mul
        ((hv (l - j)).comp
          (continuous_fst.mul (continuous_const.sub continuous_snd)).continuousOn hm2)
    intro t₀ ht₀
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hc : ContinuousOn (Φ t) (Icc (0 : ℝ) 1) :=
        hcont_joint.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun T hT => ⟨ht, hT⟩)
      exact (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with T hT
      have h1 : t * T ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨mul_nonneg ht.1 hT.1.le, (mul_le_of_le_one_right ht.1 hT.2.le).trans ht.2⟩
      have h2 : t * (1 - T) ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨mul_nonneg ht.1 (sub_nonneg.mpr hT.2.le),
          (mul_le_of_le_one_right ht.1 (sub_le_self 1 hT.1.le)).trans ht.2⟩
      dsimp [Φ, B]
      rw [abs_mul]
      exact mul_le_mul ((abs_le_of_norm_le (hBu _ h1)).trans (le_abs_self Bu))
        ((abs_le_of_norm_le (hBv _ h2)).trans (le_abs_self Bv))
        (abs_nonneg _) (abs_nonneg _)
    · have hB_int : IntegrableOn (fun _ : ℝ => B) (Icc (0 : ℝ) 1) volume :=
        continuousOn_const.integrableOn_Icc
      exact hB_int.mono_set (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with T hT
      have hpt : (t₀, T) ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1 :=
        ⟨ht₀, Ioo_subset_Icc_self hT⟩
      have hmaps : MapsTo (fun t : ℝ => (t, T)) (Icc (0 : ℝ) (1 / 2))
          (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) :=
        fun t ht => ⟨ht, Ioo_subset_Icc_self hT⟩
      exact ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => Φ p.1 p.2) (f := fun t : ℝ => (t, T))
        (hcont_joint (t₀, T) hpt) (continuous_id.prodMk continuous_const).continuousWithinAt hmaps
  unfold mod3Conv
  exact continuousOn_finsetSum _ fun j _ => hterm j

/-- `n`-th Neumann iterate `T^n (H_ext / (1 - t))` on `[0, 1/2]` (`0` outside `[0, 1/2]`). -/
noncomputable def neumannTerm {eps D : ℝ} (pos : Bool) (S : VolterraSolution eps D) :
    ℕ → ZMod 3 → ℝ → ℝ
  | 0, l, t => if 0 ≤ t ∧ t ≤ 1 / 2 then kernelExt pos S l t / (1 - t) else 0
  | n + 1, l, t =>
      if 0 ≤ t ∧ t ≤ 1 / 2 then
        mod3Conv (kernelExt pos S) (neumannTerm pos S n) l t / (1 - t)
      else 0

/-- Full Neumann series solution `Z = ∑_{n ≥ 0} neumannTerm n` on `[0, 1/2]`. -/
noncomputable def solZ {eps D : ℝ} (pos : Bool) (S : VolterraSolution eps D)
    (l : ZMod 3) (t : ℝ) : ℝ :=
  ∑' n : ℕ, neumannTerm pos S n l t

lemma neumannTerm_props {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) {M_H : ℝ} (hMH_nn : 0 ≤ M_H)
    (hMH : ∀ l t, 0 ≤ kernelExt pos S l t ∧ kernelExt pos S l t ≤ M_H) :
    ∀ n : ℕ,
      (∀ l : ZMod 3, ContinuousOn (neumannTerm pos S n l) (Icc (0 : ℝ) (1 / 2))) ∧
      (∀ (l : ZMod 3) (t : ℝ), 0 ≤ neumannTerm pos S n l t) ∧
      (∀ (l : ZMod 3) {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) →
        neumannTerm pos S n l t ≤
          (2 * M_H) * ((6 * M_H * t) ^ n / (Nat.factorial n : ℝ))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun l => ?_, fun l t => ?_, fun l {t} ht => ?_⟩
    · refine ((continuousOn_kernelExt pos heps S l).div
        ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        (fun t ht => by dsimp; linarith [ht.2])).congr
        fun t ht => by
          unfold neumannTerm
          have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
          simp only [hht, and_self, ↓reduceIte]; rfl
    · unfold neumannTerm
      split_ifs with ht
      · exact div_nonneg (hMH l t).1 (by linarith [ht.2])
      · exact le_rfl
    · unfold neumannTerm
      have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
      simp only [hht, and_self, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one]
      have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      calc
        kernelExt pos S l t / (1 - t) ≤ M_H / (1 / 2 : ℝ) :=
          div_le_div₀ hMH_nn (hMH l t).2 (by norm_num) h1t
        _ = 2 * M_H := by ring
  | succ m ihm =>
    rcases ihm with ⟨hcont_m, hnn_m, hbd_m⟩
    have hconv_cont : ∀ l : ZMod 3,
        ContinuousOn (mod3Conv (kernelExt pos S) (neumannTerm pos S m) l) (Icc (0 : ℝ) (1 / 2)) :=
      fun l => continuousOn_mod3Conv_Icc (continuousOn_kernelExt pos heps S) hcont_m l
    refine ⟨fun l => ?_, fun l t => ?_, fun l {t} ht => ?_⟩
    · refine ((hconv_cont l).div ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        (fun t ht => by dsimp; linarith [ht.2])).congr fun t ht => by
          unfold neumannTerm
          have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
          simp only [hht, and_self, ↓reduceIte]; rfl
    · unfold neumannTerm
      split_ifs with ht
      · refine div_nonneg ?_ (by linarith [ht.2])
        unfold mod3Conv
        refine Finset.sum_nonneg fun j _ =>
          setIntegral_nonneg measurableSet_Ioo fun s hs =>
            mul_nonneg (hMH j s).1 (hnn_m (l - j) (t - s))
      · exact le_rfl
    · unfold neumannTerm
      have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
      simp only [hht, and_self, ↓reduceIte]
      have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      -- Bound `mod3Conv` by `3 * M_H * (2 * M_H) * (6 * M_H)^m / m! * (t^{m+1} / (m+1))`:
      have hconv_le :
          mod3Conv (kernelExt pos S) (neumannTerm pos S m) l t ≤
            M_H * ((6 * M_H * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
        unfold mod3Conv
        have hterm_le : ∀ j : ZMod 3,
            (∫ s in Ioo 0 t, kernelExt pos S j s * neumannTerm pos S m (l - j) (t - s)) ≤
              (1 / 3 : ℝ) * (M_H * ((6 * M_H * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) := by
          intro j
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp
          · have hint_lhs :
                IntegrableOn
                  (fun s : ℝ => kernelExt pos S j s * neumannTerm pos S m (l - j) (t - s))
                  (Ioo 0 t) volume := by
              have hsub : Icc 0 t ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc_right ht.2
              have hc : ContinuousOn
                  (fun s : ℝ => kernelExt pos S j s * neumannTerm pos S m (l - j) (t - s))
                  (Icc 0 t) :=
                ((continuousOn_kernelExt pos heps S j).mono hsub).mul
                  ((hcont_m (l - j)).comp (continuous_const.sub continuous_id).continuousOn
                    fun s hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩)
              exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
            let C_m : ℝ := M_H * (2 * M_H) * (6 * M_H) ^ m / (Nat.factorial m : ℝ)
            have hC_nn : 0 ≤ C_m := by dsimp [C_m]; positivity
            have hint_rhs :
                IntegrableOn (fun s : ℝ => C_m * (t - s) ^ m) (Ioo 0 t) volume :=
              (((continuous_const.sub continuous_id).pow m).const_mul C_m).integrableOn_Icc.mono_set
                Ioo_subset_Icc_self
            have hmono :
                (∫ s in Ioo 0 t, kernelExt pos S j s * neumannTerm pos S m (l - j) (t - s)) ≤
                  ∫ s in Ioo 0 t, C_m * (t - s) ^ m := by
              refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs => ?_
              have hts : t - s ∈ Icc (0 : ℝ) (1 / 2) :=
                ⟨sub_nonneg.mpr hs.2.le, (sub_le_self t hs.1.le).trans ht.2⟩
              have hb := hbd_m (l - j) hts
              calc
                kernelExt pos S j s * neumannTerm pos S m (l - j) (t - s)
                  ≤ M_H * ((2 * M_H) * ((6 * M_H * (t - s)) ^ m / (Nat.factorial m : ℝ))) :=
                    mul_le_mul (hMH j s).2 hb (hnn_m _ _) hMH_nn
                _ = C_m * (t - s) ^ m := by dsimp [C_m]; rw [mul_pow]; ring
            have hrhs_eval :
                (∫ s in Ioo 0 t, C_m * (t - s) ^ m) =
                  C_m * (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le ht_pos.le]
              have hrefl :=
                intervalIntegral.integral_comp_sub_mul (fun u : ℝ => u ^ m) one_ne_zero t
                  (a := 0) (b := t)
              simp only [one_mul, inv_one, one_smul, sub_self, sub_zero] at hrefl
              rw [hrefl, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
              push_cast
              rfl
            refine hmono.trans_eq ?_
            rw [hrhs_eval]
            dsimp [C_m]
            have hfm : (Nat.factorial m : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
            field_simp [hfm, hm1]
            ring
        have hcard : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
        calc
          (∑ j : ZMod 3, ∫ s in Ioo 0 t,
              kernelExt pos S j s * neumannTerm pos S m (l - j) (t - s))
            ≤ ∑ _j : ZMod 3,
                (1 / 3 : ℝ) * (M_H * ((6 * M_H * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) :=
              Finset.sum_le_sum fun j _ => hterm_le j
          _ = M_H * ((6 * M_H * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      have ht0 : 0 ≤ t := ht.1
      calc
        mod3Conv (kernelExt pos S) (neumannTerm pos S m) l t / (1 - t)
          ≤ (M_H * ((6 * M_H * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hconv_le (by norm_num) h1t
        _ = (2 * M_H) * ((6 * M_H * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring

/-- Continuity, nonnegativity, and resolvent equation `(1 - t) Z = H_ext + H * Z` on `[0, 1/2]`. -/
lemma solZ_resolvent_eq {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) :
    (∀ l : ZMod 3, ContinuousOn (solZ pos S l) (Icc (0 : ℝ) (1 / 2))) ∧
    (∀ (l : ZMod 3) (t : ℝ), 0 ≤ solZ pos S l t) ∧
    (∀ (l : ZMod 3) {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) →
      (1 - t) * solZ pos S l t =
        kernelExt pos S l t + mod3Conv (volterraKernel eps S.g) (solZ pos S) l t) := by
  obtain ⟨M_H, hMH_nn, hMH_all⟩ := kernelExt_nonneg_and_bdd pos heps S
  have hMH : ∀ l t, 0 ≤ kernelExt pos S l t ∧ kernelExt pos S l t ≤ M_H :=
    fun l t => ⟨(hMH_all l t).1, (hMH_all l t).2.1⟩
  have hprops := neumannTerm_props pos heps S hMH_nn hMH
  let u_maj : ℕ → ℝ := fun n => (2 * M_H) * ((3 * M_H) ^ n / (Nat.factorial n : ℝ))
  have hu_sum : Summable u_maj :=
    (Real.summable_pow_div_factorial (3 * M_H)).mul_left (2 * M_H)
  have hterm_le_maj : ∀ (n : ℕ) (l : ZMod 3) (t : ℝ),
      ‖neumannTerm pos S n l t‖ ≤ u_maj n := by
    intro n l t
    rw [Real.norm_eq_abs, abs_of_nonneg ((hprops n).2.1 l t)]
    by_cases ht : t ∈ Icc (0 : ℝ) (1 / 2)
    · have ht0 : 0 ≤ t := ht.1
      refine ((hprops n).2.2 l ht).trans ?_
      dsimp [u_maj]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine pow_le_pow_left₀ (by positivity) ?_ n
      nlinarith [ht.2, hMH_nn]
    · have hnot : ¬ (0 ≤ t ∧ t ≤ 1 / 2) := ht
      cases n <;> (unfold neumannTerm; simp only [hnot, ↓reduceIte]; dsimp [u_maj]; positivity)
  have hcontZ : ∀ l : ZMod 3, ContinuousOn (solZ pos S l) (Icc (0 : ℝ) (1 / 2)) := by
    intro l
    have hunif := tendstoUniformlyOn_tsum_nat hu_sum
      (s := Icc (0 : ℝ) (1 / 2)) (fun n t _ => hterm_le_maj n l t)
    exact hunif.continuousOn ((Eventually.of_forall fun N =>
      continuousOn_finsetSum (Finset.range N) fun n _ => (hprops n).1 l).frequently)
  have hnnZ : ∀ (l : ZMod 3) (t : ℝ), 0 ≤ solZ pos S l t := fun l t =>
    tsum_nonneg fun n => (hprops n).2.1 l t
  refine ⟨hcontZ, hnnZ, fun l {t} ht => ?_⟩
  have hsum_Z : ∀ r : ZMod 3, ∀ w : ℝ, Summable (fun n => neumannTerm pos S n r w) :=
    fun r w => Summable.of_norm_bounded hu_sum (fun n => hterm_le_maj n r w)
  -- Split `tsum` at `n = 0`: `solZ l t = neumannTerm 0 l t + ∑' n, neumannTerm (n + 1) l t`:
  have hsplit_tsum :
      solZ pos S l t =
        neumannTerm pos S 0 l t + ∑' n : ℕ, neumannTerm pos S (n + 1) l t :=
    (hsum_Z l t).tsum_eq_zero_add
  have h1t_ne : 1 - t ≠ 0 := by linarith [ht.2]
  rw [hsplit_tsum, mul_add]
  have h0_eq : (1 - t) * neumannTerm pos S 0 l t = kernelExt pos S l t := by
    unfold neumannTerm
    have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
    simp only [hht, and_self, ↓reduceIte]
    exact mul_div_cancel₀ _ h1t_ne
  rw [h0_eq, ← tsum_mul_left]
  congr 1
  have hsucc_eq :
      (fun n : ℕ => (1 - t) * neumannTerm pos S (n + 1) l t) =
        fun n : ℕ => mod3Conv (kernelExt pos S) (neumannTerm pos S n) l t := by
    ext n
    unfold neumannTerm
    have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
    simp only [hht, and_self, ↓reduceIte]
    exact mul_div_cancel₀ _ h1t_ne
  rw [hsucc_eq]
  -- Exchange `∑' n` with `∑ j : ZMod 3` and `∫ s in Ioo 0 t`:
  unfold mod3Conv
  have hsum_conv_j : ∀ j : ZMod 3,
      Summable (fun n : ℕ =>
        ∫ s in Ioo 0 t, kernelExt pos S j s * neumannTerm pos S n (l - j) (t - s)) := by
    intro j
    refine Summable.of_norm_bounded (hu_sum.mul_left M_H) fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun s _ =>
        mul_nonneg (hMH j s).1 ((hprops n).2.1 _ _))]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp; dsimp [u_maj]; positivity
    · have hsub : Icc 0 t ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc_right ht.2
      have hint_n :
          IntegrableOn
            (fun s : ℝ => kernelExt pos S j s * neumannTerm pos S n (l - j) (t - s))
            (Ioo 0 t) volume :=
        (((continuousOn_kernelExt pos heps S j).mono hsub).mul
          (((hprops n).1 (l - j)).comp (continuous_const.sub continuous_id).continuousOn
            fun s hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      calc
        (∫ s in Ioo 0 t, kernelExt pos S j s * neumannTerm pos S n (l - j) (t - s))
          ≤ ∫ _s in Ioo 0 t, M_H * u_maj n := by
            refine setIntegral_mono_on hint_n
              (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              measurableSet_Ioo fun s _ => mul_le_mul (hMH j s).2
                (by simpa [Real.norm_eq_abs, abs_of_nonneg ((hprops n).2.1 _ _)]
                  using hterm_le_maj n (l - j) (t - s))
                ((hprops n).2.1 _ _) hMH_nn
        _ ≤ M_H * u_maj n := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
              sub_zero, ENNReal.toReal_ofReal ht_pos.le]
            have hMu_nn : 0 ≤ M_H * u_maj n := mul_nonneg hMH_nn (by dsimp [u_maj]; positivity)
            nlinarith [ht.2, hMu_nn]
  rw [Summable.tsum_finsetSum
    (f := fun (j : ZMod 3) (n : ℕ) =>
      ∫ s in Ioo 0 t, kernelExt pos S j s * neumannTerm pos S n (l - j) (t - s))
    fun j _ => hsum_conv_j j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · let F_n : ℕ → ℝ → ℝ := fun n s => kernelExt pos S j s * neumannTerm pos S n (l - j) (t - s)
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc_right ht.2
    have hint_Fn : ∀ n : ℕ, Integrable (F_n n) (volume.restrict (Ioo 0 t)) := fun n =>
      (((continuousOn_kernelExt pos heps S j).mono hsub).mul
        (((hprops n).1 (l - j)).comp (continuous_const.sub continuous_id).continuousOn
          fun s hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hsum_norm : Summable (fun n : ℕ => ∫ s in Ioo 0 t, ‖F_n n s‖) := by
      refine (hsum_conv_j j).congr fun n => ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      exact (Real.norm_of_nonneg (mul_nonneg (hMH j s).1 ((hprops n).2.1 _ _))).symm
    change (∑' n : ℕ, ∫ s in Ioo 0 t, F_n n s) =
      ∫ s in Ioo 0 t, volterraKernel eps S.g j s * solZ pos S (l - j) (t - s)
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hint_Fn hsum_norm]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    dsimp [F_n]
    rw [tsum_mul_left, kernelExt_eq_volterraKernel pos heps S j hs.1.ne']
    rfl

/-! ## 6. Comparison for `Z`, Integral Representation `(A)`, and `VolterraDistinctLimitsProp` (`R03`) -/

/-- Polynomial comparison profile `barZ` for `solZ` on `[0, 1/2]` (`0` outside `[0, 1/2]`). -/
noncomputable def barZ (pos : Bool) (l : ZMod 3) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 / 2 then
    let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
    bVec_r03 j * (r_r03 * t) ^ ((beta_q j : ℝ) - 1) * barX_eval pos j (yOfT t)
  else 0

lemma continuousOn_barZ (pos : Bool) (l : ZMod 3) :
    ContinuousOn (barZ pos l) (Icc (0 : ℝ) (1 / 2)) := by
  let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
  have hcont_X : Continuous (fun t : ℝ => barX_eval pos j (yOfT t)) := by
    unfold barX_eval yOfT
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_const.mul continuous_id).pow i)
  refine ((continuousOn_bVec_rpow j).mul hcont_X.continuousOn).congr fun t ht => ?_
  unfold barZ
  have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
  simp only [hht, and_self, ↓reduceIte]
  rfl

lemma barZ_nonneg (pos : Bool) (l : ZMod 3) (t : ℝ) : 0 ≤ barZ pos l t := by
  unfold barZ
  split_ifs with ht
  · let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
    have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
    have hy : yOfT t ∈ Icc (0 : ℝ) 1 := by
      have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
      have hmax : yOfT t ≤ yMax_r03 := by
        unfold yOfT yMax_r03
        have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ht.2 hpos
      exact ⟨mul_nonneg hpos ht.1, hmax.trans yMax_r03_bounds.2.le⟩
    exact mul_nonneg
      (mul_nonneg (bVec_r03_pos j).le
        (Real.rpow_nonneg (mul_nonneg r_r03_pos.le ht.1) _))
      (barXPV_eval_bounds pos j hy).1.1.le
  · exact le_rfl

/-- Convolution identity `(kernelExt * barZ)_j(t) = b_j u^{β_j - 1} * t * B_{β, c'}(solP, barX)_j(y)`
for `t ∈ (0, 1/2]` (`R03` L103–108). -/
private lemma mod3Conv_kernelExt_barZ_eq {eps D : ℝ} (pos : Bool)
    (S : VolterraSolution eps D) (j : Fin 3) {t : ℝ} (ht0 : 0 < t) (ht12 : t ≤ 1 / 2) :
    mod3Conv (kernelExt pos S) (barZ pos) (j.val : ZMod 3) t =
      bVec_r03 j * (r_r03 * t) ^ ((beta_q j : ℝ) - 1) *
        (t * betaOpReal false (solP pos S) (barX_eval pos) j (yOfT t)) := by
  let y : ℝ := yOfT t
  let u : ℝ := r_r03 * t
  have hu_pos : 0 < u := mul_pos r_r03_pos ht0
  have hLy : L_r03 * y = u := L_mul_yOfT t
  change mod3Conv (kernelExt pos S) (barZ pos) (j.val : ZMod 3) t =
    bVec_r03 j * (r_r03 * t) ^ ((beta_q j : ℝ) - 1) *
      (t * betaOpReal false (solP pos S) (barX_eval pos) j y)
  unfold mod3Conv betaOpReal
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [zmod3_sum_eq_fin3, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  let k0 : Fin 3 := ⟨(j.val + 3 - m.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hk_single :
      (∑ k : Fin 3,
        if (m.val + k.val) % 3 = j.val then
          ((cpMat_q m k : ℚ) : ℝ) * (L_r03 * y) ^ dShift false m k *
            betaExpect (beta_q m : ℝ) (beta_q k : ℝ)
              (fun T => solP pos S m (y * T) * barX_eval pos k (y * (1 - T)))
        else 0) =
      ((cpMat_q m k0 : ℚ) : ℝ) * u ^ dShift false m k0 *
        betaExpect (beta_q m : ℝ) (beta_q k0 : ℝ)
          (fun T => solP pos S m (y * T) * barX_eval pos k0 (y * (1 - T))) := by
    rw [Finset.sum_eq_single k0]
    · have hmod : (m.val + k0.val) % 3 = j.val := by
        dsimp [k0]; have := m.isLt; have := j.isLt; omega
      simp only [hmod, ↓reduceIte, hLy]
    · intro k _ hne
      have hnot : (m.val + k.val) % 3 ≠ j.val := by
        intro heq
        apply hne
        ext
        dsimp [k0]; have := m.isLt; have := k.isLt; have := j.isLt; omega
      simp [hnot]
    · intro hnot
      exact absurd (Finset.mem_univ k0) hnot
  rw [hk_single]
  have hsub_zmod : (j.val : ZMod 3) - (m.val : ZMod 3) = (k0.val : ZMod 3) :=
    zmod3_sub_eq_mod j m
  rw [hsub_zmod, integral_Ioo_comp_mul_scale ht0]
  have hint_congr :
      (∫ T in Ioo (0 : ℝ) 1,
          kernelExt pos S (m.val : ZMod 3) (t * T) *
            barZ pos (k0.val : ZMod 3) (t - t * T)) =
        bVec_r03 m * bVec_r03 k0 *
          u ^ ((beta_q m : ℝ) + (beta_q k0 : ℝ) - 2) *
          ∫ T in Ioo (0 : ℝ) 1,
            T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k0 : ℝ) - 1) *
              (solP pos S m (y * T) * barX_eval pos k0 (y * (1 - T))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun T hT => ?_
    have hs0 : 0 < t * T := mul_pos ht0 hT.1
    have hs12 : t * T ≤ 1 / 2 := (mul_le_of_le_one_right ht0.le hT.2.le).trans ht12
    have hw0 : 0 < t - t * T := by nlinarith [hT.2]
    have hw12 : t - t * T ≤ 1 / 2 := by nlinarith [hT.1]
    have hyT : yOfT (t * T) = y * T := by unfold yOfT; dsimp [y]; unfold yOfT; ring
    have hy1T : yOfT (t - t * T) = y * (1 - T) := by unfold yOfT; dsimp [y]; unfold yOfT; ring
    have hm_idx : (⟨((m.val : ZMod 3).val), ZMod.val_lt (m.val : ZMod 3)⟩ : Fin 3) = m := by
      ext; exact ZMod.val_natCast_of_lt m.isLt
    have hk_idx : (⟨((k0.val : ZMod 3).val), ZMod.val_lt (k0.val : ZMod 3)⟩ : Fin 3) = k0 := by
      ext; exact ZMod.val_natCast_of_lt k0.isLt
    have hK_val :
        kernelExt pos S (m.val : ZMod 3) (t * T) =
          bVec_r03 m * (u * T) ^ ((beta_q m : ℝ) - 1) * solP pos S m (y * T) := by
      unfold kernelExt
      have hmem : 0 ≤ t * T ∧ t * T ≤ 1 / 2 := ⟨hs0.le, hs12⟩
      simp only [hmem, and_self, ↓reduceIte, hm_idx, hyT]
      rw [show r_r03 * (t * T) = u * T by dsimp [u]; ring]
    have hZ_val :
        barZ pos (k0.val : ZMod 3) (t - t * T) =
          bVec_r03 k0 * (u * (1 - T)) ^ ((beta_q k0 : ℝ) - 1) * barX_eval pos k0 (y * (1 - T)) := by
      unfold barZ
      have hmem : 0 ≤ t - t * T ∧ t - t * T ≤ 1 / 2 := ⟨hw0.le, hw12⟩
      simp only [hmem, and_self, ↓reduceIte, hk_idx, hy1T]
      rw [show r_r03 * (t - t * T) = u * (1 - T) by dsimp [u]; ring]
    rw [hK_val, hZ_val, Real.mul_rpow hu_pos.le hT.1.le,
      Real.mul_rpow hu_pos.le (sub_pos.mpr hT.2).le]
    have hu_comb :
        u ^ ((beta_q m : ℝ) - 1) * u ^ ((beta_q k0 : ℝ) - 1) =
          u ^ ((beta_q m : ℝ) + (beta_q k0 : ℝ) - 2) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; ring
    calc
      bVec_r03 m * (u ^ ((beta_q m : ℝ) - 1) * T ^ ((beta_q m : ℝ) - 1)) *
          solP pos S m (y * T) *
          (bVec_r03 k0 * (u ^ ((beta_q k0 : ℝ) - 1) * (1 - T) ^ ((beta_q k0 : ℝ) - 1)) *
            barX_eval pos k0 (y * (1 - T)))
        = bVec_r03 m * bVec_r03 k0 *
            (u ^ ((beta_q m : ℝ) - 1) * u ^ ((beta_q k0 : ℝ) - 1)) *
            (T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k0 : ℝ) - 1) *
              (solP pos S m (y * T) * barX_eval pos k0 (y * (1 - T)))) := by ring
      _ = _ := by rw [hu_comb]
  rw [hint_congr]
  have hmat := r03_matrix_entry_eq false m k0
  simp only [Bool.false_eq_true, ↓reduceIte] at hmat
  have hj_eq : (⟨(m.val + k0.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j := by
    ext; dsimp [k0]; have := m.isLt; have := j.isLt; omega
  rw [hj_eq] at hmat
  have hd_spec :
      (beta_q m : ℝ) + (beta_q k0 : ℝ) - 1 - (beta_q j : ℝ) = (dShift false m k0 : ℝ) := by
    have hq := dShift_spec_beta m k0
    rw [hj_eq] at hq
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at hcast
    exact hcast
  have hu_exp :
      u ^ ((beta_q m : ℝ) + (beta_q k0 : ℝ) - 2) =
        u ^ ((beta_q j : ℝ) - 1) * u ^ dShift false m k0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu_pos]
    congr 1; linarith [hd_spec]
  have hG_ne : Real.Gamma ((beta_q m : ℝ) + (beta_q k0 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos (beta_q_pos m) (beta_q_pos k0))).ne'
  have hGm_ne : Real.Gamma (beta_q m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (beta_q_pos m)).ne'
  have hGk_ne : Real.Gamma (beta_q k0 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (beta_q_pos k0)).ne'
  have hbj_ne : bVec_r03 j ≠ 0 := (bVec_r03_pos j).ne'
  have hbm_bk :
      bVec_r03 m * bVec_r03 k0 =
        ((cpMat_q m k0 : ℚ) : ℝ) * bVec_r03 j *
          (Real.Gamma ((beta_q m : ℝ) + (beta_q k0 : ℝ)) /
            (Real.Gamma (beta_q m : ℝ) * Real.Gamma (beta_q k0 : ℝ))) := by
    rw [← hmat]
    field_simp [hG_ne, hGm_ne, hGk_ne, hbj_ne]
  unfold betaExpect
  rw [hu_exp, hbm_bk]
  dsimp [u]
  ring

/-- Monotone polynomial bound for the resolvent solution `solZ` on `[0, 1/2]`:
`eps * (solZ pos S l t - barZ pos l t) ≤ 0` (`R03` L103–108, L181). -/
lemma solZ_comparison {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) :
    ∀ (l : ZMod 3) {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) →
      eps * (solZ pos S l t - barZ pos l t) ≤ 0 := by
  -- Step 1: Prove the supersolution/subsolution defect inequality for `barZ` on `[0, 1/2]`.
  have hbarZ_defect :
      ∀ (l : ZMod 3) {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) →
        0 ≤ eps * ((1 - t) * barZ pos l t - kernelExt pos S l t -
          mod3Conv (kernelExt pos S) (barZ pos) l t) := by
    intro l t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hconv0 : mod3Conv (kernelExt pos S) (barZ pos) l 0 = 0 := by
        unfold mod3Conv; simp
      rw [hconv0, sub_zero, sub_zero, one_mul]
      have hbar0 : barZ pos l 0 = kernelExt pos S l 0 := by
        unfold barZ kernelExt
        have hmem : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 2 := ⟨le_rfl, by norm_num⟩
        have hy0 : yOfT 0 = 0 := by simp [yOfT]
        simp only [hmem, hy0]
        let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
        have hx0 : barX_eval pos j 0 = 1 := by
          unfold barX_eval barX_q; simp [Finset.sum_range_succ]
        have hp0 : solP pos S j 0 = 1 := by
          have : ∀ m : Fin 3, solP pos S m 0 = 1 := fun m => by
            unfold solP solV; rw [mul_zero]; fin_cases m <;> (unfold invM; dsimp; norm_num)
          exact this j
        change bVec_r03 j * (r_r03 * 0) ^ ((beta_q j : ℝ) - 1) * barX_eval pos j 0 =
          bVec_r03 j * (r_r03 * 0) ^ ((beta_q j : ℝ) - 1) * solP pos S j 0
        rw [hx0, hp0]
      rw [hbar0, sub_self, mul_zero]
    · let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
      have hjl : (j.val : ZMod 3) = l := ZMod.natCast_zmod_val l
      have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
      let y : ℝ := yOfT t
      let u : ℝ := r_r03 * t
      have hu_pos : 0 < u := mul_pos r_r03_pos ht0
      have hy_pos : 0 < y := mul_pos (div_pos r_r03_pos hL_pos) ht0
      have hy_max : y ≤ yMax_r03 := by
        unfold y yOfT yMax_r03
        have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
        have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ht.2 hpos
      have hy_Icc1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy_pos.le, hy_max.trans yMax_r03_bounds.2.le⟩
      have hconv_eq := mod3Conv_kernelExt_barZ_eq pos S j ht0 ht.2
      rw [hjl] at hconv_eq
      have hbar_eq : barZ pos l t = bVec_r03 j * u ^ ((beta_q j : ℝ) - 1) * barX_eval pos j y := by
        unfold barZ
        have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
        simp only [hht, and_self, ↓reduceIte]
        rfl
      have hker_eq : kernelExt pos S l t = bVec_r03 j * u ^ ((beta_q j : ℝ) - 1) * solP pos S j y := by
        unfold kernelExt
        have hht : 0 ≤ t ∧ t ≤ 1 / 2 := ht
        simp only [hht, and_self, ↓reduceIte]
        rfl
      rw [hbar_eq, hker_eq, hconv_eq]
      have hfac_id :
          eps * ((1 - t) * (bVec_r03 j * u ^ ((beta_q j : ℝ) - 1) * barX_eval pos j y) -
              bVec_r03 j * u ^ ((beta_q j : ℝ) - 1) * solP pos S j y -
              bVec_r03 j * u ^ ((beta_q j : ℝ) - 1) *
                (t * betaOpReal false (solP pos S) (barX_eval pos) j y)) =
            (bVec_r03 j * u ^ ((beta_q j : ℝ) - 1)) *
              (eps * (barX_eval pos j y - solP pos S j y -
                t * (barX_eval pos j y + betaOpReal false (solP pos S) (barX_eval pos) j y))) := by
        ring
      rw [hfac_id]
      refine mul_nonneg (mul_nonneg (bVec_r03_pos j).le (Real.rpow_nonneg hu_pos.le _)) ?_
      -- Compare `solP` to `barP_eval`, `t` to `p_q pos * y`, and apply `res1_eval_strict`:
      have hP_le := (solVP_comparison pos heps S j ⟨hy_pos.le, hy_max⟩).2
      have hbeta_diff :
          eps * (betaOpReal false (solP pos S) (barX_eval pos) j y -
              betaOpReal false (barP_eval pos) (barX_eval pos) j y) ≤ 0 := by
        unfold betaOpReal
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_nonpos fun m _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_nonpos fun k _ => ?_
        by_cases hmod : (m.val + k.val) % 3 = j.val
        · simp only [hmod, ↓reduceIte]
          have hc_nn : 0 ≤ ((cpMat_q m k : ℚ) : ℝ) * (L_r03 * y) ^ dShift false m k := by
            have hc0 : (0 : ℝ) ≤ (cpMat_q m k : ℝ) := by fin_cases m <;> fin_cases k <;> norm_num
            exact mul_nonneg hc0
              (pow_nonneg (mul_nonneg (by unfold L_r03; norm_num) hy_pos.le) _)
          have hcontA : ContinuousOn
              (fun T : ℝ => solP pos S m (y * T) * barX_eval pos k (y * (1 - T)))
              (Icc (0 : ℝ) 1) := by
            have hm1 : MapsTo (fun T : ℝ => y * T) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
              fun T hT => ⟨mul_nonneg hy_pos.le hT.1,
                (mul_le_of_le_one_right hy_pos.le hT.2).trans hy_max⟩
            have hc_barX : Continuous (barX_eval pos k) := by
              unfold barX_eval
              exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
            exact ((continuousOn_solP pos heps S m).comp
              (continuous_const.mul continuous_id).continuousOn hm1).mul
              (hc_barX.comp
                (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          obtain ⟨BA, hBA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA
          have hintA := betaExpect_integrable_of_bounded (beta_q_pos m) (beta_q_pos k)
            ((hcontA.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
            (fun T hT => by simpa [Real.norm_eq_abs] using hBA T (Ioo_subset_Icc_self hT))
          have hcontB : Continuous
              (fun T : ℝ => barP_eval pos m (y * T) * barX_eval pos k (y * (1 - T))) := by
            unfold barP_eval barX_eval
            fun_prop
          obtain ⟨BB, hBB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontB.continuousOn
          have hintB := betaExpect_integrable_of_bounded (beta_q_pos m) (beta_q_pos k)
            (hcontB.continuousOn.aestronglyMeasurable measurableSet_Ioo)
            (fun T hT => by simpa [Real.norm_eq_abs] using hBB T (Ioo_subset_Icc_self hT))
          unfold betaExpect
          have hpull :
              eps * (((cpMat_q m k : ℚ) : ℝ) * (L_r03 * y) ^ dShift false m k *
                  ((Real.Gamma ((beta_q m : ℝ) + (beta_q k : ℝ)) /
                      (Real.Gamma (beta_q m : ℝ) * Real.Gamma (beta_q k : ℝ))) *
                    ∫ T in Ioo (0 : ℝ) 1,
                      T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                        (solP pos S m (y * T) * barX_eval pos k (y * (1 - T)))) -
                ((cpMat_q m k : ℚ) : ℝ) * (L_r03 * y) ^ dShift false m k *
                  ((Real.Gamma ((beta_q m : ℝ) + (beta_q k : ℝ)) /
                      (Real.Gamma (beta_q m : ℝ) * Real.Gamma (beta_q k : ℝ))) *
                    ∫ T in Ioo (0 : ℝ) 1,
                      T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                        (barP_eval pos m (y * T) * barX_eval pos k (y * (1 - T))))) =
              ((cpMat_q m k : ℚ) : ℝ) * (L_r03 * y) ^ dShift false m k *
                (Real.Gamma ((beta_q m : ℝ) + (beta_q k : ℝ)) /
                  (Real.Gamma (beta_q m : ℝ) * Real.Gamma (beta_q k : ℝ))) *
                (eps * ((∫ T in Ioo (0 : ℝ) 1,
                    T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                      (solP pos S m (y * T) * barX_eval pos k (y * (1 - T)))) -
                  ∫ T in Ioo (0 : ℝ) 1,
                    T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                      (barP_eval pos m (y * T) * barX_eval pos k (y * (1 - T))))) := by ring
          rw [hpull, ← integral_sub hintA hintB, ← integral_const_mul]
          refine mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hc_nn (betaNorm_pos (beta_q_pos m) (beta_q_pos k)).le)
            (setIntegral_nonpos measurableSet_Ioo fun T hT => ?_)
          have hyT : y * T ∈ Icc 0 yMax_r03 :=
            ⟨mul_nonneg hy_pos.le hT.1.le, (mul_le_of_le_one_right hy_pos.le hT.2.le).trans hy_max⟩
          have hy1T : y * (1 - T) ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hy_pos.le (sub_nonneg.mpr hT.2.le),
              (mul_le_of_le_one_right hy_pos.le (sub_le_self 1 hT.1.le)).trans hy_Icc1.2⟩
          have hX_pos := (barXPV_eval_bounds pos k hy1T).1.1
          have hPm := (solVP_comparison pos heps S m hyT).2
          have hfac :
              eps * (T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                  (solP pos S m (y * T) * barX_eval pos k (y * (1 - T))) -
                T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                  (barP_eval pos m (y * T) * barX_eval pos k (y * (1 - T)))) =
              (T ^ ((beta_q m : ℝ) - 1) * (1 - T) ^ ((beta_q k : ℝ) - 1) *
                barX_eval pos k (y * (1 - T))) *
                (eps * (solP pos S m (y * T) - barP_eval pos m (y * T))) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (betaWeight_nonneg hT) hX_pos.le) hPm
        · simp [hmod]
      have hbeta_nonneg : 0 ≤ betaOpReal false (barP_eval pos) (barX_eval pos) j y := by
        unfold betaOpReal
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => ?_
        by_cases hmod : (m.val + k.val) % 3 = j.val
        · simp only [hmod, ↓reduceIte]
          have hc0 : (0 : ℝ) ≤ (cpMat_q m k : ℝ) := by fin_cases m <;> fin_cases k <;> norm_num
          unfold betaExpect
          refine mul_nonneg (mul_nonneg hc0
            (pow_nonneg (mul_nonneg hL_pos.le hy_pos.le) _))
            (mul_nonneg (betaNorm_pos (beta_q_pos m) (beta_q_pos k)).le
              (setIntegral_nonneg measurableSet_Ioo fun T hT => ?_))
          have hyT : y * T ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hy_pos.le hT.1.le, (mul_le_of_le_one_right hy_pos.le hT.2.le).trans hy_Icc1.2⟩
          have hy1T : y * (1 - T) ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hy_pos.le (sub_nonneg.mpr hT.2.le),
              (mul_le_of_le_one_right hy_pos.le (sub_le_self 1 hT.1.le)).trans hy_Icc1.2⟩
          exact mul_nonneg (betaWeight_nonneg hT)
            (mul_nonneg (barXPV_eval_bounds pos m hyT).2.1.1.le
              (barXPV_eval_bounds pos k hy1T).1.1.le)
        · simp [hmod]
      have hsum_pos : 0 ≤ barX_eval pos j y + betaOpReal false (barP_eval pos) (barX_eval pos) j y :=
        add_nonneg (barXPV_eval_bounds pos j hy_Icc1).1.1.le hbeta_nonneg
      have hp_sub_t : 0 ≤ eps * (((p_q pos : ℚ) : ℝ) * y - t) := by
        have h := eps_mul_p_sub_t_nonneg pos hy_pos.le
        rw [← heps, show tOfY y = t from tOfY_yOfT t] at h
        exact h
      have hr1 := res1_eval_strict pos j hy_Icc1
      rw [← heps, ← betaOpReal_eq_betaOp_eval false (barP_q pos) (barX_q pos) j y] at hr1
      change (110 / 100000 : ℝ) * y ^ 2 ≤
        eps * (barX_eval pos j y - barP_eval pos j y -
          ((p_q pos : ℚ) : ℝ) * y *
            (barX_eval pos j y + betaOpReal false (barP_eval pos) (barX_eval pos) j y)) at hr1
      have h_t_beta : 0 ≤ (-t) * (eps * (betaOpReal false (solP pos S) (barX_eval pos) j y -
          betaOpReal false (barP_eval pos) (barX_eval pos) j y)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) hbeta_diff
      have h_pt_prod : 0 ≤ (eps * (((p_q pos : ℚ) : ℝ) * y - t)) *
          (barX_eval pos j y + betaOpReal false (barP_eval pos) (barX_eval pos) j y) :=
        mul_nonneg hp_sub_t hsum_pos
      have hy2_nn : 0 ≤ (110 / 100000 : ℝ) * y ^ 2 := by positivity
      linarith
  -- Step 2: Iterate the positive Volterra resolvent operator on `Δ(l, t) = eps * (solZ - barZ)`.
  obtain ⟨M_H, hMH_nn, hMH_all⟩ := kernelExt_nonneg_and_bdd pos heps S
  have hres := solZ_resolvent_eq pos heps S
  let Δ : ZMod 3 → ℝ → ℝ := fun r w => eps * (solZ pos S r w - barZ pos r w)
  have hΔ_cont : ∀ r : ZMod 3, ContinuousOn (Δ r) (Icc (0 : ℝ) (1 / 2)) := fun r =>
    continuousOn_const.mul ((hres.1 r).sub (continuousOn_barZ pos r))
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΔ_cont 0)
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΔ_cont 1)
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΔ_cont 2)
  let B_Δ : ℝ := max 0 (max B0 (max B1 B2))
  have hBΔ_nn : 0 ≤ B_Δ := le_max_left _ _
  have hΔ_le_B : ∀ (r : ZMod 3) {w : ℝ}, w ∈ Icc (0 : ℝ) (1 / 2) → Δ r w ≤ B_Δ := by
    intro r w hw
    rcases zmod3_cases r with rfl | rfl | rfl
    · exact (le_of_norm_le (hB0 w hw)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_of_norm_le (hB1 w hw)).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (le_of_norm_le (hB2 w hw)).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hΔ_step : ∀ (r : ZMod 3) {w : ℝ}, w ∈ Icc (0 : ℝ) (1 / 2) →
      (1 - w) * Δ r w ≤ mod3Conv (kernelExt pos S) Δ r w := by
    intro r w hw
    have hZ_eq := hres.2.2 r hw
    have hconv_ext :
        mod3Conv (volterraKernel eps S.g) (solZ pos S) r w =
          mod3Conv (kernelExt pos S) (solZ pos S) r w := by
      unfold mod3Conv
      refine Finset.sum_congr rfl fun m _ =>
        setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [kernelExt_eq_volterraKernel pos heps S m hs.1.ne']
    rw [hconv_ext] at hZ_eq
    have hdef := hbarZ_defect r hw
    have hconv_lin :
        eps * (mod3Conv (kernelExt pos S) (solZ pos S) r w -
            mod3Conv (kernelExt pos S) (barZ pos) r w) =
          mod3Conv (kernelExt pos S) Δ r w := by
      unfold mod3Conv
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
      · simp
      · have hsub : Icc 0 w ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc_right hw.2
        have hint1 : IntegrableOn
            (fun s : ℝ => kernelExt pos S m s * solZ pos S (r - m) (w - s)) (Ioo 0 w) volume :=
          (((continuousOn_kernelExt pos heps S m).mono hsub).mul
            ((hres.1 (r - m)).comp (continuous_const.sub continuous_id).continuousOn
              fun s hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self w hs.1).trans hw.2⟩)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have hint2 : IntegrableOn
            (fun s : ℝ => kernelExt pos S m s * barZ pos (r - m) (w - s)) (Ioo 0 w) volume :=
          (((continuousOn_kernelExt pos heps S m).mono hsub).mul
            ((continuousOn_barZ pos (r - m)).comp (continuous_const.sub continuous_id).continuousOn
              fun s hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self w hs.1).trans hw.2⟩)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        rw [← integral_sub hint1 hint2, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        dsimp [Δ]; ring
    have halg :
        (1 - w) * Δ r w - eps * (mod3Conv (kernelExt pos S) (solZ pos S) r w -
            mod3Conv (kernelExt pos S) (barZ pos) r w) =
          eps * (((1 - w) * solZ pos S r w - kernelExt pos S r w -
              mod3Conv (kernelExt pos S) (solZ pos S) r w) -
            ((1 - w) * barZ pos r w - kernelExt pos S r w -
              mod3Conv (kernelExt pos S) (barZ pos) r w)) := by
      dsimp [Δ]; ring
    have hZ_zero : (1 - w) * solZ pos S r w - kernelExt pos S r w -
        mod3Conv (kernelExt pos S) (solZ pos S) r w = 0 := by linarith
    rw [hZ_zero, zero_sub, mul_neg] at halg
    linarith
  have hiter : ∀ n : ℕ, ∀ (r : ZMod 3) {w : ℝ}, w ∈ Icc (0 : ℝ) (1 / 2) →
      Δ r w ≤ B_Δ * ((6 * M_H * w) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro r w hw
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hΔ_le_B r hw
    | succ m ihm =>
      intro r w hw
      have h1w : (1 / 2 : ℝ) ≤ 1 - w := by linarith [hw.2]
      have h1w_pos : 0 < 1 - w := by linarith
      have hdiv_step : Δ r w ≤ mod3Conv (kernelExt pos S) Δ r w / (1 - w) :=
        (le_div_iff₀' h1w_pos).mpr (hΔ_step r hw)
      refine hdiv_step.trans ?_
      have hconv_le :
          mod3Conv (kernelExt pos S) Δ r w ≤
            (1 / 2 : ℝ) * (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) := by
        unfold mod3Conv
        have hterm_le : ∀ j : ZMod 3,
            (∫ s in Ioo 0 w, kernelExt pos S j s * Δ (r - j) (w - s)) ≤
              (1 / 6 : ℝ) * (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) := by
          intro j
          rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
          · simp
          · have hsub : Icc 0 w ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc_right hw.2
            have hint_lhs :
                IntegrableOn (fun s : ℝ => kernelExt pos S j s * Δ (r - j) (w - s))
                  (Ioo 0 w) volume :=
              (((continuousOn_kernelExt pos heps S j).mono hsub).mul
                ((hΔ_cont (r - j)).comp (continuous_const.sub continuous_id).continuousOn
                  fun s hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self w hs.1).trans hw.2⟩)).integrableOn_Icc.mono_set
                Ioo_subset_Icc_self
            let C_m : ℝ := M_H * B_Δ * (6 * M_H) ^ m / (Nat.factorial m : ℝ)
            have hint_rhs :
                IntegrableOn (fun s : ℝ => C_m * (w - s) ^ m) (Ioo 0 w) volume :=
              (((continuous_const.sub continuous_id).pow m).const_mul C_m).integrableOn_Icc.mono_set
                Ioo_subset_Icc_self
            have hmono :
                (∫ s in Ioo 0 w, kernelExt pos S j s * Δ (r - j) (w - s)) ≤
                  ∫ s in Ioo 0 w, C_m * (w - s) ^ m := by
              refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs => ?_
              have hws : w - s ∈ Icc (0 : ℝ) (1 / 2) :=
                ⟨sub_nonneg.mpr hs.2.le, (sub_le_self w hs.1.le).trans hw.2⟩
              have hb := ihm (r - j) hws
              have hrhs_nn : 0 ≤ B_Δ * ((6 * M_H * (w - s)) ^ m / (Nat.factorial m : ℝ)) := by
                have : 0 ≤ 6 * M_H * (w - s) := by nlinarith [hws.1, hMH_nn]
                positivity
              calc
                kernelExt pos S j s * Δ (r - j) (w - s)
                  ≤ kernelExt pos S j s *
                      (B_Δ * ((6 * M_H * (w - s)) ^ m / (Nat.factorial m : ℝ))) :=
                    mul_le_mul_of_nonneg_left hb (hMH_all j s).1
                _ ≤ M_H * (B_Δ * ((6 * M_H * (w - s)) ^ m / (Nat.factorial m : ℝ))) :=
                    mul_le_mul_of_nonneg_right (hMH_all j s).2.1 hrhs_nn
                _ = C_m * (w - s) ^ m := by dsimp [C_m]; rw [mul_pow]; ring
            have hrhs_eval :
                (∫ s in Ioo 0 w, C_m * (w - s) ^ m) =
                  C_m * (w ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le hw_pos.le]
              have hrefl :=
                intervalIntegral.integral_comp_sub_mul (fun u : ℝ => u ^ m) one_ne_zero w
                  (a := 0) (b := w)
              simp only [one_mul, inv_one, one_smul, sub_self, sub_zero] at hrefl
              rw [hrefl, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
              push_cast
              rfl
            refine hmono.trans_eq ?_
            rw [hrhs_eval]
            dsimp [C_m]
            have hfm : (Nat.factorial m : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
            field_simp [hfm, hm1]
            ring
        have hcard : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
        calc
          (∑ j : ZMod 3, ∫ s in Ioo 0 w, kernelExt pos S j s * Δ (r - j) (w - s))
            ≤ ∑ _j : ZMod 3,
                (1 / 6 : ℝ) * (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) :=
              Finset.sum_le_sum fun j _ => hterm_le j
          _ = (1 / 2 : ℝ) * (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      have hrhs_nn : 0 ≤ (1 / 2 : ℝ) *
          (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) := by
        have : 0 ≤ 6 * M_H * w := by nlinarith [hw.1, hMH_nn]
        positivity
      calc
        mod3Conv (kernelExt pos S) Δ r w / (1 - w)
          ≤ ((1 / 2 : ℝ) *
              (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)))) / (1 - w) :=
            div_le_div_of_nonneg_right hconv_le h1w_pos.le
        _ ≤ ((1 / 2 : ℝ) *
              (B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)))) / (1 / 2 : ℝ) :=
            div_le_div₀ hrhs_nn le_rfl (by norm_num) h1w
        _ = B_Δ * ((6 * M_H * w) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
  intro l t ht
  have htend :
      Tendsto (fun n : ℕ => B_Δ * ((6 * M_H * t) ^ n / (Nat.factorial n : ℝ)))
        atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := B_Δ)).mul
        (Real.summable_pow_div_factorial (6 * M_H * t)).tendsto_atTop_zero
  exact ge_of_tendsto htend (Eventually.of_forall fun n => hiter n l ht)

/-- Integral representation `(A)` of `R03` (L67–72) together with `IntegrableOn` of the outer
slice integral on `Ioo (0 : ℝ) (1 / 2)`. -/
lemma volterra_formula_A {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S : VolterraSolution eps D) (l : ZMod 3) :
    let slice : ℝ → ℝ := fun s =>
      ∫ t in Ioo (1 / 2 - s) (1 / 2),
        ∑ i : ZMod 3, ∑ j : ZMod 3,
          solZ pos S i s * volterraKernel eps S.g j t * S.g (l - i - j) (1 - s - t)
    IntegrableOn slice (Ioo (0 : ℝ) (1 / 2)) volume ∧
      S.g l 1 = ∫ s in Ioo (0 : ℝ) (1 / 2), slice s := by
  intro slice
  have hres := solZ_resolvent_eq pos heps S
  -- Clamp `solZ`, `kernelExt`, and `S.g` to globally continuous functions on `ℝ`:
  let Z_c : ZMod 3 → ℝ → ℝ := fun i s => solZ pos S i (max 0 (min (1 / 2) s))
  let K_c : ZMod 3 → ℝ → ℝ := fun j t => kernelExt pos S j (max 0 (min (1 / 2) t))
  let g_c : ZMod 3 → ℝ → ℝ := fun r w => S.g r (max (1 / 2) (min 1 w))
  have hZc_cont : ∀ i : ZMod 3, Continuous (Z_c i) := fun i =>
    (hres.1 i).comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hKc_cont : ∀ j : ZMod 3, Continuous (K_c j) := fun j =>
    (continuousOn_kernelExt pos heps S j).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgc_cont : ∀ r : ZMod 3, Continuous (g_c r) := fun r =>
    ((S.cont r).mono (fun w (hw : w ∈ Icc (1 / 2 : ℝ) 1) => ⟨by linarith [hw.1], hw.2⟩)).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun w => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hZc_eq : ∀ i : ZMod 3, ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) (1 / 2) → Z_c i s = solZ pos S i s :=
    fun i {s} hs => by dsimp [Z_c]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hKc_eq : ∀ j : ZMod 3, ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) (1 / 2) →
      K_c j t = volterraKernel eps S.g j t := fun j {t} ht => by
    dsimp [K_c]
    rw [min_eq_right ht.2, max_eq_right ht.1.le,
      kernelExt_eq_volterraKernel pos heps S j ht.1.ne']
  have hgc_eq : ∀ r : ZMod 3, ∀ {w : ℝ}, w ∈ Icc (1 / 2 : ℝ) 1 → g_c r w = S.g r w :=
    fun r {w} hw => by dsimp [g_c]; rw [min_eq_right hw.2, max_eq_right hw.1]
  -- Step 1: Truncate `S.g l 1 = mod3Conv H g l 1` to `s ∈ Ioo 0 (1/2)`.
  have hg1_trunc :
      S.g l 1 = ∑ i : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2),
        volterraKernel eps S.g i s * S.g (l - i) (1 - s) := by
    have heq1 := S.eq_conv l 1 zero_lt_one le_rfl
    rw [one_mul] at heq1
    rw [heq1]
    unfold mod3Conv
    refine Finset.sum_congr rfl fun i _ => ?_
    have hint_left :
        IntegrableOn (fun s : ℝ => volterraKernel eps S.g i s * S.g (l - i) (1 - s))
          (Ioc (0 : ℝ) (1 / 2)) volume := by
      have hc : Continuous (fun s : ℝ => K_c i s * g_c (l - i) (1 - s)) :=
        (hKc_cont i).mul ((hgc_cont (l - i)).comp (continuous_const.sub continuous_id))
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun s hs => ?_)
        measurableSet_Ioc
      dsimp only
      rw [hKc_eq i hs, hgc_eq (l - i) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    have hint_right :
        IntegrableOn (fun s : ℝ => volterraKernel eps S.g i s * S.g (l - i) (1 - s))
          (Ioc (1 / 2 : ℝ) 1) volume := by
      refine (integrableOn_zero (s := Ioc (1 / 2 : ℝ) 1)).congr_fun (fun s hs => ?_)
        measurableSet_Ioc
      dsimp only
      have hzero : volterraKernel eps S.g i s = 0 := by
        unfold volterraKernel
        have hnot : ¬ (0 < s ∧ s ≤ 1 / 2) := fun hc => not_lt_of_ge hc.2 hs.1
        simp only [hnot, ↓reduceIte]
      rw [hzero, zero_mul]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_left)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_right)]
    have hr0 : (∫ s in (1 / 2 : ℝ)..1,
        volterraKernel eps S.g i s * S.g (l - i) (1 - s)) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnot : ¬ (0 < s ∧ s ≤ 1 / 2) := fun hc => not_lt_of_ge hc.2 hs.1
      unfold volterraKernel
      simp only [hnot, ↓reduceIte, zero_mul]
    rw [hr0, add_zero, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Step 2: Define `tot i`, `low i`, `high i` on `s ∈ Ioo 0 (1/2)`.
  let tot : ZMod 3 → ℝ → ℝ := fun i s => solZ pos S i s * ((1 - s) * S.g (l - i) (1 - s))
  let U_tri : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 + p.2 < 1 / 2 }
  let Φ_tri : ZMod 3 → ZMod 3 → ℝ × ℝ → ℝ :=
    fun i j p => Z_c i p.1 * K_c j p.2 * g_c (l - i - j) (1 - p.1 - p.2)
  let Ψ_tri : ZMod 3 → ZMod 3 → ℝ × ℝ → ℝ := fun i j => U_tri.indicator (Φ_tri i j)
  let low : ZMod 3 → ℝ → ℝ := fun i s =>
    ∑ j : ZMod 3, ∫ t in Ioo (0 : ℝ) (1 / 2), Ψ_tri i j (s, t)
  let high : ZMod 3 → ℝ → ℝ := fun i s =>
    ∫ t in Ioo (1 / 2 - s) (1 / 2),
      ∑ j : ZMod 3, solZ pos S i s * volterraKernel eps S.g j t * S.g (l - i - j) (1 - s - t)
  have hΨ_int : ∀ i j : ZMod 3,
      IntegrableOn (Ψ_tri i j) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2))
        (volume.prod volume) := by
    intro i j
    have hΦ_cont : Continuous (Φ_tri i j) :=
      (((hZc_cont i).comp continuous_fst).mul ((hKc_cont j).comp continuous_snd)).mul
        ((hgc_cont (l - i - j)).comp
          ((continuous_const.sub continuous_fst).sub continuous_snd))
    have hU_meas : MeasurableSet U_tri :=
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet
    have hΦ_int :
        IntegrableOn (Φ_tri i j) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2))
          (volume.prod volume) := by
      have hcomp : IsCompact (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) :=
        isCompact_Icc.prod isCompact_Icc
      exact (hΦ_cont.continuousOn.integrableOn_compact hcomp).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact hΦ_int.indicator hU_meas
  have hlow_int : ∀ i : ZMod 3, IntegrableOn (low i) (Ioo (0 : ℝ) (1 / 2)) volume := by
    intro i
    refine integrable_finsetSum _ fun j _ => ?_
    have hp := hΨ_int i j
    rw [IntegrableOn, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_left
  have htot_int : ∀ i : ZMod 3, IntegrableOn (tot i) (Ioo (0 : ℝ) (1 / 2)) volume := by
    intro i
    have hc : Continuous (fun s : ℝ => Z_c i s * ((1 - s) * g_c (l - i) (1 - s))) :=
      (hZc_cont i).mul (continuous_const.sub continuous_id |>.mul
        ((hgc_cont (l - i)).comp (continuous_const.sub continuous_id)))
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs => ?_)
      measurableSet_Ioo
    dsimp [tot]
    rw [hZc_eq i ⟨hs.1.le, hs.2.le⟩, hgc_eq (l - i) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  -- Pointwise decomposition `tot i s = low i s + high i s` for `s ∈ Ioo 0 (1/2)`:
  have htot_split : ∀ i : ZMod 3, ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      tot i s = low i s + high i s := by
    intro i s hs
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1s_le1 : 1 - s ≤ 1 := by linarith [hs.1]
    have hconv_s := S.eq_conv (l - i) (1 - s) h1s_pos h1s_le1
    dsimp [tot]
    rw [hconv_s]
    unfold mod3Conv
    rw [Finset.mul_sum]
    -- For each `j`, `t ↦ solZ i s * volterraKernel j t * g (l - i - j) (1 - s - t)` vanishes on
    -- `t > 1/2` and is continuous (via `kernelExt`) on `t ∈ Icc 0 (1/2)`!
    let f_ij : ZMod 3 → ℝ → ℝ := fun j t =>
      solZ pos S i s * (volterraKernel eps S.g j t * S.g (l - i - j) (1 - s - t))
    let f_ext : ZMod 3 → ℝ → ℝ := fun j t =>
      solZ pos S i s * (kernelExt pos S j t * S.g (l - i - j) (1 - s - t))
    have hf_ext_cont : ∀ j : ZMod 3, ContinuousOn (f_ext j) (Icc (0 : ℝ) (1 / 2)) := by
      intro j
      have hmaps : MapsTo (fun t : ℝ => 1 - s - t) (Icc (0 : ℝ) (1 / 2)) (Ioc (0 : ℝ) 1) :=
        fun t ht => ⟨by linarith [hs.2, ht.2], by linarith [hs.1, ht.1]⟩
      exact continuousOn_const.mul ((continuousOn_kernelExt pos heps S j).mul
        ((S.cont (l - i - j)).comp
          (continuous_const.sub continuous_id).continuousOn hmaps))
    have hf_eq_Ioo : ∀ j : ZMod 3, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), f_ij j t = f_ext j t := by
      intro j t ht
      dsimp [f_ij, f_ext]
      rw [kernelExt_eq_volterraKernel pos heps S j ht.1.ne']
    have htrunc_12 : ∀ j : ZMod 3,
        solZ pos S i s *
            (∫ t in Ioo 0 (1 - s), volterraKernel eps S.g j t * S.g (l - i - j) (1 - s - t)) =
          (∫ t in Ioo (0 : ℝ) (1 / 2 - s), f_ij j t) +
            ∫ t in Ioo (1 / 2 - s) (1 / 2), f_ij j t := by
      intro j
      rw [← integral_const_mul]
      change (∫ t in Ioo 0 (1 - s), f_ij j t) = _
      have hint_L : IntegrableOn (f_ij j) (Ioc (0 : ℝ) (1 / 2)) volume :=
        ((hf_ext_cont j).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun t ht => (hf_eq_Ioo j t ht).symm) measurableSet_Ioc
      have hint_R : IntegrableOn (f_ij j) (Ioc (1 / 2 : ℝ) (1 - s)) volume := by
        refine (integrableOn_zero (s := Ioc (1 / 2 : ℝ) (1 - s))).congr_fun (fun t ht => ?_)
          measurableSet_Ioc
        have hnot : ¬ (0 < t ∧ t ≤ 1 / 2) := fun hc => not_lt_of_ge hc.2 ht.1
        dsimp [f_ij]; unfold volterraKernel
        simp only [hnot, ↓reduceIte, zero_mul, mul_zero]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h1s_pos.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_L)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.2])).mpr hint_R)]
      have hR0 : (∫ t in (1 / 2 : ℝ)..(1 - s), f_ij j t) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [hs.2])]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hnot : ¬ (0 < t ∧ t ≤ 1 / 2) := fun hc => not_lt_of_ge hc.2 ht.1
        dsimp [f_ij]; unfold volterraKernel
        simp only [hnot, ↓reduceIte, zero_mul, mul_zero]
      rw [hR0, add_zero]
      -- Now split `0..(1/2)` at `1/2 - s ∈ (0, 1/2)`:
      have hint_A : IntervalIntegrable (f_ij j) volume 0 (1 / 2 - s) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.2])]
        exact hint_L.mono_set (Ioc_subset_Ioc_right (by linarith [hs.1]))
      have hint_B : IntervalIntegrable (f_ij j) volume (1 / 2 - s) (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.1])]
        exact hint_L.mono_set (Ioc_subset_Ioc_left (by linarith [hs.2]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_A hint_B,
        intervalIntegral.integral_of_le (by linarith [hs.2]),
        intervalIntegral.integral_of_le (by linarith [hs.1]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hlow_term : ∀ j : ZMod 3,
        (∫ t in Ioo (0 : ℝ) (1 / 2 - s), f_ij j t) =
          ∫ t in Ioo (0 : ℝ) (1 / 2), Ψ_tri i j (s, t) := by
      intro j
      have hint_A : IntegrableOn (fun t : ℝ => Ψ_tri i j (s, t)) (Ioc (0 : ℝ) (1 / 2 - s)) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        have hsub : Ioo (0 : ℝ) (1 / 2 - s) ⊆ Ioc (0 : ℝ) (1 / 2) :=
          fun t ht => ⟨ht.1, ht.2.le.trans (by linarith [hs.1])⟩
        refine (((hf_ext_cont j).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set hsub).congr_fun
          (fun t ht => ?_) measurableSet_Ioo
        have hmem : (s, t) ∈ U_tri := by show s + t < 1 / 2; linarith [ht.2]
        dsimp [Ψ_tri, Φ_tri, f_ext]
        unfold Set.indicator
        simp only [hmem, ↓reduceIte]
        rw [hZc_eq i ⟨hs.1.le, hs.2.le⟩,
          hKc_eq j ⟨ht.1, ht.2.le.trans (by linarith [hs.1])⟩,
          hgc_eq (l - i - j) ⟨by linarith [ht.2], by linarith [hs.1, ht.1]⟩,
          kernelExt_eq_volterraKernel pos heps S j ht.1.ne']
        ring
      have hint_B : IntegrableOn (fun t : ℝ => Ψ_tri i j (s, t)) (Ioc (1 / 2 - s) (1 / 2)) volume := by
        refine (integrableOn_zero (s := Ioc (1 / 2 - s) (1 / 2))).congr_fun (fun t ht => ?_)
          measurableSet_Ioc
        have hnot : (s, t) ∉ U_tri := by show ¬ (s + t < 1 / 2); linarith [ht.1]
        dsimp [Ψ_tri]; unfold Set.indicator; simp [hnot]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := 0) (y := 1 / 2),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.2])).mpr hint_A)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.1])).mpr hint_B)]
      have hB0 : (∫ t in (1 / 2 - s)..(1 / 2), Ψ_tri i j (s, t)) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [hs.1])]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hnot : (s, t) ∉ U_tri := by show ¬ (s + t < 1 / 2); linarith [ht.1]
        dsimp [Ψ_tri]; unfold Set.indicator; simp [hnot]
      rw [hB0, add_zero, intervalIntegral.integral_of_le (by linarith [hs.2]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hmem : (s, t) ∈ U_tri := by show s + t < 1 / 2; linarith [ht.2]
      dsimp [Ψ_tri, Φ_tri, f_ij]
      unfold Set.indicator
      simp only [hmem, ↓reduceIte]
      rw [hZc_eq i ⟨hs.1.le, hs.2.le⟩,
        hKc_eq j ⟨ht.1, ht.2.le.trans (by linarith [hs.1])⟩,
        hgc_eq (l - i - j) ⟨by linarith [ht.2], by linarith [hs.1, ht.1]⟩]
      ring
    have hhigh_sum :
        (∑ j : ZMod 3, ∫ t in Ioo (1 / 2 - s) (1 / 2), f_ij j t) = high i s := by
      dsimp [high]
      rw [← integral_finsetSum]
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [f_ij]; ring
      · intro j _
        have hsub : Ioo (1 / 2 - s) (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) :=
          fun t ht => ⟨by linarith [hs.2, ht.1], ht.2.le⟩
        exact (((hf_ext_cont j).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun t ht => (hf_eq_Ioo j t ht).symm) measurableSet_Ioc).mono_set hsub
    calc
      (∑ j : ZMod 3,
          solZ pos S i s *
            ∫ t in Ioo 0 (1 - s),
              volterraKernel eps S.g j t * S.g (l - i - j) (1 - s - t))
        = (∑ j : ZMod 3, ∫ t in Ioo (0 : ℝ) (1 / 2 - s), f_ij j t) +
            ∑ j : ZMod 3, ∫ t in Ioo (1 / 2 - s) (1 / 2), f_ij j t := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              have h := htrunc_12 j
              simpa [sub_sub] using h
      _ = low i s + high i s := by
            rw [hhigh_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ => hlow_term j
  have hhigh_int : ∀ i : ZMod 3, IntegrableOn (high i) (Ioo (0 : ℝ) (1 / 2)) volume := fun i =>
    (show IntegrableOn _ (Ioo (0 : ℝ) (1 / 2)) volume from (htot_int i).sub (hlow_int i)).congr_fun
      (fun s hs => by dsimp; linarith [htot_split i s hs]) measurableSet_Ioo
  have hslice_eq : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), slice s = ∑ i : ZMod 3, high i s := by
    intro s hs
    dsimp [slice, high]
    rw [← integral_finsetSum]
    · intro i _
      refine integrable_finsetSum _ fun j _ => ?_
      have hmaps : MapsTo (fun t : ℝ => 1 - s - t) (Icc (0 : ℝ) (1 / 2)) (Ioc (0 : ℝ) 1) :=
        fun t ht => ⟨by linarith [hs.2, ht.2], by linarith [hs.1, ht.1]⟩
      have hc : ContinuousOn
          (fun t : ℝ => solZ pos S i s * kernelExt pos S j t * S.g (l - i - j) (1 - s - t))
          (Icc (0 : ℝ) (1 / 2)) :=
        (continuousOn_const.mul (continuousOn_kernelExt pos heps S j)).mul
          ((S.cont (l - i - j)).comp (continuous_const.sub continuous_id).continuousOn hmaps)
      have hsub : Ioo (1 / 2 - s) (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) :=
        fun t ht => ⟨by linarith [hs.2, ht.1], ht.2.le⟩
      exact ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set hsub).congr_fun
        (fun t ht => by
          dsimp only
          have ht0 : t ≠ 0 := by linarith [hs.2, ht.1]
          rw [kernelExt_eq_volterraKernel pos heps S j ht0]) measurableSet_Ioo
  have hslice_int : IntegrableOn slice (Ioo (0 : ℝ) (1 / 2)) volume :=
    (show IntegrableOn _ (Ioo (0 : ℝ) (1 / 2)) volume from
      integrable_finsetSum _ fun i _ => hhigh_int i).congr_fun
      (fun s hs => (hslice_eq s hs).symm) measurableSet_Ioo
  refine ⟨hslice_int, ?_⟩
  -- Step 3: Use `solZ_resolvent_eq` (`H = (1 - s) Z - H * Z`) and Fubini on `U_tri` to cancel `low`!
  have hH_decomp : ∀ i : ZMod 3,
      (∫ s in Ioo (0 : ℝ) (1 / 2), volterraKernel eps S.g i s * S.g (l - i) (1 - s)) =
        (∫ s in Ioo (0 : ℝ) (1 / 2), tot i s) -
          ∫ u in Ioo (0 : ℝ) (1 / 2),
            mod3Conv (volterraKernel eps S.g) (solZ pos S) i u * S.g (l - i) (1 - u) := by
    intro i
    have hconv_int :
        IntegrableOn
          (fun u : ℝ => mod3Conv (volterraKernel eps S.g) (solZ pos S) i u * S.g (l - i) (1 - u))
          (Ioo (0 : ℝ) (1 / 2)) volume := by
      have hc : ContinuousOn
          (fun u : ℝ => mod3Conv (kernelExt pos S) (solZ pos S) i u * g_c (l - i) (1 - u))
          (Icc (0 : ℝ) (1 / 2)) :=
        (continuousOn_mod3Conv_Icc (continuousOn_kernelExt pos heps S) hres.1 i).mul
          ((hgc_cont (l - i)).comp (continuous_const.sub continuous_id)).continuousOn
      refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun u hu => ?_)
        measurableSet_Ioo
      dsimp only
      rw [hgc_eq (l - i) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      congr 1
      unfold mod3Conv
      refine Finset.sum_congr rfl fun j _ =>
        setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [kernelExt_eq_volterraKernel pos heps S j ht.1.ne']
    rw [← integral_sub (htot_int i) hconv_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hz_eq := hres.2.2 i ⟨hs.1.le, hs.2.le⟩
    rw [kernelExt_eq_volterraKernel pos heps S i hs.1.ne'] at hz_eq
    dsimp [tot]
    have : volterraKernel eps S.g i s =
        (1 - s) * solZ pos S i s - mod3Conv (volterraKernel eps S.g) (solZ pos S) i s := by
      linarith
    rw [this]
    ring
  -- Fubini equality: `∑ i, ∫ s, low i s = ∑ i', ∫ u, (H * Z) i' u * g (l - i') (1 - u)`:
  have hlow_eq_I2 :
      (∑ i : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2), low i s) =
        ∑ i' : ZMod 3, ∫ u in Ioo (0 : ℝ) (1 / 2),
          mod3Conv (volterraKernel eps S.g) (solZ pos S) i' u * S.g (l - i') (1 - u) := by
    let V_tri : Set (ℝ × ℝ) := { q : ℝ × ℝ | q.2 < q.1 }
    let Ω_tri : ZMod 3 → ZMod 3 → ℝ × ℝ → ℝ :=
      fun i j q => V_tri.indicator
        (fun q => K_c j q.2 * Z_c i (q.1 - q.2) * g_c (l - i - j) (1 - q.1)) q
    have hΩ_int : ∀ i j : ZMod 3,
        IntegrableOn (Ω_tri i j) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2))
          (volume.prod volume) := by
      intro i j
      have hcont : Continuous
          (fun q : ℝ × ℝ => K_c j q.2 * Z_c i (q.1 - q.2) * g_c (l - i - j) (1 - q.1)) :=
        (((hKc_cont j).comp continuous_snd).mul
          ((hZc_cont i).comp (continuous_fst.sub continuous_snd))).mul
          ((hgc_cont (l - i - j)).comp (continuous_const.sub continuous_fst))
      have hV_meas : MeasurableSet V_tri :=
        (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hcomp : IsCompact (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) :=
        isCompact_Icc.prod isCompact_Icc
      exact ((hcont.continuousOn.integrableOn_compact hcomp).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).indicator hV_meas
    have hpair_eq : ∀ i j : ZMod 3,
        (∫ s in Ioo (0 : ℝ) (1 / 2), ∫ t in Ioo (0 : ℝ) (1 / 2), Ψ_tri i j (s, t)) =
          ∫ u in Ioo (0 : ℝ) (1 / 2), ∫ t in Ioo (0 : ℝ) (1 / 2), Ω_tri i j (u, t) := by
      intro i j
      have hΨ_swap : IntegrableOn (fun z : ℝ × ℝ => Ψ_tri i j z.swap)
          (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) (volume.prod volume) := by
        simpa [Function.comp_def] using (hΨ_int i j).swap
      have hΩ_swap : IntegrableOn (fun z : ℝ × ℝ => Ω_tri i j z.swap)
          (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) (volume.prod volume) := by
        simpa [Function.comp_def] using (hΩ_int i j).swap
      rw [← setIntegral_prod _ (hΨ_int i j), ← setIntegral_prod_swap,
        setIntegral_prod _ hΨ_swap,
        ← setIntegral_prod _ (hΩ_int i j), ← setIntegral_prod_swap,
        setIntegral_prod _ hΩ_swap]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      change (∫ s in Ioo (0 : ℝ) (1 / 2), Ψ_tri i j (s, t)) =
        ∫ u in Ioo (0 : ℝ) (1 / 2), Ω_tri i j (u, t)
      let θ : ℝ → ℝ := fun s => Z_c i s * K_c j t * g_c (l - i - j) (1 - s - t)
      have hθ_cont : Continuous θ :=
        ((hZc_cont i).mul continuous_const).mul
          ((hgc_cont (l - i - j)).comp
            ((continuous_const.sub continuous_id).sub continuous_const))
      have hlhs_cut :
          (∫ s in Ioo (0 : ℝ) (1 / 2), Ψ_tri i j (s, t)) =
            ∫ s in (0 : ℝ)..(1 / 2 - t), θ s := by
        have hint_A : IntegrableOn (fun s : ℝ => Ψ_tri i j (s, t)) (Ioc (0 : ℝ) (1 / 2 - t)) volume := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          refine (hθ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs => ?_)
            measurableSet_Ioo
          have hmem : (s, t) ∈ U_tri := by show s + t < 1 / 2; linarith [hs.2]
          dsimp [Ψ_tri, Φ_tri, θ]; unfold Set.indicator; simp [hmem]
        have hint_B : IntegrableOn (fun s : ℝ => Ψ_tri i j (s, t)) (Ioc (1 / 2 - t) (1 / 2)) volume := by
          refine (integrableOn_zero (s := Ioc (1 / 2 - t) (1 / 2))).congr_fun (fun s hs => ?_)
            measurableSet_Ioc
          have hnot : (s, t) ∉ U_tri := by show ¬ (s + t < 1 / 2); linarith [hs.1]
          dsimp [Ψ_tri]; unfold Set.indicator; simp [hnot]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.2])).mpr hint_A)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1])).mpr hint_B)]
        have hB0 : (∫ s in (1 / 2 - t)..(1 / 2), Ψ_tri i j (s, t)) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith [ht.1])]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          have hnot : (s, t) ∉ U_tri := by show ¬ (s + t < 1 / 2); linarith [hs.1]
          dsimp [Ψ_tri]; unfold Set.indicator; simp [hnot]
        rw [hB0, add_zero, intervalIntegral.integral_of_le (by linarith [ht.2]),
          intervalIntegral.integral_of_le (by linarith [ht.2]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hmem : (s, t) ∈ U_tri := by show s + t < 1 / 2; linarith [hs.2]
        dsimp [Ψ_tri, Φ_tri, θ]; unfold Set.indicator; simp [hmem]
      have hrhs_cut :
          (∫ u in Ioo (0 : ℝ) (1 / 2), Ω_tri i j (u, t)) =
            ∫ u in t..(1 / 2 : ℝ), θ (u - t) := by
        have hint_A : IntegrableOn (fun u : ℝ => Ω_tri i j (u, t)) (Ioc (0 : ℝ) t) volume := by
          refine (integrableOn_zero (s := Ioc (0 : ℝ) t)).congr_fun (fun u hu => ?_)
            measurableSet_Ioc
          have hnot : (u, t) ∉ V_tri := by show ¬ (t < u); linarith [hu.2]
          dsimp [Ω_tri]; unfold Set.indicator; simp [hnot]
        have hint_B : IntegrableOn (fun u : ℝ => Ω_tri i j (u, t)) (Ioc t (1 / 2 : ℝ)) volume := by
          have hsub_cont : Continuous (fun u : ℝ => θ (u - t)) :=
            hθ_cont.comp (continuous_id.sub continuous_const)
          refine (hsub_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
            (fun u hu => ?_) measurableSet_Ioc
          have hmem : (u, t) ∈ V_tri := hu.1
          dsimp [Ω_tri, θ]; unfold Set.indicator; simp only [hmem, ↓reduceIte]
          rw [show 1 - (u - t) - t = 1 - u by ring]; ring
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr hint_A)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mpr hint_B)]
        have hA0 : (∫ u in (0 : ℝ)..t, Ω_tri i j (u, t)) = 0 := by
          rw [intervalIntegral.integral_of_le ht.1.le]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
          have hnot : (u, t) ∉ V_tri := by show ¬ (t < u); linarith [hu.2]
          dsimp [Ω_tri]; unfold Set.indicator; simp [hnot]
        rw [hA0, zero_add, intervalIntegral.integral_of_le ht.2.le,
          intervalIntegral.integral_of_le ht.2.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hmem : (u, t) ∈ V_tri := hu.1
        dsimp [Ω_tri, θ]; unfold Set.indicator; simp only [hmem, ↓reduceIte]
        rw [show 1 - (u - t) - t = 1 - u by ring]; ring
      rw [hlhs_cut, hrhs_cut]
      have htrans := intervalIntegral.integral_comp_sub_right (f := θ) (a := t) (b := 1 / 2) t
      rw [htrans, sub_self]
    -- Now evaluate `∫ t in Ioo 0 (1/2), Ω_tri i j (u, t)` for `u ∈ Ioo 0 (1/2)` and sum over `(i, j)`:
    have hΩ_slice : ∀ i j : ZMod 3, ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        (∫ t in Ioo (0 : ℝ) (1 / 2), Ω_tri i j (u, t)) =
          (∫ t in Ioo 0 u, volterraKernel eps S.g j t * solZ pos S i (u - t)) *
            S.g (l - i - j) (1 - u) := by
      intro i j u hu
      let ψ : ℝ → ℝ := fun t => K_c j t * Z_c i (u - t) * g_c (l - i - j) (1 - u)
      have hψ_cont : Continuous ψ :=
        ((hKc_cont j).mul ((hZc_cont i).comp (continuous_const.sub continuous_id))).mul
          continuous_const
      have hint_A : IntegrableOn (fun t : ℝ => Ω_tri i j (u, t)) (Ioc 0 u) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        refine (hψ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht => ?_)
          measurableSet_Ioo
        have hmem : (u, t) ∈ V_tri := ht.2
        dsimp [Ω_tri, ψ]; unfold Set.indicator; simp [hmem]
      have hint_B : IntegrableOn (fun t : ℝ => Ω_tri i j (u, t)) (Ioc u (1 / 2 : ℝ)) volume := by
        refine (integrableOn_zero (s := Ioc u (1 / 2 : ℝ))).congr_fun (fun t ht => ?_)
          measurableSet_Ioc
        have hnot : (u, t) ∉ V_tri := by show ¬ (t < u); linarith [ht.1]
        dsimp [Ω_tri]; unfold Set.indicator; simp [hnot]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := 0) (y := 1 / 2),
        ← intervalIntegral.integral_of_le (by norm_num),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mpr hint_A)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2.le).mpr hint_B)]
      have hB0 : (∫ t in u..(1 / 2 : ℝ), Ω_tri i j (u, t)) = 0 := by
        rw [intervalIntegral.integral_of_le hu.2.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hnot : (u, t) ∉ V_tri := by show ¬ (t < u); linarith [ht.1]
        dsimp [Ω_tri]; unfold Set.indicator; simp [hnot]
      rw [hB0, add_zero, intervalIntegral.integral_of_le hu.1.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hmem : (u, t) ∈ V_tri := ht.2
      dsimp [Ω_tri]; unfold Set.indicator; simp only [hmem, ↓reduceIte]
      rw [hKc_eq j ⟨ht.1, ht.2.le.trans hu.2.le⟩,
        hZc_eq i ⟨by linarith [ht.2], by linarith [ht.1, hu.2]⟩,
        hgc_eq (l - i - j) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    have hlhs_expand :
        (∑ i : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2), low i s) =
          ∑ i : ZMod 3, ∑ j : ZMod 3,
            ∫ s in Ioo (0 : ℝ) (1 / 2), ∫ t in Ioo (0 : ℝ) (1 / 2), Ψ_tri i j (s, t) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [low]
      rw [integral_finsetSum]
      intro j _
      have hp := hΨ_int i j
      rw [IntegrableOn, ← Measure.prod_restrict] at hp
      exact hp.integral_prod_left
    rw [hlhs_expand]
    simp_rw [hpair_eq]
    -- Swap `∑ i` and `∑ j`, then reindex `i ↦ i' - j` via `Equiv.subRight j`:
    rw [Finset.sum_comm]
    have hreindex :
        (∑ j : ZMod 3, ∑ i : ZMod 3,
          ∫ u in Ioo (0 : ℝ) (1 / 2), ∫ t in Ioo (0 : ℝ) (1 / 2), Ω_tri i j (u, t)) =
        ∑ j : ZMod 3, ∑ i' : ZMod 3,
          ∫ u in Ioo (0 : ℝ) (1 / 2), ∫ t in Ioo (0 : ℝ) (1 / 2), Ω_tri (i' - j) j (u, t) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Equiv.sum_comp (Equiv.subRight j)
        (fun i => ∫ u in Ioo (0 : ℝ) (1 / 2), ∫ t in Ioo (0 : ℝ) (1 / 2), Ω_tri i j (u, t))).symm
    rw [hreindex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      unfold mod3Conv
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΩ_slice (i' - j) j u hu]
      have hidx : l - (i' - j) - j = l - i' := by ring
      rw [hidx]
    · intro j _
      have hp := hΩ_int (i' - j) j
      rw [IntegrableOn, ← Measure.prod_restrict] at hp
      exact hp.integral_prod_left
  -- Combine `hg1_trunc`, `hH_decomp`, `htot_split`, and `hlow_eq_I2`!
  rw [hg1_trunc]
  calc
    (∑ i : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2),
        volterraKernel eps S.g i s * S.g (l - i) (1 - s))
      = (∑ i : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2), tot i s) -
          ∑ i : ZMod 3, ∫ u in Ioo (0 : ℝ) (1 / 2),
            mod3Conv (volterraKernel eps S.g) (solZ pos S) i u * S.g (l - i) (1 - u) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => hH_decomp i
    _ = (∑ i : ZMod 3, ((∫ s in Ioo (0 : ℝ) (1 / 2), low i s) +
          ∫ s in Ioo (0 : ℝ) (1 / 2), high i s)) -
          ∑ i : ZMod 3, ∫ u in Ioo (0 : ℝ) (1 / 2),
            mod3Conv (volterraKernel eps S.g) (solZ pos S) i u * S.g (l - i) (1 - u) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← integral_add (hlow_int i) (hhigh_int i)]
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs => htot_split i s hs
    _ = ∑ i : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2), high i s := by
          rw [Finset.sum_add_distrib, hlow_eq_I2]
          ring
    _ = ∫ s in Ioo (0 : ℝ) (1 / 2), slice s := by
          rw [← integral_finsetSum _ fun i _ => hhigh_int i]
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs => (hslice_eq s hs).symm

/-- `R03` (`a1bec14e3025009c`): any positive Volterra solutions for `ε = +1` and `ε = -1`
satisfy `0 < D_+ ≤ 0.991 * D_-`. -/
theorem volterraDistinctLimits_proof : VolterraDistinctLimitsProp := by
  intro D_plus D_minus ⟨S_plus⟩ ⟨S_minus⟩
  have hDp_eq : D_plus = S_plus.g 2 1 :=
    S_plus.endpoint.trans (by simp; exact congrArg (fun x => S_plus.g x 1) (by decide))
  have hDm_eq : D_minus = S_minus.g 1 1 :=
    S_minus.endpoint.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hDp_eq]
    exact S_plus.pos 2 1 zero_lt_one le_rfl
  · rw [hDp_eq, hDm_eq]
    have hA_plus := volterra_formula_A true (by unfold eps_q; norm_num) S_plus 2
    have hA_minus := volterra_formula_A false (by unfold eps_q; norm_num) S_minus 1
    rw [hA_plus.2, hA_minus.2, ← integral_const_mul]
    refine setIntegral_mono_on hA_plus.1 (hA_minus.1.const_mul (991 / 1000 : ℝ))
      measurableSet_Ioo fun s hs => ?_
    -- Compare inner `t`-integrals on `Ioo (1/2 - s) (1/2)` for fixed `s ∈ Ioo 0 (1/2)`:
    have hres_p := solZ_resolvent_eq true (by unfold eps_q; norm_num) S_plus
    have hres_m := solZ_resolvent_eq false (by unfold eps_q; norm_num) S_minus
    have hint_inner : ∀ {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
        (S : VolterraSolution eps D) (l : ZMod 3),
        IntegrableOn
          (fun t : ℝ => ∑ i : ZMod 3, ∑ j : ZMod 3,
            solZ pos S i s * volterraKernel eps S.g j t * S.g (l - i - j) (1 - s - t))
          (Ioo (1 / 2 - s) (1 / 2)) volume := by
      intro eps D pos heps S l
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have hmaps : MapsTo (fun t : ℝ => 1 - s - t) (Icc (0 : ℝ) (1 / 2)) (Ioc (0 : ℝ) 1) :=
        fun t ht => ⟨by linarith [hs.2, ht.2], by linarith [hs.1, ht.1]⟩
      have hc : ContinuousOn
          (fun t : ℝ => solZ pos S i s * kernelExt pos S j t * S.g (l - i - j) (1 - s - t))
          (Icc (0 : ℝ) (1 / 2)) :=
        (continuousOn_const.mul (continuousOn_kernelExt pos heps S j)).mul
          ((S.cont (l - i - j)).comp (continuous_const.sub continuous_id).continuousOn hmaps)
      have hsub : Ioo (1 / 2 - s) (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) :=
        fun t ht => ⟨by linarith [hs.2, ht.1], ht.2.le⟩
      exact ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set hsub).congr_fun
        (fun t ht => by
          dsimp only
          have ht0 : t ≠ 0 := by linarith [hs.2, ht.1]
          rw [kernelExt_eq_volterraKernel pos heps S j ht0]) measurableSet_Ioo
    have hint_p := hint_inner true (by unfold eps_q; norm_num) S_plus 2
    have hint_m := hint_inner false (by unfold eps_q; norm_num) S_minus 1
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_p (hint_m.const_mul (991 / 1000 : ℝ)) measurableSet_Ioo
      fun t ht => ?_
    have ht0 : 0 < t := by linarith [hs.2, ht.1]
    have ht12 : t ≤ 1 / 2 := ht.2.le
    let w : ℝ := 1 - s - t
    have hw0 : 0 < w := by dsimp [w]; linarith [hs.2, ht.2]
    have hw12 : w ≤ 1 / 2 := by dsimp [w]; linarith [ht.1]
    have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
    have hy_mem : ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
        0 < yOfT r ∧ yOfT r ≤ yMax_r03 ∧ yOfT r ∈ Icc (0 : ℝ) 1 ∧
        (yOfT r) ^ ((1 : ℝ) / 3) ∈ Icc (0 : ℝ) 1 ∧
        ((yOfT r) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = yOfT r ∧
        L_r03 ^ ((1 : ℝ) / 3) * (yOfT r) ^ ((1 : ℝ) / 3) = (r_r03 * r) ^ ((1 : ℝ) / 3) := by
      intro r hr0 hr12
      have hy0 : 0 < yOfT r := mul_pos (div_pos r_r03_pos hL_pos) hr0
      have hymax : yOfT r ≤ yMax_r03 := by
        unfold yOfT yMax_r03
        have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
        have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hr12 hpos
      have hy1 : yOfT r ≤ 1 := hymax.trans yMax_r03_bounds.2.le
      have hz_nn : 0 ≤ (yOfT r) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hy0.le _
      have hz_le1 : (yOfT r) ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by norm_num)
      have hcube : ((yOfT r) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = yOfT r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
        norm_num
      have hLz : L_r03 ^ ((1 : ℝ) / 3) * (yOfT r) ^ ((1 : ℝ) / 3) = (r_r03 * r) ^ ((1 : ℝ) / 3) := by
        rw [← Real.mul_rpow hL_pos.le hy0.le, L_mul_yOfT]
      exact ⟨hy0, hymax, ⟨hy0.le, hy1⟩, ⟨hz_nn, hz_le1⟩, hcube, hLz⟩
    have hs_p := hy_mem hs.1 hs.2.le
    have ht_p := hy_mem ht0 ht12
    have hw_p := hy_mem hw0 hw12
    let z₁ : ℝ := (yOfT s) ^ ((1 : ℝ) / 3)
    let z₂ : ℝ := (yOfT t) ^ ((1 : ℝ) / 3)
    let z₃ : ℝ := (yOfT w) ^ ((1 : ℝ) / 3)
    let jac : ℝ := (r_r03 * (r_r03 * w) ^ ((1 : ℝ) / 3))⁻¹
    have hjac_pos : 0 < jac :=
      inv_pos.mpr (mul_pos r_r03_pos (Real.rpow_pos_of_pos (mul_pos r_r03_pos hw0) _))
    -- Relate `barZ`, `polyVecX`, `polyVecP`, and `polyVecV` at `s, t, w`:
    have hbarZ_eq_polyX : ∀ (pos : Bool) (i : Fin 3),
        barZ pos (i.val : ZMod 3) s = polyVecX pos i z₁ := by
      intro pos i
      unfold barZ polyVecX
      have hmem : 0 ≤ s ∧ s ≤ 1 / 2 := ⟨hs.1.le, hs.2.le⟩
      have hi_idx : (⟨((i.val : ZMod 3).val), ZMod.val_lt (i.val : ZMod 3)⟩ : Fin 3) = i := by
        ext; exact ZMod.val_natCast_of_lt i.isLt
      simp only [hmem, hi_idx]
      dsimp [z₁]
      rw [hs_p.2.2.2.2.1, hs_p.2.2.2.2.2, ← Real.rpow_natCast,
        ← Real.rpow_mul (mul_pos r_r03_pos hs.1).le]
      congr 2; congr 1
      fin_cases i <;> (dsimp [qExpX]; norm_num)
    have hker_vs_polyP : ∀ {eps D : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
        (S : VolterraSolution eps D) (j : Fin 3),
        volterraKernel eps S.g (j.val : ZMod 3) t =
          bVec_r03 j * ((r_r03 * t) ^ ((1 : ℝ) / 3)) ^ qExpX j * solP pos S j (yOfT t) ∧
        polyVecP pos j z₂ =
          bVec_r03 j * ((r_r03 * t) ^ ((1 : ℝ) / 3)) ^ qExpX j * barP_eval pos j (yOfT t) := by
      intro eps D pos heps S j
      have hk := volterraKernel_eq_bVec_mul_solP pos heps S j ht0 ht12
      have hpow : (r_r03 * t) ^ ((beta_q j : ℝ) - 1) = ((r_r03 * t) ^ ((1 : ℝ) / 3)) ^ qExpX j := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos r_r03_pos ht0).le]
        congr 1
        fin_cases j <;> (dsimp [qExpX]; norm_num)
      refine ⟨by rw [hk, hpow], ?_⟩
      unfold polyVecP
      dsimp [z₂]
      rw [ht_p.2.2.2.2.1, ht_p.2.2.2.2.2]
    have hg_vs_polyV : ∀ {eps D : ℝ} (pos : Bool) (S : VolterraSolution eps D) (k : Fin 3),
        S.g (k.val : ZMod 3) w =
          jac * (bVec_r03 k * ((r_r03 * w) ^ ((1 : ℝ) / 3)) ^ qExpV k * solV S k (yOfT w)) ∧
        jac * polyVecV pos k z₃ =
          jac * (bVec_r03 k * ((r_r03 * w) ^ ((1 : ℝ) / 3)) ^ qExpV k * barV_eval pos k (yOfT w)) := by
      intro eps D pos S k
      have hyw_pos : 0 < yOfT w := hw_p.1
      have hsol : S.g (k.val : ZMod 3) w =
          r_r03⁻¹ * (bVec_r03 k * (r_r03 * w) ^ ((alpha_q k : ℝ) - 1) * solV S k (yOfT w)) := by
        unfold solV
        simp only [not_le.mpr hyw_pos, ↓reduceIte, tOfY_yOfT, L_mul_yOfT]
        have hbk_ne : bVec_r03 k ≠ 0 := (bVec_r03_pos k).ne'
        have hpow_ne : (r_r03 * w) ^ ((alpha_q k : ℝ) - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos (mul_pos r_r03_pos hw0) _).ne'
        have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
        field_simp [hbk_ne, hpow_ne, hr_ne]
      have huw_pos : 0 < r_r03 * w := mul_pos r_r03_pos hw0
      have hpow : (r_r03 * w) ^ ((alpha_q k : ℝ) - 1) =
          ((r_r03 * w) ^ ((1 : ℝ) / 3))⁻¹ * ((r_r03 * w) ^ ((1 : ℝ) / 3)) ^ qExpV k := by
        rw [← Real.rpow_neg huw_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul huw_pos.le, ← Real.rpow_add huw_pos]
        congr 1
        fin_cases k <;> (dsimp [qExpV]; norm_num)
      refine ⟨?_, ?_⟩
      · rw [hsol, hpow]
        dsimp [jac]
        rw [mul_inv]
        ring
      · unfold polyVecV
        dsimp [z₃]
        rw [hw_p.2.2.2.2.1, hw_p.2.2.2.2.2]
    -- Upper bound on `+` (`pos = true`, `eps = 1`, `l = 2`):
    have hplus_le :
        (∑ i : ZMod 3, ∑ j : ZMod 3,
          solZ true S_plus i s * volterraKernel 1 S_plus.g j t * S_plus.g (2 - i - j) w) ≤
        jac * ∑ i : Fin 3, ∑ j : Fin 3,
          polyVecX true i z₁ * polyVecP true j z₂ *
            polyVecV true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃ := by
      rw [zmod3_sum_eq_fin3]
      simp_rw [zmod3_sum_eq_fin3]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      let k : Fin 3 := ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hk_mod : (2 : ZMod 3) - (i.val : ZMod 3) - (j.val : ZMod 3) = (k.val : ZMod 3) := by
        have hmod2 : ∀ a b : Fin 3,
            (2 : ZMod 3) - (a.val : ZMod 3) - (b.val : ZMod 3) =
              (((2 + 3 - a.val + 3 - b.val) % 3 : ℕ) : ZMod 3) := by decide
        exact hmod2 i j
      rw [hk_mod]
      have hZ_le : solZ true S_plus (i.val : ZMod 3) s ≤ polyVecX true i z₁ := by
        have hz := solZ_comparison true (by unfold eps_q; norm_num) S_plus (i.val : ZMod 3)
          ⟨hs.1.le, hs.2.le⟩
        rw [hbarZ_eq_polyX true i] at hz
        linarith
      have hZ_nn : 0 ≤ solZ true S_plus (i.val : ZMod 3) s := hres_p.2.1 _ _
      have hP_pair := hker_vs_polyP true (by unfold eps_q; norm_num) S_plus j
      have hP_cmp := (solVP_comparison true (by unfold eps_q; norm_num) S_plus j
        ⟨ht_p.1.le, ht_p.2.1⟩).2
      have hP_le : volterraKernel 1 S_plus.g (j.val : ZMod 3) t ≤ polyVecP true j z₂ := by
        rw [hP_pair.1, hP_pair.2]
        exact mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (bVec_r03_pos j).le
            (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos ht0).le _) _))
      have hP_nn : 0 ≤ volterraKernel 1 S_plus.g (j.val : ZMod 3) t := by
        have hP_pos : 0 < solP true S_plus j (yOfT t) := by
          unfold solP solV
          simp only [not_le.mpr ht_p.1, ↓reduceIte, tOfY_yOfT]
          exact mul_pos (inv_pos.mpr (invM_pos true j ht_p.2.2.1))
            (div_pos (mul_pos r_r03_pos (S_plus.pos _ t ht0 (by linarith)))
              (mul_pos (bVec_r03_pos j)
                (Real.rpow_pos_of_pos (mul_pos hL_pos ht_p.1) _)))
        rw [hP_pair.1]
        exact mul_nonneg (mul_nonneg (bVec_r03_pos j).le
          (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos ht0).le _) _)) hP_pos.le
      have hV_pair := hg_vs_polyV true S_plus k
      have hV_cmp := (solVP_comparison true (by unfold eps_q; norm_num) S_plus k
        ⟨hw_p.1.le, hw_p.2.1⟩).1
      have hV_le : S_plus.g (k.val : ZMod 3) w ≤ jac * polyVecV true k z₃ := by
        rw [hV_pair.1, hV_pair.2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (bVec_r03_pos k).le
              (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos hw0).le _) _)))
          hjac_pos.le
      have hV_nn : 0 ≤ S_plus.g (k.val : ZMod 3) w :=
        (S_plus.pos _ w hw0 (by linarith)).le
      calc
        solZ true S_plus (i.val : ZMod 3) s * volterraKernel 1 S_plus.g (j.val : ZMod 3) t *
            S_plus.g (k.val : ZMod 3) w
          ≤ (polyVecX true i z₁ * polyVecP true j z₂) * (jac * polyVecV true k z₃) :=
            mul_le_mul (mul_le_mul hZ_le hP_le hP_nn (hZ_nn.trans hZ_le)) hV_le hV_nn
              (mul_nonneg (hZ_nn.trans hZ_le) (hP_nn.trans hP_le))
        _ = jac * (polyVecX true i z₁ * polyVecP true j z₂ * polyVecV true k z₃) := by ring
    -- Lower bound on `-` (`pos = false`, `eps = -1`, `l = 1`):
    have hminus_ge :
        jac * ∑ i : Fin 3, ∑ j : Fin 3,
          polyVecX false i z₁ * polyVecP false j z₂ *
            polyVecV false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃ ≤
        ∑ i : ZMod 3, ∑ j : ZMod 3,
          solZ false S_minus i s * volterraKernel (-1) S_minus.g j t * S_minus.g (1 - i - j) w := by
      rw [zmod3_sum_eq_fin3]
      simp_rw [zmod3_sum_eq_fin3]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      let k : Fin 3 := ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hk_mod : (1 : ZMod 3) - (i.val : ZMod 3) - (j.val : ZMod 3) = (k.val : ZMod 3) := by
        have hmod1 : ∀ a b : Fin 3,
            (1 : ZMod 3) - (a.val : ZMod 3) - (b.val : ZMod 3) =
              (((1 + 3 - a.val + 3 - b.val) % 3 : ℕ) : ZMod 3) := by decide
        exact hmod1 i j
      rw [hk_mod]
      have hZ_ge : polyVecX false i z₁ ≤ solZ false S_minus (i.val : ZMod 3) s := by
        have hz := solZ_comparison false (by unfold eps_q; norm_num) S_minus (i.val : ZMod 3)
          ⟨hs.1.le, hs.2.le⟩
        rw [hbarZ_eq_polyX false i] at hz
        linarith
      have hX_nn : 0 ≤ polyVecX false i z₁ := by
        rw [← hbarZ_eq_polyX false i]
        exact barZ_nonneg false _ _
      have hP_pair := hker_vs_polyP false (by unfold eps_q; norm_num) S_minus j
      have hP_cmp := (solVP_comparison false (by unfold eps_q; norm_num) S_minus j
        ⟨ht_p.1.le, ht_p.2.1⟩).2
      have hP_ge : polyVecP false j z₂ ≤ volterraKernel (-1) S_minus.g (j.val : ZMod 3) t := by
        rw [hP_pair.1, hP_pair.2]
        exact mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (bVec_r03_pos j).le
            (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos ht0).le _) _))
      have hp_nn : 0 ≤ polyVecP false j z₂ := by
        rw [hP_pair.2]
        exact mul_nonneg (mul_nonneg (bVec_r03_pos j).le
          (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos ht0).le _) _))
          (barXPV_eval_bounds false j ht_p.2.2.1).2.1.1.le
      have hV_pair := hg_vs_polyV false S_minus k
      have hV_cmp := (solVP_comparison false (by unfold eps_q; norm_num) S_minus k
        ⟨hw_p.1.le, hw_p.2.1⟩).1
      have hV_ge : jac * polyVecV false k z₃ ≤ S_minus.g (k.val : ZMod 3) w := by
        rw [hV_pair.1, hV_pair.2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (bVec_r03_pos k).le
              (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos hw0).le _) _)))
          hjac_pos.le
      have hv_nn : 0 ≤ jac * polyVecV false k z₃ := by
        rw [hV_pair.2]
        exact mul_nonneg hjac_pos.le (mul_nonneg (mul_nonneg (bVec_r03_pos k).le
          (pow_nonneg (Real.rpow_nonneg (mul_pos r_r03_pos hw0).le _) _))
          (barXPV_eval_bounds false k hw_p.2.2.1).2.2.1.le)
      calc
        jac * (polyVecX false i z₁ * polyVecP false j z₂ * polyVecV false k z₃)
          = (polyVecX false i z₁ * polyVecP false j z₂) * (jac * polyVecV false k z₃) := by ring
        _ ≤ solZ false S_minus (i.val : ZMod 3) s * volterraKernel (-1) S_minus.g (j.val : ZMod 3) t *
            S_minus.g (k.val : ZMod 3) w :=
          mul_le_mul (mul_le_mul hZ_ge hP_ge hp_nn (hX_nn.trans hZ_ge)) hV_ge hv_nn
            (mul_nonneg (hX_nn.trans hZ_ge) (hp_nn.trans hP_ge))
    have h991 := product_bound_991 hs_p.2.2.2.1 ht_p.2.2.2.1 hw_p.2.2.2.1
    refine hplus_le.trans ?_
    calc
      jac * ∑ i : Fin 3, ∑ j : Fin 3,
          polyVecX true i z₁ * polyVecP true j z₂ *
            polyVecV true ⟨(2 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃
        ≤ jac * ((991 / 1000 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
            polyVecX false i z₁ * polyVecP false j z₂ *
              polyVecV false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) :=
          mul_le_mul_of_nonneg_left h991 hjac_pos.le
      _ = (991 / 1000 : ℝ) * (jac * ∑ i : Fin 3, ∑ j : Fin 3,
            polyVecX false i z₁ * polyVecP false j z₂ *
              polyVecV false ⟨(1 + 3 - i.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩ z₃) := by
          ring
      _ ≤ (991 / 1000 : ℝ) * ∑ i : ZMod 3, ∑ j : ZMod 3,
            solZ false S_minus i s * volterraKernel (-1) S_minus.g j t *
              S_minus.g (1 - i - j) w :=
          mul_le_mul_of_nonneg_left hminus_ge (by norm_num)

/-! ## 7. Uniqueness of `VolterraSolution` and `DistinctLimitingStrengthsProp` (`R03` L258–266) -/

/-- Uniqueness of positive continuous solutions of `t g = H * g` with the prescribed initial
Gamma asymptotics (`R03` L260–264): near `0` via the `51/52` Beta contraction, followed by
finite-step linear Volterra extension up to `t = 1`. -/
theorem volterraSolution_unique {eps D₁ D₂ : ℝ} (pos : Bool) (heps : eps = (eps_q pos : ℝ))
    (S₁ : VolterraSolution eps D₁) (S₂ : VolterraSolution eps D₂) :
    (∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 → S₁.g l t = S₂.g l t) ∧ D₁ = D₂ := by
  -- Step 1: Near-zero uniqueness on `(0, t₀]` (`t₀ = tOfY δ₀ ∈ (0, 1/2]`) via `51/52` contraction!
  let mReal : Fin 3 → ℝ → ℝ := fun j w => (invM pos j (L_r03 * w))⁻¹
  have hsub_max : Icc 0 yMax_r03 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right yMax_r03_bounds.2.le
  have hm_pos : ∀ j : Fin 3, ∀ w ∈ Icc (0 : ℝ) 1, 0 < mReal j w := fun j w hw =>
    inv_pos.mpr (invM_pos pos j hw)
  have hm_cont : ∀ j : Fin 3, ContinuousOn (mReal j) (Icc (0 : ℝ) 1) := fun j =>
    (continuousOn_invM pos j).inv₀ fun w hw => (invM_pos pos j hw).ne'
  have hL_pos : 0 < L_r03 := by unfold L_r03; norm_num
  have hLr_pos : 0 < L_r03 / r_r03 := div_pos hL_pos r_r03_pos
  have hnear_unique :
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
        ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ t₀ → S₁.g l t = S₂.g l t := by
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := solV_initial_diff pos heps S₁
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := solV_initial_diff pos heps S₂
    let η : ℝ := 1 / 200
    have hη_pos : 0 < η := by dsimp [η]; norm_num
    let τ : ℝ := 1 / 500
    have hτ_pos : 0 < τ := by dsimp [τ]; norm_num
    have h1τ : (1 + τ) * (1 + τ) ≤ 1 + η := by dsimp [τ, η]; norm_num
    have hm0 : ∀ j : Fin 3, ContinuousWithinAt (mReal j) (Icc 0 yMax_r03) 0 ∧ mReal j 0 = 1 := by
      intro j
      refine ⟨((hm_cont j).mono hsub_max) 0 ⟨le_rfl, yMax_r03_bounds.1.le⟩, ?_⟩
      dsimp [mReal]; rw [mul_zero]
      fin_cases j <;> (unfold invM; dsimp; norm_num)
    have hv10 : ∀ j : Fin 3,
        ContinuousWithinAt (solV S₁ j) (Icc 0 yMax_r03) 0 ∧ solV S₁ j 0 = 1 := fun j =>
      ⟨(continuousOn_solV pos heps S₁ j) 0 ⟨le_rfl, yMax_r03_bounds.1.le⟩, by simp [solV]⟩
    have hv20 : ∀ j : Fin 3,
        ContinuousWithinAt (solV S₂ j) (Icc 0 yMax_r03) 0 ∧ solV S₂ j 0 = 1 := fun j =>
      ⟨(continuousOn_solV pos heps S₂ j) 0 ⟨le_rfl, yMax_r03_bounds.1.le⟩, by simp [solV]⟩
    have hex_all : ∀ j : Fin 3, ∃ δj > 0, ∀ w ∈ Icc 0 yMax_r03, w ≤ δj →
        mReal j w ≤ 1 + τ ∧ solV S₁ j w ≤ 1 + τ ∧ solV S₂ j w ≤ 1 + τ := by
      intro j
      obtain ⟨d1, hd1_pos, hd1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hm0 j).1 τ hτ_pos
      obtain ⟨d2, hd2_pos, hd2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hv10 j).1 τ hτ_pos
      obtain ⟨d3, hd3_pos, hd3⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hv20 j).1 τ hτ_pos
      refine ⟨min d1 (min d2 d3) / 2, by positivity, fun w hw hle => ?_⟩
      have hw_lt : ∀ d : ℝ, min d1 (min d2 d3) ≤ d → dist w 0 < d := by
        intro d hd
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hw.1]
        have hpos : 0 < min d1 (min d2 d3) := lt_min hd1_pos (lt_min hd2_pos hd3_pos)
        linarith
      have h_m := hd1 hw (hw_lt d1 (min_le_left _ _))
      have h_v1 := hd2 hw (hw_lt d2 ((min_le_right _ _).trans (min_le_left _ _)))
      have h_v2 := hd3 hw (hw_lt d3 ((min_le_right _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq, (hm0 j).2] at h_m
      rw [Real.dist_eq, (hv10 j).2] at h_v1
      rw [Real.dist_eq, (hv20 j).2] at h_v2
      exact ⟨by linarith [(abs_lt.mp h_m).2], by linarith [(abs_lt.mp h_v1).2],
        by linarith [(abs_lt.mp h_v2).2]⟩
    obtain ⟨δ_0, hδ0_pos, h0⟩ := hex_all 0
    obtain ⟨δ_1, hδ1_pos, h1⟩ := hex_all 1
    obtain ⟨δ_2, hδ2_pos, h2⟩ := hex_all 2
    let δ₀ : ℝ := min yMax_r03 (min (Real.sqrt η / L_r03) (min δ_0 (min δ_1 δ_2)))
    have hδ₀_pos : 0 < δ₀ := lt_min yMax_r03_bounds.1
      (lt_min (div_pos (Real.sqrt_pos.mpr hη_pos) hL_pos)
        (lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos)))
    have hδ₀_max : δ₀ ≤ yMax_r03 := min_le_left _ _
    have hLδ_sq : (L_r03 * δ₀) ^ 2 ≤ η := by
      have hle : L_r03 * δ₀ ≤ Real.sqrt η := by
        rw [← le_div_iff₀' hL_pos]
        exact (min_le_right _ _).trans (min_le_left _ _)
      calc
        (L_r03 * δ₀) ^ 2 ≤ (Real.sqrt η) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hL_pos.le hδ₀_pos.le) hle 2
        _ = η := Real.sq_sqrt hη_pos.le
    have hsolV_nn : ∀ {D : ℝ} (S : VolterraSolution eps D) (j : Fin 3) {w : ℝ},
        w ∈ Icc 0 yMax_r03 → 0 ≤ solV S j w := by
      intro D S j w hw
      unfold solV
      split_ifs with hle0
      · norm_num
      · have hw_pos : 0 < w := not_le.mp hle0
        have ht1 : tOfY w ≤ 1 := by
          have h12 : tOfY w ≤ tOfY yMax_r03 := mul_le_mul_of_nonneg_left hw.2 hLr_pos.le
          have heq12 : tOfY yMax_r03 = 1 / 2 := by
            unfold tOfY yMax_r03; field_simp [r_r03_pos.ne', hL_pos.ne']
          linarith
        exact div_nonneg
          (mul_pos r_r03_pos (S.pos (j.val : ZMod 3) (tOfY w) (mul_pos hLr_pos hw_pos) ht1)).le
          (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos (mul_pos hL_pos hw_pos) _)).le
    have hnear_one : ∀ (j k : Fin 3) {w₁ w₂ : ℝ}, w₁ ∈ Icc 0 δ₀ → w₂ ∈ Icc 0 δ₀ →
        |mReal j w₁ * solV S₁ k w₂| ≤ 1 + η ∧ |mReal j w₁ * solV S₂ j w₁| ≤ 1 + η := by
      intro j k w₁ w₂ hw₁ hw₂
      have hw1m : w₁ ∈ Icc 0 yMax_r03 := ⟨hw₁.1, hw₁.2.trans hδ₀_max⟩
      have hw2m : w₂ ∈ Icc 0 yMax_r03 := ⟨hw₂.1, hw₂.2.trans hδ₀_max⟩
      have hall_bound : ∀ r : Fin 3, ∀ w ∈ Icc 0 δ₀,
          mReal r w ≤ 1 + τ ∧ solV S₁ r w ≤ 1 + τ ∧ solV S₂ r w ≤ 1 + τ := by
        intro r w hw
        have hwm : w ∈ Icc 0 yMax_r03 := ⟨hw.1, hw.2.trans hδ₀_max⟩
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by fin_cases r <;> decide) with rfl | rfl | rfl
        · exact h0 w hwm (hw.2.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        · exact h1 w hwm (hw.2.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        · exact h2 w hwm (hw.2.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have hj := hall_bound j w₁ hw₁
      have hk := hall_bound k w₂ hw₂
      have hm1_nn : 0 ≤ mReal j w₁ := (hm_pos j w₁ (hsub_max hw1m)).le
      have hv1_nn : 0 ≤ solV S₁ k w₂ := hsolV_nn S₁ k hw2m
      have hv2_nn : 0 ≤ solV S₂ j w₁ := hsolV_nn S₂ j hw1m
      rw [abs_of_nonneg (mul_nonneg hm1_nn hv1_nn), abs_of_nonneg (mul_nonneg hm1_nn hv2_nn)]
      exact ⟨(mul_le_mul hj.1 hk.2.1 hv1_nn (by positivity)).trans h1τ,
        (mul_le_mul hj.1 hj.2.2 hv2_nn (by positivity)).trans h1τ⟩
    -- Weighted supremum `S_sup` of `|solV S₁ l y - solV S₂ l y| / y^{4/3}` on `(0, δ₀]`:
    let W_set : Set ℝ :=
      { q | ∃ (l : Fin 3) (y : ℝ), 0 < y ∧ y ≤ δ₀ ∧
        q = |solV S₁ l y - solV S₂ l y| / y ^ ((4 : ℝ) / 3) }
    have hW_ne : W_set.Nonempty :=
      ⟨|solV S₁ 0 δ₀ - solV S₂ 0 δ₀| / δ₀ ^ ((4 : ℝ) / 3), 0, δ₀, hδ₀_pos, le_rfl, rfl⟩
    have hW_bdd : BddAbove W_set := by
      refine ⟨M₁ + M₂, ?_⟩
      rintro q ⟨l, y, hy0, hyδ, rfl⟩
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)]
      have hd1 := (hM₁ l hy0 (hyδ.trans hδ₀_max)).1
      have hd2 := (hM₂ l hy0 (hyδ.trans hδ₀_max)).1
      calc
        |solV S₁ l y - solV S₂ l y|
          ≤ |solV S₁ l y - (1 - (if l = 2 then eps * L_r03 * y / 2 else 0))| +
              |(1 - (if l = 2 then eps * L_r03 * y / 2 else 0)) - solV S₂ l y| :=
            abs_sub_le _ _ _
        _ = |solV S₁ l y - (1 - (if l = 2 then eps * L_r03 * y / 2 else 0))| +
              |solV S₂ l y - (1 - (if l = 2 then eps * L_r03 * y / 2 else 0))| := by
            rw [abs_sub_comm (1 - _)]
        _ ≤ M₁ * y ^ ((4 : ℝ) / 3) + M₂ * y ^ ((4 : ℝ) / 3) := add_le_add hd1 hd2
        _ = (M₁ + M₂) * y ^ ((4 : ℝ) / 3) := by ring
    let S_sup : ℝ := sSup W_set
    have hS_nn : 0 ≤ S_sup := by
      rcases hW_ne with ⟨q, l, y, hy0, hyδ, rfl⟩
      exact le_trans (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hy0.le _))
        (le_csSup hW_bdd ⟨l, y, hy0, hyδ, rfl⟩)
    have hS_contract : S_sup ≤ (996 / 1000 : ℝ) * S_sup := by
      refine csSup_le hW_ne ?_
      rintro q ⟨l, y, hy0, hyδ, rfl⟩
      have hy_pow_pos : 0 < y ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hy0 _
      rw [div_le_iff₀ hy_pow_pos]
      have hy_max : y ≤ yMax_r03 := hyδ.trans hδ₀_max
      rw [solV_eq_betaOpReal pos heps S₁ l hy0 hy_max,
        solV_eq_betaOpReal pos heps S₂ l hy0 hy_max]
      unfold betaOpReal
      simp only [↓reduceIte]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ j : Fin 3,
          |(∑ k : Fin 3,
              if (j.val + k.val) % 3 = l.val then
                ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T)))
              else 0) -
            (∑ k : Fin 3,
              if (j.val + k.val) % 3 = l.val then
                ((cMat_q j k : ℚ) : ℝ) * (L_r03 * y) ^ dShift true j k *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T)))
              else 0)| ≤
            ∑ k : Fin 3,
              (if (j.val + k.val) % 3 = l.val then
                (if dShift true j k = 0 then ((cMat_q j k : ℚ) : ℝ) * (1 + η) * (51 / 52 : ℝ)
                 else ((cMat_q j k : ℚ) : ℝ) * η * (1 + η) * (51 / 52 : ℝ))
              else 0) * (S_sup * y ^ ((4 : ℝ) / 3)) := by
        intro j
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        by_cases hmod : (j.val + k.val) % 3 = l.val
        · simp only [hmod, ↓reduceIte]
          have hc_pos : (0 : ℝ) ≤ (cMat_q j k : ℝ) := by fin_cases j <;> fin_cases k <;> norm_num
          have hLy_nn : 0 ≤ L_r03 * y := mul_nonneg hL_pos.le hy0.le
          have hexp_abs :
              |betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T))) -
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T)))| ≤
              (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) * (51 / 52 : ℝ) := by
            have hcont_pair : ∀ {D : ℝ} (S : VolterraSolution eps D),
                ContinuousOn
                  (fun T : ℝ => solP pos S j (y * T) * solV S k (y * (1 - T)))
                  (Icc (0 : ℝ) 1) := by
              intro D S
              have hm1 : MapsTo (fun T : ℝ => y * T) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
                fun T hT => ⟨mul_nonneg hy0.le hT.1, (mul_le_of_le_one_right hy0.le hT.2).trans hy_max⟩
              have hm2 : MapsTo (fun T : ℝ => y * (1 - T)) (Icc (0 : ℝ) 1) (Icc 0 yMax_r03) :=
                fun T hT => ⟨mul_nonneg hy0.le (sub_nonneg.mpr hT.2),
                  (mul_le_of_le_one_right hy0.le (sub_le_self 1 hT.1)).trans hy_max⟩
              exact ((continuousOn_solP pos heps S j).comp
                (continuous_const.mul continuous_id).continuousOn hm1).mul
                ((continuousOn_solV pos heps S k).comp
                  (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn hm2)
            obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_pair S₁)
            obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_pair S₂)
            have hint1 := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
              (((hcont_pair S₁).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
              (fun T hT => by simpa [Real.norm_eq_abs] using hB1 T (Ioo_subset_Icc_self hT))
            have hint2 := betaExpect_integrable_of_bounded (beta_q_pos j) (alpha_q_pos k)
              (((hcont_pair S₂).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
              (fun T hT => by simpa [Real.norm_eq_abs] using hB2 T (Ioo_subset_Icc_self hT))
            have hcontC : ContinuousOn
                (fun T : ℝ => T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) (Ioo (0 : ℝ) 1) :=
              (ContinuousOn.rpow_const continuousOn_id fun (T : ℝ) (hT : T ∈ Ioo 0 1) => Or.inl hT.1.ne').add
                (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                  fun T hT => Or.inl (sub_pos.mpr hT.2).ne')
            have hintC := betaExpect_integrable_of_bounded (B := 2) (beta_q_pos j) (alpha_q_pos k)
              (hcontC.aestronglyMeasurable measurableSet_Ioo) (fun T hT => by
                rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg hT.1.le _)
                  (Real.rpow_nonneg (sub_nonneg.mpr hT.2.le) _))]
                have h1 : T ^ ((4 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hT.1.le hT.2.le (by norm_num)
                have h2 : (1 - T) ^ ((4 : ℝ) / 3) ≤ 1 :=
                  Real.rpow_le_one (sub_nonneg.mpr hT.2.le) (sub_le_self 1 hT.1.le) (by norm_num)
                linarith)
            have hpw : ∀ T ∈ Ioo (0 : ℝ) 1,
                |solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T)) -
                    solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T))| ≤
                  (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                    (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) := by
              intro T hT
              have hyT_pos : 0 < y * T := mul_pos hy0 hT.1
              have hyT_δ : y * T ≤ δ₀ := (mul_le_of_le_one_right hy0.le hT.2.le).trans hyδ
              have hy1T_pos : 0 < y * (1 - T) := mul_pos hy0 (sub_pos.mpr hT.2)
              have hy1T_δ : y * (1 - T) ≤ δ₀ :=
                (mul_le_of_le_one_right hy0.le (sub_le_self 1 hT.1.le)).trans hyδ
              have hsplit :
                  solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T)) -
                      solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T)) =
                    (mReal j (y * T) * solV S₁ k (y * (1 - T))) *
                      (solV S₁ j (y * T) - solV S₂ j (y * T)) +
                    (mReal j (y * T) * solV S₂ j (y * T)) *
                      (solV S₁ k (y * (1 - T)) - solV S₂ k (y * (1 - T))) := by
                dsimp [solP, mReal]; ring
              rw [hsplit]
              have hn1 := hnear_one j k ⟨hyT_pos.le, hyT_δ⟩ ⟨hy1T_pos.le, hy1T_δ⟩
              have hS1 : |solV S₁ j (y * T) - solV S₂ j (y * T)| ≤
                  S_sup * (y * T) ^ ((4 : ℝ) / 3) := by
                rw [← div_le_iff₀ (Real.rpow_pos_of_pos hyT_pos _)]
                exact le_csSup hW_bdd ⟨j, y * T, hyT_pos, hyT_δ, rfl⟩
              have hS2 : |solV S₁ k (y * (1 - T)) - solV S₂ k (y * (1 - T))| ≤
                  S_sup * (y * (1 - T)) ^ ((4 : ℝ) / 3) := by
                rw [← div_le_iff₀ (Real.rpow_pos_of_pos hy1T_pos _)]
                exact le_csSup hW_bdd ⟨k, y * (1 - T), hy1T_pos, hy1T_δ, rfl⟩
              rw [Real.mul_rpow hy0.le hT.1.le] at hS1
              rw [Real.mul_rpow hy0.le (sub_pos.mpr hT.2).le] at hS2
              calc
                |(mReal j (y * T) * solV S₁ k (y * (1 - T))) *
                      (solV S₁ j (y * T) - solV S₂ j (y * T)) +
                    (mReal j (y * T) * solV S₂ j (y * T)) *
                      (solV S₁ k (y * (1 - T)) - solV S₂ k (y * (1 - T)))|
                  ≤ |mReal j (y * T) * solV S₁ k (y * (1 - T))| *
                      |solV S₁ j (y * T) - solV S₂ j (y * T)| +
                    |mReal j (y * T) * solV S₂ j (y * T)| *
                      |solV S₁ k (y * (1 - T)) - solV S₂ k (y * (1 - T))| := by
                    simpa [abs_mul] using abs_add_le
                      ((mReal j (y * T) * solV S₁ k (y * (1 - T))) *
                        (solV S₁ j (y * T) - solV S₂ j (y * T)))
                      ((mReal j (y * T) * solV S₂ j (y * T)) *
                        (solV S₁ k (y * (1 - T)) - solV S₂ k (y * (1 - T))))
                _ ≤ (1 + η) * (S_sup * (y ^ ((4 : ℝ) / 3) * T ^ ((4 : ℝ) / 3))) +
                    (1 + η) * (S_sup * (y ^ ((4 : ℝ) / 3) * (1 - T) ^ ((4 : ℝ) / 3))) :=
                    add_le_add
                      (mul_le_mul hn1.1 hS1 (abs_nonneg _) (by positivity))
                      (mul_le_mul hn1.2 hS2 (abs_nonneg _) (by positivity))
                _ = (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                      (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) := by ring
            have hbeta_abs :
                |betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T))) -
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T)))| ≤
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => |solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T)) -
                    solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T))|) := by
              unfold betaExpect
              rw [← mul_sub, abs_mul, abs_of_pos (betaNorm_pos (beta_q_pos j) (alpha_q_pos k))]
              refine mul_le_mul_of_nonneg_left ?_
                (betaNorm_pos (beta_q_pos j) (alpha_q_pos k)).le
              rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans_eq ?_
              refine setIntegral_congr_fun measurableSet_Ioo fun T hT => ?_
              rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (betaWeight_nonneg hT)]
            have hintLHS :
                IntegrableOn
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      |solP pos S₁ j (y * T) * solV S₁ k (y * (1 - T)) -
                        solP pos S₂ j (y * T) * solV S₂ k (y * (1 - T))|)
                  (Ioo (0 : ℝ) 1) volume :=
              (show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from (hint1.sub hint2).norm).congr_fun
                (fun T hT => by
                  dsimp
                  rw [← mul_sub, abs_mul, abs_of_nonneg (betaWeight_nonneg hT)])
                measurableSet_Ioo
            have hintRHS :
                IntegrableOn
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                        (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))))
                  (Ioo (0 : ℝ) 1) volume :=
              (show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from
                hintC.const_mul ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)))).congr_fun
                (fun T _ => by dsimp; ring) measurableSet_Ioo
            refine hbeta_abs.trans ((betaExpect_mono (beta_q_pos j) (alpha_q_pos k)
              hintLHS hintRHS hpw).trans ?_)
            have hscale :
                betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                  (fun T => (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                    (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))) =
                (1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                  betaExpect (beta_q j : ℝ) (alpha_q k : ℝ)
                    (fun T => T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)) := by
              unfold betaExpect
              have hfn :
                  (fun T : ℝ =>
                    T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                      ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3)) *
                        (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3)))) =
                  fun T : ℝ =>
                    ((1 + η) * (S_sup * y ^ ((4 : ℝ) / 3))) *
                      (T ^ ((beta_q j : ℝ) - 1) * (1 - T) ^ ((alpha_q k : ℝ) - 1) *
                        (T ^ ((4 : ℝ) / 3) + (1 - T) ^ ((4 : ℝ) / 3))) := by
                ext T; ring
              rw [hfn, integral_const_mul]; ring
            rw [hscale]
            refine mul_le_mul_of_nonneg_left (betaExpect_four_thirds_le ?_ ?_ ?_ ?_) (by positivity)
            · fin_cases j <;> norm_num
            · fin_cases j <;> norm_num
            · fin_cases k <;> norm_num
            · fin_cases k <;> norm_num
          have hd_cases : dShift true j k = 0 ∨ dShift true j k = 2 := by
            fin_cases j <;> fin_cases k <;> decide
          rcases hd_cases with hd0 | hd2
          · simp only [hd0, ↓reduceIte, pow_zero, mul_one, ← mul_sub, abs_mul,
              abs_of_nonneg hc_pos]
            exact (mul_le_mul_of_nonneg_left hexp_abs hc_pos).trans_eq (by ring)
          · simp only [hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, ← mul_sub, abs_mul,
              abs_of_nonneg hc_pos, abs_of_nonneg (sq_nonneg (L_r03 * y))]
            have hLy_sq : (L_r03 * y) ^ 2 ≤ η :=
              (pow_le_pow_left₀ hLy_nn (mul_le_mul_of_nonneg_left hyδ hL_pos.le) 2).trans hLδ_sq
            exact ((mul_le_mul_of_nonneg_left hexp_abs
              (mul_nonneg hc_pos (sq_nonneg (L_r03 * y)))).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hLy_sq hc_pos) (by positivity))).trans_eq (by ring)
        · simp [hmod]
      refine (Finset.sum_le_sum fun j _ => hterm_le j).trans ?_
      simp_rw [← Finset.sum_mul]
      rw [mul_assoc (996 / 1000 : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hS_nn hy_pow_pos.le)
      dsimp [η]
      fin_cases l <;>
        · simp only [Fin.sum_univ_three]
          dsimp [dShift]
          norm_num
    have hS_zero : S_sup = 0 := by linarith
    let t₀ : ℝ := tOfY δ₀
    have ht₀_pos : 0 < t₀ := mul_pos hLr_pos hδ₀_pos
    have ht₀_le : t₀ ≤ 1 / 2 := by
      calc
        t₀ ≤ tOfY yMax_r03 := mul_le_mul_of_nonneg_left hδ₀_max hLr_pos.le
        _ = 1 / 2 := by unfold tOfY yMax_r03; field_simp [r_r03_pos.ne', hL_pos.ne']
    refine ⟨t₀, ht₀_pos, ht₀_le, fun l {t} ht0 htt₀ => ?_⟩
    let j : Fin 3 := ⟨l.val, ZMod.val_lt l⟩
    have hjl : (j.val : ZMod 3) = l := ZMod.natCast_zmod_val l
    let y : ℝ := yOfT t
    have hy0 : 0 < y := mul_pos (div_pos r_r03_pos hL_pos) ht0
    have hyδ : y ≤ δ₀ := by
      calc
        y ≤ yOfT t₀ :=
          mul_le_mul_of_nonneg_left htt₀ (div_pos r_r03_pos hL_pos).le
        _ = δ₀ := yOfT_tOfY δ₀
    have hmem : |solV S₁ j y - solV S₂ j y| / y ^ ((4 : ℝ) / 3) ≤ S_sup :=
      le_csSup hW_bdd ⟨j, y, hy0, hyδ, rfl⟩
    rw [hS_zero, div_le_iff₀ (Real.rpow_pos_of_pos hy0 _), zero_mul] at hmem
    have hv_eq : solV S₁ j y = solV S₂ j y :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hmem (abs_nonneg _)))
    unfold solV at hv_eq
    simp only [not_le.mpr hy0, ↓reduceIte, hjl] at hv_eq
    have hden_ne : bVec_r03 j * (L_r03 * y) ^ ((alpha_q j : ℝ) - 1) ≠ 0 :=
      (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos (mul_pos hL_pos hy0) _)).ne'
    have hrg := (div_left_inj₀ hden_ne).mp hv_eq
    dsimp [y] at hrg
    rw [tOfY_yOfT] at hrg
    exact mul_left_cancel₀ r_r03_pos.ne' hrg
  -- Step 2: Fixed-step Volterra contraction from `(0, T_curr]` to `(0, min 1 (T_curr + δ)]`!
  obtain ⟨t₀, ht₀_pos, ht₀_le12, h0_eq⟩ := hnear_unique
  obtain ⟨M_H1, hMH1_nn, hMH1⟩ := kernelExt_nonneg_and_bdd pos heps S₁
  -- Uniform `C_g * w^{-1/3}` upper bound on `S₂.g` over `w ∈ (0, 1]`:
  have hg2_sing_bdd :
      ∃ C_g : ℝ, 0 < C_g ∧ ∀ (r : ZMod 3) {w : ℝ}, 0 < w → w ≤ 1 →
        S₂.g r w ≤ C_g * w ^ (-1 / 3 : ℝ) := by
    obtain ⟨B_lo0, hBlo0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_solV pos heps S₂ 0)
    obtain ⟨B_lo1, hBlo1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_solV pos heps S₂ 1)
    obtain ⟨B_lo2, hBlo2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_solV pos heps S₂ 2)
    have hhi_sub : Icc (1 / 2 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 :=
      fun w hw => ⟨by linarith [hw.1], hw.2⟩
    obtain ⟨B_hi0, hBhi0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((S₂.cont 0).mono hhi_sub)
    obtain ⟨B_hi1, hBhi1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((S₂.cont 1).mono hhi_sub)
    obtain ⟨B_hi2, hBhi2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((S₂.cont 2).mono hhi_sub)
    let B_V : ℝ := max 1 (max B_lo0 (max B_lo1 B_lo2))
    let B_H : ℝ := max 1 (max B_hi0 (max B_hi1 B_hi2))
    let B_b : ℝ := max (bVec_r03 0) (max (bVec_r03 1) (bVec_r03 2))
    let B_r : ℝ := max (r_r03 ^ (1 : ℝ)) (max (r_r03 ^ (-1 / 3 : ℝ)) (r_r03 ^ (1 / 3 : ℝ)))
    let C_g : ℝ := max B_H (r_r03⁻¹ * B_b * B_r * B_V) + 1
    refine ⟨C_g, by dsimp [C_g, B_H]; positivity, fun r {w} hw0 hw1 => ?_⟩
    by_cases hw12 : w ≤ 1 / 2
    · let j : Fin 3 := ⟨r.val, ZMod.val_lt r⟩
      have hjl : (j.val : ZMod 3) = r := ZMod.natCast_zmod_val r
      have hy0 : 0 < yOfT w := mul_pos (div_pos r_r03_pos hL_pos) hw0
      have hymax : yOfT w ≤ yMax_r03 := by
        unfold yOfT yMax_r03
        have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
        have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hw12 hpos
      have hv_le : solV S₂ j (yOfT w) ≤ B_V := by
        rcases fin3_cases j with hj | hj | hj <;> rw [hj]
        · exact (le_of_norm_le (hBlo0 _ ⟨hy0.le, hymax⟩)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (le_of_norm_le (hBlo1 _ ⟨hy0.le, hymax⟩)).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        · exact (le_of_norm_le (hBlo2 _ ⟨hy0.le, hymax⟩)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      have hb_le : bVec_r03 j ≤ B_b := by
        rcases fin3_cases j with hj | hj | hj <;> rw [hj]
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have hr_le : r_r03 ^ ((alpha_q j : ℝ) - 1) ≤ B_r := by
        rcases fin3_cases j with hj | hj | hj <;> rw [hj]
        · have : (alpha_q 0 : ℝ) - 1 = 1 := by norm_num
          rw [this]; exact le_max_left _ _
        · have : (alpha_q 1 : ℝ) - 1 = -1 / 3 := by norm_num
          rw [this]; exact (le_max_left _ _).trans (le_max_right _ _)
        · have : (alpha_q 2 : ℝ) - 1 = 1 / 3 := by norm_num
          rw [this]; exact (le_max_right _ _).trans (le_max_right _ _)
      have hw_pow_le : w ^ ((alpha_q j : ℝ) - 1) ≤ w ^ (-1 / 3 : ℝ) := by
        have hge : (-1 / 3 : ℝ) ≤ (alpha_q j : ℝ) - 1 := by
          rcases fin3_cases j with hj | hj | hj <;> (rw [hj]; norm_num)
        exact Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hge
      have hSg : S₂.g r w =
          r_r03⁻¹ * bVec_r03 j * r_r03 ^ ((alpha_q j : ℝ) - 1) * solV S₂ j (yOfT w) *
            w ^ ((alpha_q j : ℝ) - 1) := by
        rw [← hjl]
        unfold solV
        simp only [not_le.mpr hy0, ↓reduceIte, tOfY_yOfT, L_mul_yOfT]
        have hbj_ne : bVec_r03 j ≠ 0 := (bVec_r03_pos j).ne'
        have hpow_ne : (r_r03 * w) ^ ((alpha_q j : ℝ) - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos (mul_pos r_r03_pos hw0) _).ne'
        have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
        have hmul_pow := Real.mul_rpow r_r03_pos.le hw0.le (z := (alpha_q j : ℝ) - 1)
        have h1 : S₂.g (j.val : ZMod 3) w =
            r_r03⁻¹ * bVec_r03 j * (r_r03 * w) ^ ((alpha_q j : ℝ) - 1) *
              (r_r03 * S₂.g (j.val : ZMod 3) w /
                (bVec_r03 j * (r_r03 * w) ^ ((alpha_q j : ℝ) - 1))) := by
          field_simp [hbj_ne, hpow_ne, hr_ne]
        exact h1.trans (by rw [hmul_pow]; ring)
      rw [hSg]
      have hv_pos : 0 < solV S₂ j (yOfT w) := by
        unfold solV
        simp only [not_le.mpr hy0, ↓reduceIte, tOfY_yOfT]
        exact div_pos (mul_pos r_r03_pos (S₂.pos _ w hw0 hw1))
          (mul_pos (bVec_r03_pos j) (Real.rpow_pos_of_pos (mul_pos hL_pos hy0) _))
      have hfac_le :
          r_r03⁻¹ * bVec_r03 j * r_r03 ^ ((alpha_q j : ℝ) - 1) * solV S₂ j (yOfT w) ≤ C_g := by
        have h1 : r_r03⁻¹ * bVec_r03 j * r_r03 ^ ((alpha_q j : ℝ) - 1) * solV S₂ j (yOfT w) ≤
            r_r03⁻¹ * B_b * B_r * B_V := by
          have hr_pos_pow : 0 < r_r03 ^ ((alpha_q j : ℝ) - 1) := Real.rpow_pos_of_pos r_r03_pos _
          have hBb_pos : 0 < B_b := lt_of_lt_of_le (bVec_r03_pos 0) (le_max_left _ _)
          have hBr_pos : 0 < B_r := lt_of_lt_of_le (Real.rpow_pos_of_pos r_r03_pos 1) (le_max_left _ _)
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hb_le (inv_pos.mpr r_r03_pos).le) hr_le
              hr_pos_pow.le (mul_nonneg (inv_pos.mpr r_r03_pos).le hBb_pos.le))
            hv_le hv_pos.le
            (mul_nonneg (mul_nonneg (inv_pos.mpr r_r03_pos).le hBb_pos.le) hBr_pos.le)
        dsimp [C_g]
        linarith [le_max_right B_H (r_r03⁻¹ * B_b * B_r * B_V)]
      exact mul_le_mul hfac_le hw_pow_le (Real.rpow_nonneg hw0.le _)
        (by dsimp [C_g, B_H]; positivity)
    · have hw_mem : w ∈ Icc (1 / 2 : ℝ) 1 := ⟨(not_le.mp hw12).le, hw1⟩
      have hg_le_BH : S₂.g r w ≤ B_H := by
        rcases zmod3_cases r with rfl | rfl | rfl
        · exact (le_of_norm_le (hBhi0 w hw_mem)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (le_of_norm_le (hBhi1 w hw_mem)).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        · exact (le_of_norm_le (hBhi2 w hw_mem)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      have hw_ge1 : 1 ≤ w ^ (-1 / 3 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num : (-1 / 3 : ℝ) ≤ 0)
        simpa using this
      have hBH_le : B_H ≤ C_g := by dsimp [C_g]; linarith [le_max_left B_H (r_r03⁻¹ * B_b * B_r * B_V)]
      calc
        S₂.g r w ≤ C_g * 1 := by linarith
        _ ≤ C_g * w ^ (-1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hw_ge1 (by dsimp [C_g, B_H]; positivity)
  -- Uniform Lipschitz bound `|volterraKernel S₁ - volterraKernel S₂| ≤ M_W * |S₁.g - S₂.g|` on `s ≥ t₀`:
  have hkernel_lip :
      ∃ M_W : ℝ, 0 < M_W ∧ ∀ (r : ZMod 3) {s : ℝ}, t₀ ≤ s →
        |volterraKernel eps S₁.g r s - volterraKernel eps S₂.g r s| ≤
          M_W * |S₁.g r s - S₂.g r s| := by
    let w_mult : Fin 3 → ℝ → ℝ := fun j s =>
      r_r03 * (r_r03 * s) ^ ((beta_q j : ℝ) - (alpha_q j : ℝ)) *
        (invM pos j (L_r03 * yOfT s))⁻¹
    have hw_cont : ∀ j : Fin 3, ContinuousOn (w_mult j) (Icc t₀ (1 / 2)) := by
      intro j
      have hmaps_y : MapsTo yOfT (Icc t₀ (1 / 2)) (Icc (0 : ℝ) 1) := by
        intro s hs
        have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
        have hmax : yOfT s ≤ yMax_r03 := by
          unfold yOfT yMax_r03
          have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hs.2 hpos
        exact ⟨mul_nonneg hpos (ht₀_pos.le.trans hs.1), hmax.trans yMax_r03_bounds.2.le⟩
      refine (continuousOn_const.mul
        (((continuous_const.mul continuous_id).continuousOn).rpow_const fun (s : ℝ) (hs : s ∈ Icc t₀ (1 / 2)) =>
          Or.inl (mul_pos r_r03_pos (lt_of_lt_of_le ht₀_pos hs.1)).ne')).mul ?_
      exact ((continuousOn_invM pos j).comp (continuous_const.mul continuous_id).continuousOn
        hmaps_y).inv₀ fun s hs => (invM_pos pos j (hmaps_y hs)).ne'
    obtain ⟨W0, hW0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont 0)
    obtain ⟨W1, hW1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont 1)
    obtain ⟨W2, hW2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont 2)
    let M_W : ℝ := max 1 (max W0 (max W1 W2))
    refine ⟨M_W, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r {s} hts => ?_⟩
    by_cases hs12 : s ≤ 1 / 2
    · have hs0 : 0 < s := lt_of_lt_of_le ht₀_pos hts
      let j : Fin 3 := ⟨r.val, ZMod.val_lt r⟩
      have hjl : (j.val : ZMod 3) = r := ZMod.natCast_zmod_val r
      have hk_eq : ∀ {D : ℝ} (S : VolterraSolution eps D),
          volterraKernel eps S.g r s = w_mult j s * S.g r s := by
        intro D S
        rw [← hjl, volterraKernel_eq_bVec_mul_solP pos heps S j hs0 hs12]
        have hy_pos : 0 < yOfT s := mul_pos (div_pos r_r03_pos hL_pos) hs0
        unfold solP solV w_mult
        simp only [not_le.mpr hy_pos, ↓reduceIte, tOfY_yOfT, L_mul_yOfT]
        have hu_pos : 0 < r_r03 * s := mul_pos r_r03_pos hs0
        have hbj_ne : bVec_r03 j ≠ 0 := (bVec_r03_pos j).ne'
        have hpow_ne : (r_r03 * s) ^ ((alpha_q j : ℝ) - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos hu_pos _).ne'
        have hpow_div :
            (r_r03 * s) ^ ((beta_q j : ℝ) - 1) / (r_r03 * s) ^ ((alpha_q j : ℝ) - 1) =
              (r_r03 * s) ^ ((beta_q j : ℝ) - (alpha_q j : ℝ)) := by
          rw [← Real.rpow_sub hu_pos]; congr 1; ring
        calc
          bVec_r03 j * (r_r03 * s) ^ ((beta_q j : ℝ) - 1) *
              ((invM pos j (r_r03 * s))⁻¹ *
                (r_r03 * S.g (j.val : ZMod 3) s /
                  (bVec_r03 j * (r_r03 * s) ^ ((alpha_q j : ℝ) - 1))))
            = r_r03 * ((r_r03 * s) ^ ((beta_q j : ℝ) - 1) /
                (r_r03 * s) ^ ((alpha_q j : ℝ) - 1)) *
              (invM pos j (r_r03 * s))⁻¹ * S.g (j.val : ZMod 3) s := by
              field_simp [hbj_ne, hpow_ne]
          _ = _ := by rw [hpow_div]
      rw [hk_eq S₁, hk_eq S₂, ← mul_sub, abs_mul]
      have hw_le : |w_mult j s| ≤ M_W := by
        have hmem : s ∈ Icc t₀ (1 / 2) := ⟨hts, hs12⟩
        rcases fin3_cases j with hj | hj | hj <;> rw [hj]
        · exact (abs_le_of_norm_le (hW0 s hmem)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (abs_le_of_norm_le (hW1 s hmem)).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        · exact (abs_le_of_norm_le (hW2 s hmem)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
    · have hnot : ¬ (0 < s ∧ s ≤ 1 / 2) := fun hc => hs12 hc.2
      have h10 : volterraKernel eps S₁.g r s = 0 := by
        unfold volterraKernel; simp only [hnot, ↓reduceIte]
      have h20 : volterraKernel eps S₂.g r s = 0 := by
        unfold volterraKernel; simp only [hnot, ↓reduceIte]
      rw [h10, h20, sub_self, abs_zero]
      exact mul_nonneg (by dsimp [M_W]; positivity) (abs_nonneg _)
  obtain ⟨C_g, hCg_pos, hCg⟩ := hg2_sing_bdd
  obtain ⟨M_W, hMW_pos, hMW⟩ := hkernel_lip
  -- Singular integral bound `∫ w in Ioo 0 d, w^{-1/3} = (3/2) * d^{2/3}` for `0 < d ≤ 1`:
  have hsing_int : ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      IntegrableOn (fun w : ℝ => w ^ (-1 / 3 : ℝ)) (Ioo 0 d) volume ∧
        (∫ w in Ioo 0 d, w ^ (-1 / 3 : ℝ)) = (3 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) := by
    intro d hd0 hd1
    have hbeta := real_beta_integral (u := 2 / 3) (v := 1) (by norm_num) (by norm_num)
    have hpw1 : ∀ T ∈ Ioo (0 : ℝ) 1,
        T ^ ((2 / 3 : ℝ) - 1) * (1 - T) ^ ((1 : ℝ) - 1) = T ^ (-1 / 3 : ℝ) := by
      intro T _
      norm_num
    have hint1 : IntegrableOn (fun T : ℝ => T ^ (-1 / 3 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
      hbeta.1.congr_fun hpw1 measurableSet_Ioo
    have hval1 : (∫ T in Ioo (0 : ℝ) 1, T ^ (-1 / 3 : ℝ)) = 3 / 2 := by
      rw [← setIntegral_congr_fun measurableSet_Ioo hpw1, hbeta.2, Real.Gamma_one, mul_one,
        show (2 / 3 : ℝ) + 1 = 2 / 3 + 1 from rfl, Real.Gamma_add_one (by norm_num)]
      have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      field_simp [hG2]
    refine ⟨hint1.mono_set (Ioo_subset_Ioo_right hd1), ?_⟩
    rw [integral_Ioo_comp_mul_scale hd0]
    have hscale :
        (∫ T in Ioo (0 : ℝ) 1, (d * T) ^ (-1 / 3 : ℝ)) =
          d ^ (-1 / 3 : ℝ) * ∫ T in Ioo (0 : ℝ) 1, T ^ (-1 / 3 : ℝ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun T hT =>
        Real.mul_rpow hd0.le hT.1.le
    rw [hscale, hval1]
    have hd_comb : d * d ^ (-1 / 3 : ℝ) = d ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_one_add' hd0.le (by norm_num)]
      congr 1; norm_num
    calc
      d * (d ^ (-1 / 3 : ℝ) * (3 / 2 : ℝ)) = (3 / 2 : ℝ) * (d * d ^ (-1 / 3 : ℝ)) := by ring
      _ = (3 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) := by rw [hd_comb]
  -- Choose fixed step size `0 < δ ≤ t₀` so `(3 / t₀) * (M_H1 * δ + M_W * C_g * (3 / 2) * δ^{2/3}) ≤ 1 / 2`:
  let K_step : ℝ := (3 / t₀) * (M_H1 + M_W * C_g * (3 / 2) + 1)
  have hK_pos : 0 < K_step := by
    dsimp [K_step]
    exact mul_pos (div_pos (by norm_num) ht₀_pos) (by positivity)
  let δ : ℝ := min (t₀ / 2) ((1 / (2 * K_step)) ^ ((3 : ℝ) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos)
    (Real.rpow_pos_of_pos (div_pos one_pos (by positivity)) _)
  have hδ_le_t0 : δ ≤ t₀ := (min_le_left _ _).trans (half_le_self ht₀_pos.le)
  have hδ_le1 : δ ≤ 1 := hδ_le_t0.trans (ht₀_le12.trans (by norm_num))
  have hδ23_le : δ ^ ((2 : ℝ) / 3) ≤ 1 / (2 * K_step) := by
    calc
      δ ^ ((2 : ℝ) / 3)
        ≤ ((1 / (2 * K_step)) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by norm_num)
      _ = 1 / (2 * K_step) := by
          rw [← Real.rpow_mul (div_pos one_pos (by positivity)).le]
          norm_num
  have hδ_le_23 : δ ≤ δ ^ ((2 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hstep_factor :
      (3 / t₀) * (M_H1 * δ + M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3)) ≤ 1 / 2 := by
    calc
      (3 / t₀) * (M_H1 * δ + M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3))
        ≤ (3 / t₀) * (M_H1 * δ ^ ((2 : ℝ) / 3) +
            M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hδ_le_23 hMH1_nn) le_rfl)
            (div_pos (by norm_num) ht₀_pos).le
      _ ≤ K_step * δ ^ ((2 : ℝ) / 3) := by
          dsimp [K_step]
          have : 0 ≤ (3 / t₀) * δ ^ ((2 : ℝ) / 3) :=
            mul_nonneg (div_pos (by norm_num) ht₀_pos).le (Real.rpow_nonneg hδ_pos.le _)
          linarith
      _ ≤ K_step * (1 / (2 * K_step)) :=
          mul_le_mul_of_nonneg_left hδ23_le hK_pos.le
      _ = 1 / 2 := by field_simp [hK_pos.ne']
  -- Prove by induction on `n : ℕ` that `S₁.g = S₂.g` on `(0, min 1 (t₀ + n * δ)]`:
  have hind_step : ∀ n : ℕ, ∀ (l : ZMod 3) {t : ℝ},
      0 < t → t ≤ min 1 (t₀ + (n : ℝ) * δ) → S₁.g l t = S₂.g l t := by
    intro n
    induction n with
    | zero =>
      intro l t ht0 htle
      rw [Nat.cast_zero, zero_mul, add_zero,
        min_eq_right (ht₀_le12.trans (by norm_num))] at htle
      exact h0_eq l ht0 htle
    | succ m ihm =>
      let T_c : ℝ := min 1 (t₀ + (m : ℝ) * δ)
      let T_next : ℝ := min 1 (t₀ + ((m + 1 : ℕ) : ℝ) * δ)
      have hTc_ge_t0 : t₀ ≤ T_c := le_min (ht₀_le12.trans (by norm_num))
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le))
      have hTn_ge_Tc : T_c ≤ T_next := by
        dsimp [T_c, T_next]
        push_cast
        exact min_le_min_left 1 (by linarith [hδ_pos.le])
      have hTn_le1 : T_next ≤ 1 := min_le_left _ _
      have hdiff_len : T_next - T_c ≤ δ := by
        dsimp [T_c, T_next]
        push_cast
        rcases le_total 1 (t₀ + (m : ℝ) * δ) with h1 | h1
        · rw [min_eq_left h1, min_eq_left (by linarith [hδ_pos.le])]
          linarith [hδ_pos.le]
        · rw [min_eq_right h1]
          linarith [min_le_right 1 (t₀ + ((m : ℝ) + 1) * δ)]
      -- Supremum `D_sup` of `|S₁.g r u - S₂.g r u|` over `r : ZMod 3` and `u ∈ Icc t₀ T_next`:
      have hdiff_cont : ∀ r : ZMod 3, ContinuousOn (fun u : ℝ => |S₁.g r u - S₂.g r u|)
          (Icc t₀ T_next) := fun r =>
        ContinuousOn.abs (((S₁.cont r).sub (S₂.cont r)).mono
          (fun u hu => ⟨lt_of_lt_of_le ht₀_pos hu.1, hu.2.trans hTn_le1⟩))
      obtain ⟨E0, hE0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdiff_cont 0)
      obtain ⟨E1, hE1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdiff_cont 1)
      obtain ⟨E2, hE2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdiff_cont 2)
      let U_set : Set ℝ :=
        { q | ∃ (r : ZMod 3) (u : ℝ), u ∈ Icc t₀ T_next ∧ q = |S₁.g r u - S₂.g r u| }
      have hU_ne : U_set.Nonempty :=
        ⟨|S₁.g 0 t₀ - S₂.g 0 t₀|, 0, t₀, ⟨le_rfl, hTc_ge_t0.trans hTn_ge_Tc⟩, rfl⟩
      have hU_bdd : BddAbove U_set := by
        refine ⟨max E0 (max E1 E2), ?_⟩
        rintro q ⟨r, u, hu, rfl⟩
        rcases zmod3_cases r with rfl | rfl | rfl
        · exact (le_of_norm_le (hE0 u hu)).trans (le_max_left _ _)
        · exact (le_of_norm_le (hE1 u hu)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (le_of_norm_le (hE2 u hu)).trans
            ((le_max_right _ _).trans (le_max_right _ _))
      let D_sup : ℝ := sSup U_set
      have hD_nn : 0 ≤ D_sup := by
        rcases hU_ne with ⟨q, r, u, hu, rfl⟩
        exact le_trans (abs_nonneg _) (le_csSup hU_bdd ⟨r, u, hu, rfl⟩)
      have hle_Dsup : ∀ (r : ZMod 3) {u : ℝ}, 0 < u → u ≤ T_next →
          |S₁.g r u - S₂.g r u| ≤ D_sup := by
        intro r u hu0 huT
        by_cases hle_t0 : u ≤ t₀
        · rw [ihm r hu0 (hle_t0.trans hTc_ge_t0), sub_self, abs_zero]
          exact hD_nn
        · exact le_csSup hU_bdd ⟨r, u, ⟨(not_le.mp hle_t0).le, huT⟩, rfl⟩
      have hD_contract : D_sup ≤ (1 / 2 : ℝ) * D_sup := by
        refine csSup_le hU_ne ?_
        rintro q ⟨l, t, ht, rfl⟩
        by_cases ht_le : t ≤ T_c
        · rw [ihm l (lt_of_lt_of_le ht₀_pos ht.1) ht_le, sub_self, abs_zero]
          positivity
        · have ht_gt : T_c < t := not_le.mp ht_le
          have ht0 : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
          have ht1 : t ≤ 1 := ht.2.trans hTn_le1
          have hd_pos : 0 < t - T_c := sub_pos.mpr ht_gt
          have hd_le_δ : t - T_c ≤ δ := by linarith [ht.2, hdiff_len]
          have hd_le1 : t - T_c ≤ 1 := hd_le_δ.trans hδ_le1
          have heq1 := S₁.eq_conv l t ht0 ht1
          have heq2 := S₂.eq_conv l t ht0 ht1
          have ht_diff :
              t * (S₁.g l t - S₂.g l t) =
                mod3Conv (volterraKernel eps S₁.g) S₁.g l t -
                  mod3Conv (volterraKernel eps S₂.g) S₂.g l t := by linarith
          have hconv_bound :
              |mod3Conv (volterraKernel eps S₁.g) S₁.g l t -
                  mod3Conv (volterraKernel eps S₂.g) S₂.g l t| ≤
                3 * (M_H1 * δ * D_sup +
                  M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup) := by
            unfold mod3Conv
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm_j : ∀ j : ZMod 3,
                |(∫ s in Ioo 0 t, volterraKernel eps S₁.g j s * S₁.g (l - j) (t - s)) -
                  ∫ s in Ioo 0 t, volterraKernel eps S₂.g j s * S₂.g (l - j) (t - s)| ≤
                M_H1 * δ * D_sup +
                  M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup := by
              intro j
              -- Check integrability of `volterraKernel S_i j s * S_i.g (l - j) (t - s)` on `Ioo 0 t`:
              have hint_pair : ∀ {D : ℝ} (S : VolterraSolution eps D),
                  IntegrableOn
                    (fun s : ℝ => volterraKernel eps S.g j s * S.g (l - j) (t - s))
                    (Ioo 0 t) volume := by
                intro D S
                obtain ⟨MH_S, hMHS_nn, hMHS⟩ := kernelExt_nonneg_and_bdd pos heps S
                -- Split at `t / 2` or majorize by `MH_S * C_g' * (t - s)^{-1/3}`!
                -- Even simpler: `volterraKernel eps S.g j` is `AEStronglyMeasurable` (agrees on `Ioo 0 t`
                -- with piecewise continuous `if s ≤ 1/2 then kernelExt pos S j s else 0`) and bounded by
                -- `MH_S`, while `s ↦ S.g (l - j) (t - s)` is continuous on `Ioo 0 t` and bounded by
                -- `C_S * (t - s)^{-1/3}`!
                let K_piece : ℝ → ℝ :=
                  (Iic (1 / 2 : ℝ)).indicator (kernelExt pos S j)
                have hKp_meas : AEStronglyMeasurable K_piece (volume.restrict (Ioo 0 t)) := by
                  have hc : ContinuousOn (kernelExt pos S j) (Icc (0 : ℝ) (1 / 2)) :=
                    continuousOn_kernelExt pos heps S j
                  have hclamp : Continuous (fun s : ℝ => kernelExt pos S j (max 0 (min (1 / 2) s))) :=
                    hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
                      fun s => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
                  have hind : AEStronglyMeasurable
                      ((Iic (1 / 2 : ℝ)).indicator
                        (fun s : ℝ => kernelExt pos S j (max 0 (min (1 / 2) s))))
                      (volume.restrict (Ioo 0 t)) :=
                    hclamp.aestronglyMeasurable.indicator measurableSet_Iic
                  refine hind.congr ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  dsimp [K_piece]; unfold Set.indicator
                  split_ifs with hle12
                  · dsimp only; rw [min_eq_right (mem_Iic.mp hle12), max_eq_right hs.1.le]
                  · rfl
                have hK_meas : AEStronglyMeasurable (volterraKernel eps S.g j)
                    (volume.restrict (Ioo 0 t)) := by
                  refine hKp_meas.congr ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                  dsimp [K_piece]; unfold Set.indicator
                  split_ifs with hle12
                  · exact kernelExt_eq_volterraKernel pos heps S j hs.1.ne'
                  · unfold volterraKernel
                    have hnot : ¬ (0 < s ∧ s ≤ 1 / 2) := fun hc => hle12 hc.2
                    simp only [hnot, ↓reduceIte]
                have hg_meas : AEStronglyMeasurable (fun s : ℝ => S.g (l - j) (t - s))
                    (volume.restrict (Ioo 0 t)) :=
                  (((S.cont (l - j)).comp (continuous_const.sub continuous_id).continuousOn
                    fun s (hs : s ∈ Ioo 0 t) =>
                      ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht1⟩).aestronglyMeasurable
                    measurableSet_Ioo)
                -- Majorize `S.g (l - j) (t - s)` by `(t - s)^{-1/3}` times a constant:
                obtain ⟨Bv_S, hBvS⟩ := isCompact_Icc.exists_bound_of_continuousOn
                  (continuousOn_solV pos heps S ⟨(l - j).val, ZMod.val_lt (l - j)⟩)
                obtain ⟨Bh_S, hBhS⟩ := isCompact_Icc.exists_bound_of_continuousOn
                  ((S.cont (l - j)).mono fun w (hw : w ∈ Icc (1 / 2 : ℝ) 1) =>
                    ⟨by linarith [hw.1], hw.2⟩)
                let k_idx : Fin 3 := ⟨(l - j).val, ZMod.val_lt (l - j)⟩
                let M_S : ℝ := max (max 1 Bh_S)
                  (r_r03⁻¹ * bVec_r03 k_idx * r_r03 ^ ((alpha_q k_idx : ℝ) - 1) * max 1 Bv_S)
                have hMS_pos : 0 < M_S :=
                  lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
                have hmaj_int :
                    IntegrableOn (fun s : ℝ => (MH_S * M_S) * (t - s) ^ (-1 / 3 : ℝ))
                      (Ioo 0 t) volume := by
                  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
                    ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
                  have h1 : IntervalIntegrable (fun u : ℝ => (MH_S * M_S) * u ^ (-1 / 3 : ℝ))
                      volume 0 t := by
                    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le,
                      integrableOn_Ioc_iff_integrableOn_Ioo]
                    exact ((hsing_int ht0 ht1).1).const_mul (MH_S * M_S)
                  have hrefl := h1.comp_sub_left t
                  simpa [sub_self, sub_zero] using hrefl.symm
                refine hmaj_int.mono' (hK_meas.mul hg_meas) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                have hw0 : 0 < t - s := sub_pos.mpr hs.2
                have hw1 : t - s ≤ 1 := (sub_le_self t hs.1.le).trans ht1
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hMHS j s).2.2.1,
                  abs_of_pos (S.pos (l - j) (t - s) hw0 hw1), mul_assoc]
                refine mul_le_mul (hMHS j s).2.2.2 ?_
                  (S.pos (l - j) (t - s) hw0 hw1).le hMHS_nn
                by_cases hw12 : t - s ≤ 1 / 2
                · have hy0 : 0 < yOfT (t - s) := mul_pos (div_pos r_r03_pos hL_pos) hw0
                  have hymax : yOfT (t - s) ≤ yMax_r03 := by
                    unfold yOfT yMax_r03
                    have hpos : 0 ≤ r_r03 / L_r03 := (div_pos r_r03_pos hL_pos).le
                    have : r_r03 / (2 * L_r03) = (r_r03 / L_r03) * (1 / 2) := by ring
                    rw [this]
                    exact mul_le_mul_of_nonneg_left hw12 hpos
                  have hk_eq : (k_idx.val : ZMod 3) = l - j := ZMod.natCast_zmod_val (l - j)
                  have hSg : S.g (l - j) (t - s) =
                      r_r03⁻¹ * bVec_r03 k_idx * r_r03 ^ ((alpha_q k_idx : ℝ) - 1) *
                        solV S k_idx (yOfT (t - s)) * (t - s) ^ ((alpha_q k_idx : ℝ) - 1) := by
                    rw [← hk_eq]
                    unfold solV
                    simp only [not_le.mpr hy0, ↓reduceIte, tOfY_yOfT, L_mul_yOfT]
                    have hden_ne : bVec_r03 k_idx * (r_r03 * (t - s)) ^ ((alpha_q k_idx : ℝ) - 1) ≠ 0 :=
                      mul_ne_zero (bVec_r03_pos k_idx).ne'
                        (Real.rpow_pos_of_pos (mul_pos r_r03_pos hw0) _).ne'
                    have hr_ne : r_r03 ≠ 0 := r_r03_pos.ne'
                    have hmul_pow := Real.mul_rpow r_r03_pos.le hw0.le
                      (z := (alpha_q k_idx : ℝ) - 1)
                    have h1 : S.g (k_idx.val : ZMod 3) (t - s) =
                        r_r03⁻¹ * bVec_r03 k_idx *
                          (r_r03 * (t - s)) ^ ((alpha_q k_idx : ℝ) - 1) *
                          (r_r03 * S.g (k_idx.val : ZMod 3) (t - s) /
                            (bVec_r03 k_idx *
                              (r_r03 * (t - s)) ^ ((alpha_q k_idx : ℝ) - 1))) := by
                      rw [mul_assoc r_r03⁻¹, mul_assoc r_r03⁻¹, mul_div_cancel₀ _ hden_ne,
                        ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
                    exact h1.trans (by rw [hmul_pow]; ring)
                  rw [hSg]
                  have hv_le : solV S k_idx (yOfT (t - s)) ≤ max 1 Bv_S :=
                    (le_of_norm_le (hBvS _ ⟨hy0.le, hymax⟩)).trans (le_max_right _ _)
                  have hw_pow : (t - s) ^ ((alpha_q k_idx : ℝ) - 1) ≤ (t - s) ^ (-1 / 3 : ℝ) := by
                    have hge : (-1 / 3 : ℝ) ≤ (alpha_q k_idx : ℝ) - 1 := by
                      rcases fin3_cases k_idx with hk | hk | hk <;> (rw [hk]; norm_num)
                    exact Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hge
                  have hc_le :
                      r_r03⁻¹ * bVec_r03 k_idx * r_r03 ^ ((alpha_q k_idx : ℝ) - 1) *
                        solV S k_idx (yOfT (t - s)) ≤ M_S :=
                    (mul_le_mul_of_nonneg_left hv_le
                      (mul_nonneg
                        (mul_nonneg (inv_nonneg.mpr r_r03_pos.le) (bVec_r03_pos k_idx).le)
                        (Real.rpow_nonneg r_r03_pos.le _))).trans (le_max_right _ _)
                  exact mul_le_mul hc_le hw_pow (Real.rpow_nonneg hw0.le _) hMS_pos.le
                · have hmem : t - s ∈ Icc (1 / 2 : ℝ) 1 := ⟨(not_le.mp hw12).le, hw1⟩
                  have hle_Bh : S.g (l - j) (t - s) ≤ M_S :=
                    (le_of_norm_le (hBhS _ hmem)).trans
                      ((le_max_right _ _).trans (le_max_left _ _))
                  have hw_ge1 : 1 ≤ (t - s) ^ (-1 / 3 : ℝ) := by
                    have := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num : (-1 / 3 : ℝ) ≤ 0)
                    simpa using this
                  calc
                    S.g (l - j) (t - s) ≤ M_S * 1 := by linarith
                    _ ≤ M_S * (t - s) ^ (-1 / 3 : ℝ) :=
                        mul_le_mul_of_nonneg_left hw_ge1 hMS_pos.le
              have hint1 := hint_pair S₁
              have hint2 := hint_pair S₂
              rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans ?_
              -- Bound `‖...‖` pointwise on `s ∈ Ioo 0 t` by `φ₁ s + φ₂ s`:
              let φ₁ : ℝ → ℝ := (Ioo 0 (t - T_c)).indicator (fun _ => M_H1 * D_sup)
              let φ₂ : ℝ → ℝ := (Ioo T_c t).indicator
                (fun s => M_W * D_sup * C_g * (t - s) ^ (-1 / 3 : ℝ))
              have hφ1_int : IntegrableOn φ₁ (Ioo 0 t) volume :=
                (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
                  measurableSet_Ioo
              have hφ2_int_sub :
                  IntegrableOn (fun s : ℝ => M_W * D_sup * C_g * (t - s) ^ (-1 / 3 : ℝ))
                    (Ioo T_c t) volume := by
                rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
                  ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt.le]
                have h1 : IntervalIntegrable
                    (fun w : ℝ => M_W * D_sup * C_g * w ^ (-1 / 3 : ℝ)) volume 0 (t - T_c) := by
                  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd_pos.le,
                    integrableOn_Ioc_iff_integrableOn_Ioo]
                  exact ((hsing_int hd_pos hd_le1).1).const_mul _
                have hrefl := h1.comp_sub_left t
                simpa [sub_self, sub_sub_cancel] using hrefl.symm
              have hφ2_int : IntegrableOn φ₂ (Ioo 0 t) volume := by
                have hsub : Ioo T_c t ⊆ Ioo 0 t :=
                  Ioo_subset_Ioo_left (ht₀_pos.le.trans hTc_ge_t0)
                rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
                simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
                  inter_eq_self_of_subset_left hsub] using hφ2_int_sub
              have hmono :
                  (∫ s in Ioo 0 t,
                      ‖volterraKernel eps S₁.g j s * S₁.g (l - j) (t - s) -
                        volterraKernel eps S₂.g j s * S₂.g (l - j) (t - s)‖) ≤
                    (∫ s in Ioo 0 t, φ₁ s) + ∫ s in Ioo 0 t, φ₂ s := by
                rw [← integral_add hφ1_int hφ2_int]
                refine setIntegral_mono_on (hint1.sub hint2).norm (hφ1_int.add hφ2_int)
                  measurableSet_Ioo fun s hs => ?_
                rw [Real.norm_eq_abs]
                have hsplit :
                    volterraKernel eps S₁.g j s * S₁.g (l - j) (t - s) -
                        volterraKernel eps S₂.g j s * S₂.g (l - j) (t - s) =
                      volterraKernel eps S₁.g j s *
                        (S₁.g (l - j) (t - s) - S₂.g (l - j) (t - s)) +
                      (volterraKernel eps S₁.g j s - volterraKernel eps S₂.g j s) *
                        S₂.g (l - j) (t - s) := by ring
                rw [hsplit]
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · dsimp [φ₁]; unfold Set.indicator
                  by_cases hlt : s < t - T_c
                  · have hmem : s ∈ Ioo 0 (t - T_c) := ⟨hs.1, hlt⟩
                    simp only [hmem, ↓reduceIte]
                    rw [abs_mul, abs_of_nonneg (hMH1 j s).2.2.1]
                    exact mul_le_mul (hMH1 j s).2.2.2
                      (hle_Dsup (l - j) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans ht.2))
                      (abs_nonneg _) hMH1_nn
                  · have hnot : s ∉ Ioo 0 (t - T_c) := fun hc => hlt hc.2
                    simp only [hnot, ↓reduceIte]
                    have hts_le : t - s ≤ T_c := by linarith
                    rw [ihm (l - j) (sub_pos.mpr hs.2) hts_le, sub_self, mul_zero, abs_zero]
                · dsimp [φ₂]; unfold Set.indicator
                  by_cases hgt : T_c < s
                  · have hmem : s ∈ Ioo T_c t := ⟨hgt, hs.2⟩
                    simp only [hmem, ↓reduceIte]
                    have hw0 : 0 < t - s := sub_pos.mpr hs.2
                    have hw1 : t - s ≤ 1 := (sub_le_self t hs.1.le).trans ht1
                    rw [abs_mul, abs_of_pos (S₂.pos _ _ hw0 hw1)]
                    have hlip := hMW j (hTc_ge_t0.trans hgt.le)
                    have hg_le := hCg (l - j) hw0 hw1
                    have hd_le := hle_Dsup j hs.1 (hs.2.le.trans ht.2)
                    calc
                      |volterraKernel eps S₁.g j s - volterraKernel eps S₂.g j s| *
                          S₂.g (l - j) (t - s)
                        ≤ (M_W * |S₁.g j s - S₂.g j s|) * (C_g * (t - s) ^ (-1 / 3 : ℝ)) :=
                          mul_le_mul hlip hg_le (S₂.pos _ _ hw0 hw1).le
                            (mul_nonneg hMW_pos.le (abs_nonneg _))
                      _ ≤ (M_W * D_sup) * (C_g * (t - s) ^ (-1 / 3 : ℝ)) :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left hd_le hMW_pos.le)
                            (mul_nonneg hCg_pos.le (Real.rpow_nonneg hw0.le _))
                      _ = M_W * D_sup * C_g * (t - s) ^ (-1 / 3 : ℝ) := by ring
                  · have hnot : s ∉ Ioo T_c t := fun hc => hgt hc.1
                    simp only [hnot, ↓reduceIte]
                    have hs_le : s ≤ T_c := not_lt.mp hgt
                    have hH_eq : volterraKernel eps S₁.g j s = volterraKernel eps S₂.g j s := by
                      unfold volterraKernel
                      split_ifs with hm
                      · rw [ihm j hs.1 hs_le]
                      · rfl
                    rw [hH_eq, sub_self, zero_mul, abs_zero]
              refine hmono.trans ?_
              have hsub1 : Ioo 0 (t - T_c) ⊆ Ioo 0 t :=
                Ioo_subset_Ioo_right (by linarith [ht₀_pos, hTc_ge_t0])
              have hsub2 : Ioo T_c t ⊆ Ioo 0 t :=
                Ioo_subset_Ioo_left (ht₀_pos.le.trans hTc_ge_t0)
              have hi1 : (∫ s in Ioo 0 t, φ₁ s) ≤ M_H1 * δ * D_sup := by
                dsimp [φ₁]
                rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub1,
                  setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
                  sub_zero, ENNReal.toReal_ofReal hd_pos.le]
                calc
                  (t - T_c) * (M_H1 * D_sup) ≤ δ * (M_H1 * D_sup) :=
                    mul_le_mul_of_nonneg_right hd_le_δ (mul_nonneg hMH1_nn hD_nn)
                  _ = M_H1 * δ * D_sup := by ring
              have hi2 : (∫ s in Ioo 0 t, φ₂ s) ≤
                  M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup := by
                dsimp [φ₂]
                rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub2,
                  integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le ht_gt.le]
                have hrefl :=
                  intervalIntegral.integral_comp_sub_mul
                    (fun w : ℝ => w ^ (-1 / 3 : ℝ)) one_ne_zero t (a := T_c) (b := t)
                simp only [one_mul, inv_one, one_smul, sub_self] at hrefl
                rw [hrefl, intervalIntegral.integral_of_le hd_pos.le,
                  MeasureTheory.integral_Ioc_eq_integral_Ioo, (hsing_int hd_pos hd_le1).2]
                have hpow_le : (t - T_c) ^ ((2 : ℝ) / 3) ≤ δ ^ ((2 : ℝ) / 3) :=
                  Real.rpow_le_rpow hd_pos.le hd_le_δ (by norm_num)
                calc
                  (M_W * D_sup * C_g) * ((3 / 2 : ℝ) * (t - T_c) ^ ((2 : ℝ) / 3))
                    ≤ (M_W * D_sup * C_g) * ((3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
                        (by positivity)
                  _ = M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup := by ring
              exact add_le_add hi1 hi2
            have hcard : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
            calc
              (∑ j : ZMod 3,
                  |(∫ s in Ioo 0 t, volterraKernel eps S₁.g j s * S₁.g (l - j) (t - s)) -
                    ∫ s in Ioo 0 t, volterraKernel eps S₂.g j s * S₂.g (l - j) (t - s)|)
                ≤ ∑ _j : ZMod 3,
                    (M_H1 * δ * D_sup +
                      M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup) :=
                  Finset.sum_le_sum fun j _ => hterm_j j
              _ = 3 * (M_H1 * δ * D_sup +
                    M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
          have hdiv :
              |S₁.g l t - S₂.g l t| =
                |mod3Conv (volterraKernel eps S₁.g) S₁.g l t -
                  mod3Conv (volterraKernel eps S₂.g) S₂.g l t| / t := by
            rw [eq_div_iff ht0.ne', mul_comm]
            calc
              t * |S₁.g l t - S₂.g l t| = |t| * |S₁.g l t - S₂.g l t| := by rw [abs_of_pos ht0]
              _ = |t * (S₁.g l t - S₂.g l t)| := (abs_mul _ _).symm
              _ = _ := by rw [ht_diff]
          rw [hdiv]
          calc
            |mod3Conv (volterraKernel eps S₁.g) S₁.g l t -
                mod3Conv (volterraKernel eps S₂.g) S₂.g l t| / t
              ≤ (3 * (M_H1 * δ * D_sup +
                  M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3) * D_sup)) / t₀ :=
                div_le_div₀ (by positivity) hconv_bound ht₀_pos ht.1
            _ = ((3 / t₀) * (M_H1 * δ +
                  M_W * C_g * (3 / 2 : ℝ) * δ ^ ((2 : ℝ) / 3))) * D_sup := by ring
            _ ≤ (1 / 2 : ℝ) * D_sup := mul_le_mul_of_nonneg_right hstep_factor hD_nn
      have hD_zero : D_sup = 0 := by linarith
      intro l t ht0 htle
      have hd0 : |S₁.g l t - S₂.g l t| ≤ 0 := hD_zero ▸ hle_Dsup l ht0 htle
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd0 (abs_nonneg _)))
  have hall_eq : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 → S₁.g l t = S₂.g l t := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - t₀) / δ)
    have hcover : 1 ≤ t₀ + (N : ℝ) * δ := by
      rw [div_lt_iff₀ hδ_pos] at hN
      linarith
    intro l t ht0 ht1
    exact hind_step N l ht0 (le_min ht1 (ht1.trans hcover))
  refine ⟨hall_eq, ?_⟩
  rw [S₁.endpoint, S₂.endpoint]
  exact hall_eq _ zero_lt_one le_rfl

/-- Upgrade `SymmetricSplittingProp` (`R01`) directly to `DistinctLimitingStrengthsProp`
(`R01` + `R03`): uniqueness of the positive Volterra solution upgrades subsequential limits of
`normSlope d_± bScale` to full `k → 0⁺` convergence with `0 < D_+ ≤ 0.991 * D_-` and
`SplittingHypothesis d_plus d_minus h_mult bScale`. -/
theorem distinctLimitingStrengths_of_symmetricSplitting
    (hSym : SymmetricSplittingProp) : DistinctLimitingStrengthsProp := by
  rcases hSym with ⟨d_plus, d_minus, h_mult, c_lo, C_hi,
    hconn, hc_lo, hc_hi, hpos_h, hh_asymp, hbounds, hsubseq⟩
  -- Step 1: Extract `(D_plus, D_minus)` along `ks₀ n = 1 / (n + 1)` and apply `volterraDistinctLimits_proof`.
  let ks₀ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hks₀_pos : ∀ n : ℕ, 0 < ks₀ n := fun n => by dsimp [ks₀]; positivity
  have hks₀_lim : Tendsto ks₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨_sub₀, D_plus, D_minus, _, _, _, ⟨S_plus⟩, ⟨S_minus⟩⟩ :=
    hsubseq ks₀ hks₀_pos hks₀_lim
  have hdist_lim := volterraDistinctLimits_proof D_plus D_minus ⟨S_plus⟩ ⟨S_minus⟩
  -- Step 2: Upgrade subsequential convergence + `volterraSolution_unique` to full `𝓝[>] 0` convergence!
  have hfull_tendsto :
      Tendsto (normSlope d_plus bScale) (𝓝[>] (0 : ℝ)) (𝓝 D_plus) ∧
      Tendsto (normSlope d_minus bScale) (𝓝[>] (0 : ℝ)) (𝓝 D_minus) := by
    have hseq_upgrade : ∀ (isPlus : Bool),
        let f := if isPlus then normSlope d_plus bScale else normSlope d_minus bScale
        let L := if isPlus then D_plus else D_minus
        Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      intro isPlus f L
      refine Filter.tendsto_of_seq_tendsto fun ks hks => ?_
      rw [tendsto_nhdsWithin_iff] at hks
      rcases hks with ⟨hks_zero, hks_ev_pos⟩
      rw [eventually_atTop] at hks_ev_pos
      rcases hks_ev_pos with ⟨N₀, hN₀⟩
      let ks' : ℕ → ℝ := fun n => ks (n + N₀)
      have hks'_pos : ∀ n : ℕ, 0 < ks' n := fun n => hN₀ (n + N₀) (Nat.le_add_left _ _)
      have hks'_zero : Tendsto ks' atTop (𝓝 0) :=
        hks_zero.comp (tendsto_add_atTop_nat N₀)
      suffices hshift : Tendsto (fun n => f (ks' n)) atTop (𝓝 L) by
        exact (tendsto_add_atTop_iff_nat (f := fun n => f (ks n)) N₀).mp hshift
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      rcases not_forall.mp hnot with ⟨ε, hnot_ε⟩
      rcases not_imp.mp hnot_ε with ⟨hε_pos, hnot_N⟩
      have hex_far : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ε ≤ dist (f (ks' m)) L := by
        intro N
        rcases not_exists.mp hnot_N N with hN_fail
        rcases not_forall.mp hN_fail with ⟨m, hm_fail⟩
        rcases not_imp.mp hm_fail with ⟨hm_ge, hm_dist⟩
        exact ⟨m, hm_ge, not_lt.mp hm_dist⟩
      let φ : ℕ → ℕ := fun n =>
        Nat.recOn n (Classical.choose (hex_far 0))
          (fun _ prev => Classical.choose (hex_far (prev + 1)))
      have hφ_mono : StrictMono φ :=
        strictMono_nat_of_lt_succ fun n =>
          Nat.lt_of_succ_le (Classical.choose_spec (hex_far (φ n + 1))).1
      have hφ_far : ∀ n : ℕ, ε ≤ dist (f (ks' (φ n))) L := by
        intro n
        cases n with
        | zero => exact (Classical.choose_spec (hex_far 0)).2
        | succ m => exact (Classical.choose_spec (hex_far (φ m + 1))).2
      obtain ⟨sub, Dp', Dm', hsub_mono, hlim_p, hlim_m, ⟨Sp'⟩, ⟨Sm'⟩⟩ :=
        hsubseq (fun n => ks' (φ n)) (fun n => hks'_pos (φ n))
          (hks'_zero.comp hφ_mono.tendsto_atTop)
      have hDp_eq : Dp' = D_plus :=
        (volterraSolution_unique true (by unfold eps_q; norm_num) Sp' S_plus).2
      have hDm_eq : Dm' = D_minus :=
        (volterraSolution_unique false (by unfold eps_q; norm_num) Sm' S_minus).2
      have hconv_L : Tendsto (fun n => f (ks' (φ (sub n)))) atTop (𝓝 L) := by
        dsimp [f, L]
        cases isPlus
        · simpa [hDm_eq] using hlim_m
        · simpa [hDp_eq] using hlim_p
      obtain ⟨M_idx, hM_idx⟩ := (Metric.tendsto_atTop.mp hconv_L) ε hε_pos
      have hlt := hM_idx M_idx le_rfl
      have hge := hφ_far (sub M_idx)
      linarith
    exact ⟨hseq_upgrade true, hseq_upgrade false⟩
  -- Step 3: Verify `SplittingHypothesis d_plus d_minus h_mult bScale`.
  have hω_pos : 0 < ω := by unfold ω; positivity
  have ha_pos : ∀ {k : ℝ}, 0 < k → 0 < aScale k := fun {k} hk => by
    unfold aScale
    exact Real.rpow_pos_of_pos (by positivity) _
  have ha_tendsto : Tendsto aScale (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    unfold aScale
    have hinner : Tendsto (fun k : ℝ => (2 * Real.pi * k) ^ 3 / 8) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun k : ℝ => (2 * Real.pi * k) ^ 3 / 8) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hinner.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hsplit_hyp : SplittingHypothesis d_plus d_minus h_mult bScale := by
    refine
      { conn_data := hconn
        pos_h := hpos_h
        h_asymp := hh_asymp
        pos_b := ?_
        beta_pos := ?_
        bounds := ?_ }
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      unfold bScale
      have ha := ha_pos hk
      exact mul_pos (mul_pos (by positivity) (zpow_pos ha (-2 : ℤ))) (Real.exp_pos _)
    · refine ⟨(3 / 2 : ℝ) * Real.pi ^ 2, by positivity, ?_, ?_⟩
      · nlinarith [sq_pos_of_pos Real.pi_pos]
      · have ha_small : ∀ᶠ k in 𝓝[>] (0 : ℝ), aScale k < Real.sqrt (6 * ω ^ 3) :=
          ha_tendsto.eventually (gt_mem_nhds (Real.sqrt_pos.mpr (by positivity)))
        have hh_lt : ∀ᶠ k in 𝓝[>] (0 : ℝ), h_mult k / (3 * aScale k) < 3 / 2 :=
          hh_asymp.eventually (gt_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hpos_h, ha_small, hh_lt] with k
          (hk : 0 < k) hhk has hhr
        have ha := ha_pos hk
        have ha2_le : (aScale k) ^ 2 ≤ 6 * ω ^ 3 := by
          calc
            (aScale k) ^ 2 ≤ (Real.sqrt (6 * ω ^ 3)) ^ 2 :=
              pow_le_pow_left₀ ha.le has.le 2
            _ = 6 * ω ^ 3 := Real.sq_sqrt (by positivity)
        have hpref_ge1 : 1 ≤ 6 * ω ^ 3 * (aScale k) ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_two, ← sq, ← div_eq_mul_inv, one_le_div (sq_pos_of_pos ha)]
          exact ha2_le
        have h3a_pos : 0 < 3 * aScale k := by positivity
        have hh_bound : h_mult k ≤ (3 / 2 : ℝ) * (3 * aScale k) := by
          rw [div_lt_iff₀ h3a_pos] at hhr
          linarith
        have hB_le : BExp k ≤ ((3 / 2 : ℝ) * Real.pi ^ 2) / h_mult k := by
          unfold BExp
          have h1 : ((3 / 2 : ℝ) * Real.pi ^ 2) / ((3 / 2 : ℝ) * (3 * aScale k)) =
              Real.pi ^ 2 / (3 * aScale k) := by
            field_simp [h3a_pos.ne']
          rw [← h1]
          exact div_le_div_of_nonneg_left (by positivity) hhk hh_bound
        calc
          Real.exp (-((3 / 2 : ℝ) * Real.pi ^ 2) / h_mult k)
            = Real.exp (-(((3 / 2 : ℝ) * Real.pi ^ 2) / h_mult k)) := by ring_nf
          _ ≤ Real.exp (-BExp k) := Real.exp_le_exp.mpr (neg_le_neg hB_le)
          _ = 1 * Real.exp (-BExp k) := (one_mul _).symm
          _ ≤ bScale k := by
              unfold bScale
              exact mul_le_mul_of_nonneg_right hpref_ge1 (Real.exp_pos _).le
    · refine ⟨c_lo, C_hi, hc_lo, hc_hi, ?_⟩
      filter_upwards [hbounds] with k hk
      have hDp_nn : 0 ≤ normSlope d_plus bScale k := hc_lo.le.trans hk.1
      have hDn_nn : 0 ≤ normSlope d_minus bScale k := hc_lo.le.trans hk.2.2.1
      dsimp only
      rw [abs_of_nonneg hDp_nn, abs_of_nonneg hDn_nn]
      exact ⟨hk.1.trans (le_max_left _ _), max_le hk.2.1 hk.2.2.2⟩
  exact ⟨d_plus, d_minus, h_mult, D_plus, D_minus,
    hdist_lim.1, hdist_lim.2, hsplit_hyp, hfull_tendsto.1, hfull_tendsto.2⟩

end Splitting
end SmallParameterStandardMap
