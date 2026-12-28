module

public import SmallParameterStandardMap.Splitting.R01.Step6c1b1b_StripFourierEqs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# `R01` Stage 6c2a1: Differentiating `r01InvHat`, `2π`-Periodization, and Integer-Sample Parseval

1. `hasDerivAt_r01InvHat`: differentiates `r01InvHat h` under the integral sign when
   `h` and `ξ ↦ ξ * h ξ` are integrable.
2. `periodize2Pi h θ := ∑' m : ℤ, h (θ + 2 * π * m)`: uniform convergence, continuity,
   exponential-tail `L^∞` bounds (`periodize2Pi_exp_bounds`, `periodize2Pi_gap_bound`),
   unfolding lemma `integral_Ioc_periodize2Pi`, and `fourierCoeffOn_periodize2Pi`.
3. `tsum_sq_r01InvHat_int` and `tsum_mul_conj_r01InvHat_int` via `AddCircle.hasSum_sq_fourierCoeffOn`
   and polarization.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Differentiating `r01InvHat` under the integral sign -/

lemma hasDerivAt_r01InvHat {h : ℝ → ℂ}
    (hh_int : Integrable h volume)
    (hξh_int : Integrable (fun ξ : ℝ => (ξ : ℂ) * h ξ) volume) (x₀ : ℝ) :
    HasDerivAt (r01InvHat h) (r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * h ξ) x₀) x₀ := by
  let F : ℝ → ℝ → ℂ := fun x ξ => h ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))
  let F' : ℝ → ℝ → ℂ := fun x ξ => (Complex.I * (ξ : ℂ) * h ξ) * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))
  have hF_int : ∀ x : ℝ, Integrable (F x) volume := fun x =>
    hh_int.norm.mono' (hh_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        dsimp [F]; rw [norm_mul, show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((hξh_int.const_mul Complex.I).aestronglyMeasurable.congr (Eventually.of_forall fun ξ => by ring)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hbound_int : Integrable (fun ξ : ℝ => ‖(ξ : ℂ) * h ξ‖) volume := hξh_int.norm
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x => (hF_int x).aestronglyMeasurable) (hF_int x₀)
    hF'_meas
    (Eventually.of_forall fun ξ x _ => by
      dsimp [F']
      rw [norm_mul, show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc, norm_mul, Complex.norm_I, one_mul])
    hbound_int
    (Eventually.of_forall fun ξ x _ => by
      dsimp [F, F']
      have hd1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ) * (ξ : ℂ)) (Complex.I * (ξ : ℂ)) x := by
        have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).mul_const (ξ : ℂ)
        simpa [mul_one] using h
      have hd2 := (hd1.cexp).const_mul (h ξ)
      exact hd2.congr_deriv (by ring))
  exact hres.2

/-! ## 2. Exponential-decay `2π`-periodization, unfolding, and Fourier coefficients -/

noncomputable def periodize2Pi (h : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ∑' m : ℤ, h (θ + 2 * Real.pi * (m : ℝ))

lemma summable_exp_neg_abs_int {α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℤ => Real.exp (-α * |(m : ℝ)|)) := by
  have hr : 0 ≤ Real.exp (-α) ∧ Real.exp (-α) < 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hnat : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one hr.1 hr.2).congr fun n => ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  refine Summable.of_nat_of_neg_add_one (f := fun m : ℤ => Real.exp (-α * |(m : ℝ)|)) ?_ ?_
  · exact hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine (hnat.comp_injective Nat.succ_injective).congr fun n => ?_
    have hneg : |((-( (n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    simp only [Function.comp_apply, hneg]

lemma integrable_exp_neg_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun ξ : ℝ => Real.exp (-α * |ξ|)) volume := by
  have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (-α * ξ)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0
  have hpos : IntegrableOn (fun ξ : ℝ => Real.exp (-α * |ξ|)) (Ioi (0 : ℝ)) volume :=
    h1.congr_fun (fun ξ hξ => by rw [abs_of_pos (mem_Ioi.mp hξ)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun ξ : ℝ => Real.exp (-α * |ξ|)) (Iic (0 : ℝ)) volume := by
    have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (α * ξ)) (Iic (0 : ℝ)) volume :=
      integrableOn_exp_mul_Iic hα 0
    exact h2.congr_fun (fun ξ hξ => by rw [abs_of_nonpos (mem_Iic.mp hξ), mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext x; simp]
  exact hneg.union hpos

lemma periodize2Pi_exp_bounds {h : ℝ → ℂ} {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hh_c : Continuous h) (hh_bd : ∀ ξ : ℝ, ‖h ξ‖ ≤ M * Real.exp (-α * |ξ|)) :
    (∀ θ : ℝ, Summable (fun m : ℤ => h (θ + 2 * Real.pi * (m : ℝ)))) ∧
    Continuous (periodize2Pi h) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi →
      ‖periodize2Pi h θ‖ ≤ M * (2 / (1 - Real.exp (-2 * Real.pi * α)))) := by
  have h2pa : 0 < 2 * Real.pi * α := by positivity
  have hq_pos : 0 < Real.exp (-2 * Real.pi * α) := Real.exp_pos _
  have hq_lt1 : Real.exp (-2 * Real.pi * α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom_shift : ∀ (R θ : ℝ), |θ| ≤ R → ∀ m : ℤ,
      ‖h (θ + 2 * Real.pi * (m : ℝ))‖ ≤ (M * Real.exp (α * R)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) := by
    intro R θ hθ m
    have htri : 2 * Real.pi * |(m : ℝ)| - R ≤ |θ + 2 * Real.pi * (m : ℝ)| := by
      have h1 : |2 * Real.pi * (m : ℝ)| - |θ| ≤ |θ + 2 * Real.pi * (m : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (2 * Real.pi * (m : ℝ)) (-θ)
        simpa [sub_neg_eq_add, add_comm] using this
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1; linarith
    calc ‖h (θ + 2 * Real.pi * (m : ℝ))‖
        ≤ M * Real.exp (-α * |θ + 2 * Real.pi * (m : ℝ)|) := hh_bd _
      _ ≤ M * Real.exp (-α * (2 * Real.pi * |(m : ℝ)| - R)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
      _ = (M * Real.exp (α * R)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) := by
          symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsumm : ∀ θ : ℝ, Summable (fun m : ℤ => h (θ + 2 * Real.pi * (m : ℝ))) := fun θ =>
    Summable.of_norm_bounded ((summable_exp_neg_abs_int h2pa).mul_left (M * Real.exp (α * |θ|)))
      fun m => hdom_shift |θ| θ le_rfl m
  have hcont : Continuous (periodize2Pi h) := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    let R : ℝ := |θ₀| + 1
    have hcu := continuousOn_tsum (f := fun (m : ℤ) (θ : ℝ) => h (θ + 2 * Real.pi * (m : ℝ)))
      (s := closedBall θ₀ 1)
      (u := fun m : ℤ => (M * Real.exp (α * R)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|))
      (fun m => (hh_c.comp (continuous_id.add continuous_const)).continuousOn)
      ((summable_exp_neg_abs_int h2pa).mul_left (M * Real.exp (α * R)))
      (fun m θ hθ => by
        have hle : |θ| ≤ R := by
          have h1 : |θ - θ₀| ≤ 1 := by simpa [Real.dist_eq] using mem_closedBall.mp hθ
          calc |θ| = |(θ - θ₀) + θ₀| := by ring_nf
            _ ≤ |θ - θ₀| + |θ₀| := abs_add_le _ _
            _ ≤ R := by dsimp [R]; linarith
        exact hdom_shift R θ hle m)
    exact hcu.continuousAt (Metric.closedBall_mem_nhds θ₀ zero_lt_one)
  have hbd_02pi : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi →
      ‖periodize2Pi h θ‖ ≤ M * (2 / (1 - Real.exp (-2 * Real.pi * α))) := by
    intro θ hθ0 hθ2
    let q : ℝ := Real.exp (-2 * Real.pi * α)
    have hsum_nat : ∑' n : ℕ, q ^ n = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_pos.le hq_lt1
    let g : ℤ → ℝ := fun m => ‖h (θ + 2 * Real.pi * (m : ℝ))‖
    have hg_sum : Summable g := (hsumm θ).norm
    have hpos : Summable (fun n : ℕ => g n) := hg_sum.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => g (-(n + 1 : ℤ))) :=
      hg_sum.comp_injective (fun a b hab => by omega)
    have hsplit : ∑' m : ℤ, g m = (∑' n : ℕ, g n) + ∑' n : ℕ, g (-(n + 1 : ℤ)) :=
      tsum_of_nat_of_neg_add_one hpos hneg
    have hpos_le : ∑' n : ℕ, g n ≤ M * (1 - q)⁻¹ := by
      calc ∑' n : ℕ, g n
          ≤ ∑' n : ℕ, M * q ^ n := by
            refine Summable.tsum_le_tsum (fun n => ?_) hpos
              ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left M)
            dsimp [g]
            have hge : 2 * Real.pi * (n : ℝ) ≤ |θ + 2 * Real.pi * ((n : ℤ) : ℝ)| := by
              push_cast; rw [abs_of_nonneg (by positivity)]; linarith
            calc ‖h (θ + 2 * Real.pi * ((n : ℤ) : ℝ))‖
                ≤ M * Real.exp (-α * |θ + 2 * Real.pi * ((n : ℤ) : ℝ)|) := hh_bd _
              _ ≤ M * Real.exp (-α * (2 * Real.pi * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
              _ = M * q ^ n := by dsimp [q]; rw [← Real.exp_natCast_mul]; congr 2; ring
        _ = M * (1 - q)⁻¹ := by rw [tsum_mul_left, hsum_nat]
    have hneg_le : ∑' n : ℕ, g (-(n + 1 : ℤ)) ≤ M * (1 - q)⁻¹ := by
      calc ∑' n : ℕ, g (-(n + 1 : ℤ))
          ≤ ∑' n : ℕ, M * q ^ n := by
            refine Summable.tsum_le_tsum (fun n => ?_) hneg
              ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left M)
            dsimp [g]
            have hneg_val : θ + 2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ) ≤ -(2 * Real.pi * (n : ℝ)) := by
              push_cast; linarith
            have hge : 2 * Real.pi * (n : ℝ) ≤ |θ + 2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ)| := by
              rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ 2 * Real.pi * (n : ℝ) by positivity])]; linarith
            calc ‖h (θ + 2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ))‖
                ≤ M * Real.exp (-α * |θ + 2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ)|) := hh_bd _
              _ ≤ M * Real.exp (-α * (2 * Real.pi * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
              _ = M * q ^ n := by dsimp [q]; rw [← Real.exp_natCast_mul]; congr 2; ring
        _ = M * (1 - q)⁻¹ := by rw [tsum_mul_left, hsum_nat]
    calc ‖periodize2Pi h θ‖ ≤ ∑' m : ℤ, g m := norm_tsum_le_tsum_norm hg_sum
      _ ≤ M * (1 - q)⁻¹ + M * (1 - q)⁻¹ := by rw [hsplit]; exact add_le_add hpos_le hneg_le
      _ = M * (2 / (1 - q)) := by ring
  exact ⟨hsumm, hcont, hbd_02pi⟩

lemma periodize2Pi_gap_bound {h : ℝ → ℂ} {M α T : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hT_le : T ≤ 2 * Real.pi)
    (hh_c : Continuous h) (hh_bd : ∀ ξ : ℝ, ‖h ξ‖ ≤ M * Real.exp (-α * |ξ|))
    (hgap : ∀ ξ : ℝ, |ξ| ≤ T → h ξ = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    ‖periodize2Pi h θ‖ ≤ M * Real.exp (-α * T) * (2 + 2 / (1 - Real.exp (-2 * Real.pi * α))) := by
  let q : ℝ := Real.exp (-2 * Real.pi * α)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * α by positivity])
  have hsum_nat : ∑' n : ℕ, q ^ n = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_pos.le hq_lt1
  let g : ℤ → ℝ := fun m => ‖h (θ + 2 * Real.pi * (m : ℝ))‖
  have hg_sum : Summable g := ((periodize2Pi_exp_bounds hM hα hh_c hh_bd).1 θ).norm
  have hpos : Summable (fun n : ℕ => g n) := hg_sum.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ => g (-(n + 1 : ℤ))) :=
    hg_sum.comp_injective (fun a b hab => by omega)
  have hterm_T : ∀ ξ : ℝ, ‖h ξ‖ ≤ M * Real.exp (-α * T) := fun ξ => by
    by_cases hle : |ξ| ≤ T
    · rw [hgap ξ hle, norm_zero]; positivity
    · push Not at hle
      exact (hh_bd ξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM)
  have hsplit : ∑' m : ℤ, g m = (∑' n : ℕ, g n) + ∑' n : ℕ, g (-(n + 1 : ℤ)) :=
    tsum_of_nat_of_neg_add_one hpos hneg
  have hpos_le : ∑' n : ℕ, g n ≤ M * Real.exp (-α * T) + M * Real.exp (-α * T) * (1 - q)⁻¹ := by
    rw [hpos.tsum_eq_zero_add]
    refine add_le_add (hterm_T _) ?_
    calc ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)
        ≤ ∑' n : ℕ, (M * Real.exp (-α * T)) * q ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_) (hpos.comp_injective Nat.succ_injective)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _)
          dsimp [g]
          have hge : T + 2 * Real.pi * (n : ℝ) ≤ |θ + 2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ)| := by
            push_cast; rw [abs_of_nonneg (by positivity)]; linarith
          calc ‖h (θ + 2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ))‖
              ≤ M * Real.exp (-α * |θ + 2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ)|) := hh_bd _
            _ ≤ M * Real.exp (-α * (T + 2 * Real.pi * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
            _ = (M * Real.exp (-α * T)) * q ^ n := by
                dsimp [q]; symm; rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; ring
      _ = M * Real.exp (-α * T) * (1 - q)⁻¹ := by rw [tsum_mul_left, hsum_nat]
  have hneg_le : ∑' n : ℕ, g (-(n + 1 : ℤ)) ≤ M * Real.exp (-α * T) + M * Real.exp (-α * T) * (1 - q)⁻¹ := by
    rw [hneg.tsum_eq_zero_add]
    refine add_le_add (hterm_T _) ?_
    calc ∑' n : ℕ, g (-(((n + 1 : ℕ) : ℤ) + 1))
        ≤ ∑' n : ℕ, (M * Real.exp (-α * T)) * q ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_) (hneg.comp_injective Nat.succ_injective)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _)
          dsimp [g]
          have hge : T + 2 * Real.pi * (n : ℝ) ≤ |θ + 2 * Real.pi * ((-(((n + 1 : ℕ) : ℤ) + 1) : ℤ) : ℝ)| := by
            have hle0 : θ + 2 * Real.pi * ((-(((n + 1 : ℕ) : ℤ) + 1) : ℤ) : ℝ) ≤ 0 := by
              push_cast; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
            rw [abs_of_nonpos hle0]; push_cast; linarith
          calc ‖h (θ + 2 * Real.pi * ((-(((n + 1 : ℕ) : ℤ) + 1) : ℤ) : ℝ))‖
              ≤ M * Real.exp (-α * |θ + 2 * Real.pi * ((-(((n + 1 : ℕ) : ℤ) + 1) : ℤ) : ℝ)|) := hh_bd _
            _ ≤ M * Real.exp (-α * (T + 2 * Real.pi * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
            _ = (M * Real.exp (-α * T)) * q ^ n := by
                dsimp [q]; symm; rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; ring
      _ = M * Real.exp (-α * T) * (1 - q)⁻¹ := by rw [tsum_mul_left, hsum_nat]
  calc ‖periodize2Pi h θ‖ ≤ ∑' m : ℤ, g m := norm_tsum_le_tsum_norm hg_sum
    _ ≤ (M * Real.exp (-α * T) + M * Real.exp (-α * T) * (1 - q)⁻¹) +
        (M * Real.exp (-α * T) + M * Real.exp (-α * T) * (1 - q)⁻¹) := by
        rw [hsplit]; exact add_le_add hpos_le hneg_le
    _ = M * Real.exp (-α * T) * (2 + 2 / (1 - q)) := by ring

lemma periodize2Pi_add_two_pi (h : ℝ → ℂ) (θ : ℝ) (k : ℤ) :
    periodize2Pi h (θ + 2 * Real.pi * (k : ℝ)) = periodize2Pi h θ := by
  unfold periodize2Pi
  rw [← Equiv.tsum_eq (Equiv.addRight (-k))]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]; congr 1; push_cast; ring

lemma integral_Ioc_periodize2Pi {g : ℝ → ℂ} {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hg_c : Continuous g) (hg_bd : ∀ ξ : ℝ, ‖g ξ‖ ≤ M * Real.exp (-α * |ξ|)) :
    (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), periodize2Pi g θ) = ∫ ξ : ℝ, g ξ := by
  have hg_int : Integrable g volume :=
    ((integrable_exp_neg_abs hα).const_mul M).mono' hg_c.aestronglyMeasurable (Eventually.of_forall hg_bd)
  have h2pa : 0 < 2 * Real.pi * α := by positivity
  have hpiece : ∀ m : ℤ,
      (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ + 2 * Real.pi * (m : ℝ))) =
      ∫ ξ in Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m + 1 : ℤ) : ℝ)), g ξ := fun m => by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_add_right (f := g) (2 * Real.pi * (m : ℝ)),
      zero_add, show 2 * Real.pi + 2 * Real.pi * (m : ℝ) = 2 * Real.pi * ((m + 1 : ℤ) : ℝ) by push_cast; ring,
      intervalIntegral.integral_of_le (by push_cast; linarith [Real.two_pi_pos])]
  have hnorm_sum : Summable (fun m : ℤ => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g (θ + 2 * Real.pi * (m : ℝ))‖) := by
    have hdom : ∀ m : ℤ, (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g (θ + 2 * Real.pi * (m : ℝ))‖) ≤
        (2 * Real.pi * M * Real.exp (2 * Real.pi * α)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) := fun m => by
      have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
          ‖g (θ + 2 * Real.pi * (m : ℝ))‖ ≤ (M * Real.exp (2 * Real.pi * α)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) := fun θ hθ => by
        have htri : 2 * Real.pi * |(m : ℝ)| - 2 * Real.pi ≤ |θ + 2 * Real.pi * (m : ℝ)| := by
          have h1 : |2 * Real.pi * (m : ℝ)| - |θ| ≤ |θ + 2 * Real.pi * (m : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (2 * Real.pi * (m : ℝ)) (-θ)
            simpa [sub_neg_eq_add, add_comm] using this
          rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hθ.1] at h1; linarith [hθ.2]
        calc ‖g (θ + 2 * Real.pi * (m : ℝ))‖
            ≤ M * Real.exp (-α * |θ + 2 * Real.pi * (m : ℝ)|) := hg_bd _
          _ ≤ M * Real.exp (-α * (2 * Real.pi * |(m : ℝ)| - 2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
          _ = (M * Real.exp (2 * Real.pi * α)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) := by
              symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hint_m : IntegrableOn (fun θ => ‖g (θ + 2 * Real.pi * (m : ℝ))‖) (Ioc 0 (2 * Real.pi)) volume :=
        (hg_c.comp (continuous_id.add continuous_const)).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      calc ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖g (θ + 2 * Real.pi * (m : ℝ))‖
          ≤ ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), (M * Real.exp (2 * Real.pi * α)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) :=
            setIntegral_mono_on hint_m (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc hpt
        _ = (2 * Real.pi * M * Real.exp (2 * Real.pi * α)) * Real.exp (-(2 * Real.pi * α) * |(m : ℝ)|) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring
    exact Summable.of_nonneg_of_le (fun m => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      hdom ((summable_exp_neg_abs_int h2pa).mul_left _)
  have hint_tsum : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), periodize2Pi g θ) =
      ∑' m : ℤ, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ + 2 * Real.pi * (m : ℝ)) := by
    unfold periodize2Pi
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun m => (hg_c.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hnorm_sum).symm
  rw [hint_tsum]
  simp_rw [hpiece]
  let S : ℤ → Set ℝ := fun m => Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m + 1 : ℤ) : ℝ))
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : 2 * Real.pi * ((i + 1 : ℤ) : ℝ) ≤ 2 * Real.pi * (j : ℝ) :=
        mul_le_mul_of_nonneg_left hle Real.two_pi_pos.le
      linarith [hxi.2, hxj.1]
    · have hle : ((j + 1 : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : 2 * Real.pi * ((j + 1 : ℤ) : ℝ) ≤ 2 * Real.pi * (i : ℝ) :=
        mul_le_mul_of_nonneg_left hle Real.two_pi_pos.le
      linarith [hxj.2, hxi.1]
  have hunion : (⋃ m : ℤ, S m) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    let m : ℤ := ⌈x / (2 * Real.pi)⌉ - 1
    refine ⟨m, ?_, ?_⟩
    · have hm : (m : ℝ) < x / (2 * Real.pi) := by dsimp [m]; push_cast; linarith [Int.ceil_lt_add_one (x / (2 * Real.pi))]
      have := (lt_div_iff₀ Real.two_pi_pos).mp hm; linarith
    · have hm : x / (2 * Real.pi) ≤ ((m + 1 : ℤ) : ℝ) := by dsimp [m]; push_cast; simpa using Int.le_ceil (x / (2 * Real.pi))
      have := (div_le_iff₀ Real.two_pi_pos).mp hm; linarith
  have hiu := MeasureTheory.integral_iUnion (μ := volume) (f := g) (s := S) (fun _ => measurableSet_Ioc) hdisj
    (by rw [hunion]; exact hg_int.integrableOn)
  rw [hunion, Measure.restrict_univ] at hiu
  exact hiu.symm

lemma fourierCoeffOn_periodize2Pi {h : ℝ → ℂ} {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hh_c : Continuous h) (hh_bd : ∀ ξ : ℝ, ‖h ξ‖ ≤ M * Real.exp (-α * |ξ|)) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (periodize2Pi h) (-n) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * r01InvHat h (n : ℝ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le Real.two_pi_pos.le, sub_zero, one_div]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hmode : ∀ θ : ℝ, AddCircle.fourier (- -n) (θ : AddCircle (2 * Real.pi)) • periodize2Pi h θ =
      periodize2Pi (fun ξ => h ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ))) θ := fun θ => by
    rw [neg_neg, smul_eq_mul, AddCircle.fourier_coe_apply]
    have hexp_eq : Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ / ↑(2 * Real.pi)) =
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; field_simp [h2pi_ne]
    rw [hexp_eq]; unfold periodize2Pi
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hper : Complex.exp (Complex.I * ((n : ℝ) : ℂ) * ((θ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) := by
      rw [show Complex.I * ((n : ℝ) : ℂ) * ((θ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
          Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ) + ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [← hper, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun θ _ => hmode θ)]
  have hg_c : Continuous (fun ξ : ℝ => h ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ))) :=
    hh_c.mul (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))
  have hg_bd : ∀ ξ : ℝ, ‖h ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ))‖ ≤ M * Real.exp (-α * |ξ|) := fun ξ => by
    rw [norm_mul, show Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ) = ((((n : ℝ) * ξ : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hh_bd ξ
  rw [integral_Ioc_periodize2Pi hM hα hg_c hg_bd, Complex.real_smul, Complex.ofReal_inv]
  rfl

/-! ## 3. Parseval for `r01InvHat` at integer samples -/

lemma tsum_sq_r01InvHat_int {h : ℝ → ℂ} {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hh_c : Continuous h) (hh_bd : ∀ ξ : ℝ, ‖h ξ‖ ≤ M * Real.exp (-α * |ξ|)) :
    Summable (fun n : ℤ => ‖r01InvHat h (n : ℝ)‖ ^ 2) ∧
    (∑' n : ℤ, ‖r01InvHat h (n : ℝ)‖ ^ 2) =
      2 * Real.pi * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h θ‖ ^ 2 := by
  have hpc := (periodize2Pi_exp_bounds hM hα hh_c hh_bd).2.1
  have hpb := (periodize2Pi_exp_bounds hM hα hh_c hh_bd).2.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hL2 : MemLp (periodize2Pi h) 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    MemLp.of_bound hpc.aestronglyMeasurable (M * (2 / (1 - Real.exp (-2 * Real.pi * α))))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => hpb θ hθ.1.le hθ.2)
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  have hcoeff : ∀ n : ℤ, ‖AddCircle.fourierCoeffOn Real.two_pi_pos (periodize2Pi h) (-n)‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ 2 * ‖r01InvHat h (n : ℝ)‖ ^ 2 := fun n => by
    rw [fourierCoeffOn_periodize2Pi hM hα hh_c hh_bd n, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
  have hhs : HasSum (fun n : ℤ => (2 * Real.pi)⁻¹ ^ 2 * ‖r01InvHat h (n : ℝ)‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h θ‖ ^ 2) := by
    have h1 := (Equiv.neg ℤ).hasSum_iff.mpr hparseval
    simp only [Equiv.neg_apply, sub_zero, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h1
    exact h1.congr_fun fun n => (hcoeff n).symm
  have hhs2 := hhs.mul_left ((2 * Real.pi) ^ 2)
  have hval : (2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h θ‖ ^ 2) =
      2 * Real.pi * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h θ‖ ^ 2 := by
    field_simp [Real.two_pi_pos.ne']
  rw [hval] at hhs2
  have hhs3 : HasSum (fun n : ℤ => ‖r01InvHat h (n : ℝ)‖ ^ 2)
      (2 * Real.pi * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h θ‖ ^ 2) :=
    hhs2.congr_fun fun n => by field_simp [Real.two_pi_pos.ne']
  exact ⟨hhs3.summable, hhs3.tsum_eq⟩

lemma tsum_mul_conj_r01InvHat_int {h₁ h₂ : ℝ → ℂ} {M₁ M₂ α : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hα : 0 < α)
    (hh₁_c : Continuous h₁) (hh₁_bd : ∀ ξ : ℝ, ‖h₁ ξ‖ ≤ M₁ * Real.exp (-α * |ξ|))
    (hh₂_c : Continuous h₂) (hh₂_bd : ∀ ξ : ℝ, ‖h₂ ξ‖ ≤ M₂ * Real.exp (-α * |ξ|)) :
    Summable (fun n : ℤ => r01InvHat h₁ (n : ℝ) * starRingEnd ℂ (r01InvHat h₂ (n : ℝ))) ∧
    (∑' n : ℤ, r01InvHat h₁ (n : ℝ) * starRingEnd ℂ (r01InvHat h₂ (n : ℝ))) =
      (2 * Real.pi : ℂ) * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        periodize2Pi h₁ θ * starRingEnd ℂ (periodize2Pi h₂ θ) := by
  have hs1 := tsum_sq_r01InvHat_int hM₁ hα hh₁_c hh₁_bd
  have hs2 := tsum_sq_r01InvHat_int hM₂ hα hh₂_c hh₂_bd
  have hsumm : Summable (fun n : ℤ => r01InvHat h₁ (n : ℝ) * starRingEnd ℂ (r01InvHat h₂ (n : ℝ))) := by
    refine Summable.of_norm_bounded ((hs1.1.add hs2.1).mul_left (1 / 2 : ℝ)) fun n => ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖r01InvHat h₁ (n : ℝ)‖ - ‖r01InvHat h₂ (n : ℝ)‖)]
  have hlin : ∀ c : ℂ,
      (∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + c * r01InvHat h₂ (n : ℝ)‖ ^ 2) =
        2 * Real.pi * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + c * periodize2Pi h₂ θ‖ ^ 2 := by
    intro c
    have hh_c : Continuous (fun ξ => h₁ ξ + c * h₂ ξ) := hh₁_c.add (continuous_const.mul hh₂_c)
    have hh_bd : ∀ ξ : ℝ, ‖h₁ ξ + c * h₂ ξ‖ ≤ (M₁ + ‖c‖ * M₂) * Real.exp (-α * |ξ|) := fun ξ => by
      calc ‖h₁ ξ + c * h₂ ξ‖ ≤ ‖h₁ ξ‖ + ‖c‖ * ‖h₂ ξ‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ M₁ * Real.exp (-α * |ξ|) + ‖c‖ * (M₂ * Real.exp (-α * |ξ|)) :=
            add_le_add (hh₁_bd ξ) (mul_le_mul_of_nonneg_left (hh₂_bd ξ) (norm_nonneg c))
        _ = (M₁ + ‖c‖ * M₂) * Real.exp (-α * |ξ|) := by ring
    have hinv_add : ∀ n : ℤ, r01InvHat (fun ξ => h₁ ξ + c * h₂ ξ) (n : ℝ) =
        r01InvHat h₁ (n : ℝ) + c * r01InvHat h₂ (n : ℝ) := fun n => by
      have hi1 : Integrable (fun ξ : ℝ => h₁ ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ))) volume :=
        ((integrable_exp_neg_abs hα).const_mul M₁).mono'
          (hh₁_c.mul (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, show Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ) = ((((n : ℝ) * ξ : ℝ)) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hh₁_bd ξ)
      have hi2 : Integrable (fun ξ : ℝ => h₂ ξ * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ))) volume :=
        ((integrable_exp_neg_abs hα).const_mul M₂).mono'
          (hh₂_c.mul (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, show Complex.I * ((n : ℝ) : ℂ) * (ξ : ℂ) = ((((n : ℝ) * ξ : ℝ)) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hh₂_bd ξ)
      unfold r01InvHat
      rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul c)]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
    have hper_add : ∀ θ : ℝ, periodize2Pi (fun ξ => h₁ ξ + c * h₂ ξ) θ =
        periodize2Pi h₁ θ + c * periodize2Pi h₂ θ := fun θ => by
      have s1 := (periodize2Pi_exp_bounds hM₁ hα hh₁_c hh₁_bd).1 θ
      have s2 := (periodize2Pi_exp_bounds hM₂ hα hh₂_c hh₂_bd).1 θ
      unfold periodize2Pi; rw [← tsum_mul_left, ← s1.tsum_add (s2.mul_left c)]
    have hres := (tsum_sq_r01InvHat_int (by positivity : 0 ≤ M₁ + ‖c‖ * M₂) hα hh_c hh_bd).2
    simpa only [hinv_add, hper_add] using hres
  have hpol_pt : ∀ z w : ℂ, 4 * (z * starRingEnd ℂ w) =
      (((‖z + 1 * w‖ ^ 2 - ‖z + (-1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ)) +
      Complex.I * (((‖z + Complex.I * w‖ ^ 2 - ‖z + (-Complex.I) * w‖ ^ 2 : ℝ) : ℂ)) := fun z w => by
    apply Complex.ext <;>
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] <;> ring
  have hpc1 := (periodize2Pi_exp_bounds hM₁ hα hh₁_c hh₁_bd).2.1
  have hpc2 := (periodize2Pi_exp_bounds hM₂ hα hh₂_c hh₂_bd).2.1
  have hint_sq : ∀ c : ℂ, IntegrableOn (fun θ => ‖periodize2Pi h₁ θ + c * periodize2Pi h₂ θ‖ ^ 2)
      (Ioc (0 : ℝ) (2 * Real.pi)) volume := fun c =>
    ((hpc1.add (continuous_const.mul hpc2)).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum_sq : ∀ c : ℂ, Summable (fun n : ℤ => ‖r01InvHat h₁ (n : ℝ) + c * r01InvHat h₂ (n : ℝ)‖ ^ 2) := fun c => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hs1.1.mul_left 2).add (hs2.1.mul_left (2 * ‖c‖ ^ 2)))
    have h1 : ‖r01InvHat h₁ (n : ℝ) + c * r01InvHat h₂ (n : ℝ)‖ ≤ ‖r01InvHat h₁ (n : ℝ)‖ + ‖c‖ * ‖r01InvHat h₂ (n : ℝ)‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    nlinarith [sq_nonneg (‖r01InvHat h₁ (n : ℝ)‖ - ‖c‖ * ‖r01InvHat h₂ (n : ℝ)‖),
      norm_nonneg (r01InvHat h₁ (n : ℝ) + c * r01InvHat h₂ (n : ℝ))]
  have h4eq : 4 * (∑' n : ℤ, r01InvHat h₁ (n : ℝ) * starRingEnd ℂ (r01InvHat h₂ (n : ℝ))) =
      4 * ((2 * Real.pi : ℂ) * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        periodize2Pi h₁ θ * starRingEnd ℂ (periodize2Pi h₂ θ)) := by
    rw [← tsum_mul_left,
      show 4 * ((2 * Real.pi : ℂ) * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), periodize2Pi h₁ θ * starRingEnd ℂ (periodize2Pi h₂ θ)) =
        (2 * Real.pi : ℂ) * (4 * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), periodize2Pi h₁ θ * starRingEnd ℂ (periodize2Pi h₂ θ)) by ring,
      ← integral_const_mul]
    simp_rw [hpol_pt]
    have hts1 : (∑' n : ℤ, (((‖r01InvHat h₁ (n : ℝ) + 1 * r01InvHat h₂ (n : ℝ)‖ ^ 2 -
        ‖r01InvHat h₁ (n : ℝ) + (-1 : ℂ) * r01InvHat h₂ (n : ℝ)‖ ^ 2 : ℝ) : ℂ))) =
        (((∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + 1 * r01InvHat h₂ (n : ℝ)‖ ^ 2) -
          (∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + (-1 : ℂ) * r01InvHat h₂ (n : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tsum, (hsum_sq 1).tsum_sub (hsum_sq (-1))]
    have hts2 : (∑' n : ℤ, Complex.I * (((‖r01InvHat h₁ (n : ℝ) + Complex.I * r01InvHat h₂ (n : ℝ)‖ ^ 2 -
        ‖r01InvHat h₁ (n : ℝ) + (-Complex.I) * r01InvHat h₂ (n : ℝ)‖ ^ 2 : ℝ) : ℂ))) =
        Complex.I * (((∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + Complex.I * r01InvHat h₂ (n : ℝ)‖ ^ 2) -
          (∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + (-Complex.I) * r01InvHat h₂ (n : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
      rw [tsum_mul_left, ← Complex.ofReal_tsum, (hsum_sq Complex.I).tsum_sub (hsum_sq (-Complex.I))]
    have hts_add : (∑' n : ℤ, ((((‖r01InvHat h₁ (n : ℝ) + 1 * r01InvHat h₂ (n : ℝ)‖ ^ 2 -
        ‖r01InvHat h₁ (n : ℝ) + (-1 : ℂ) * r01InvHat h₂ (n : ℝ)‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((‖r01InvHat h₁ (n : ℝ) + Complex.I * r01InvHat h₂ (n : ℝ)‖ ^ 2 -
          ‖r01InvHat h₁ (n : ℝ) + (-Complex.I) * r01InvHat h₂ (n : ℝ)‖ ^ 2 : ℝ) : ℂ)))) =
        (((∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + 1 * r01InvHat h₂ (n : ℝ)‖ ^ 2) -
          (∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + (-1 : ℂ) * r01InvHat h₂ (n : ℝ)‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * (((∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + Complex.I * r01InvHat h₂ (n : ℝ)‖ ^ 2) -
          (∑' n : ℤ, ‖r01InvHat h₁ (n : ℝ) + (-Complex.I) * r01InvHat h₂ (n : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Summable.tsum_add, hts1, hts2]
      · exact Complex.ofRealCLM.summable ((hsum_sq 1).sub (hsum_sq (-1)))
      · exact (Complex.ofRealCLM.summable ((hsum_sq Complex.I).sub (hsum_sq (-Complex.I)))).mul_left Complex.I
    have hi_re : ∀ c₁ c₂ : ℂ, IntegrableOn (fun θ =>
        (((‖periodize2Pi h₁ θ + c₁ * periodize2Pi h₂ θ‖ ^ 2 -
          ‖periodize2Pi h₁ θ + c₂ * periodize2Pi h₂ θ‖ ^ 2 : ℝ) : ℂ)))
        (Ioc (0 : ℝ) (2 * Real.pi)) volume := fun c₁ c₂ =>
      Complex.ofRealCLM.integrable_comp ((hint_sq c₁).sub (hint_sq c₂))
    have hi_ofReal : ∀ c₁ c₂ : ℂ,
        (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (((‖periodize2Pi h₁ θ + c₁ * periodize2Pi h₂ θ‖ ^ 2 -
            ‖periodize2Pi h₁ θ + c₂ * periodize2Pi h₂ θ‖ ^ 2 : ℝ) : ℂ))) =
        (((∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + c₁ * periodize2Pi h₂ θ‖ ^ 2) -
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + c₂ * periodize2Pi h₂ θ‖ ^ 2) : ℝ) : ℂ) := fun c₁ c₂ => by
      have h := Complex.ofRealCLM.integral_comp_comm ((hint_sq c₁).sub (hint_sq c₂))
      dsimp only [Pi.sub_apply, Complex.ofRealCLM_apply] at h
      rw [integral_sub (hint_sq c₁) (hint_sq c₂)] at h
      exact h
    have hi_add : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((((‖periodize2Pi h₁ θ + 1 * periodize2Pi h₂ θ‖ ^ 2 -
            ‖periodize2Pi h₁ θ + (-1 : ℂ) * periodize2Pi h₂ θ‖ ^ 2 : ℝ) : ℂ)) +
          Complex.I * (((‖periodize2Pi h₁ θ + Complex.I * periodize2Pi h₂ θ‖ ^ 2 -
            ‖periodize2Pi h₁ θ + (-Complex.I) * periodize2Pi h₂ θ‖ ^ 2 : ℝ) : ℂ)))) =
        (((∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + 1 * periodize2Pi h₂ θ‖ ^ 2) -
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + (-1 : ℂ) * periodize2Pi h₂ θ‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * (((∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + Complex.I * periodize2Pi h₂ θ‖ ^ 2) -
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi h₁ θ + (-Complex.I) * periodize2Pi h₂ θ‖ ^ 2) : ℝ) : ℂ) := by
      rw [integral_add (hi_re 1 (-1)) ((hi_re Complex.I (-Complex.I)).const_mul Complex.I),
        integral_const_mul, hi_ofReal 1 (-1), hi_ofReal Complex.I (-Complex.I)]
    rw [hts_add, hi_add, hlin 1, hlin (-1), hlin (-Complex.I), hlin Complex.I]
    push_cast; ring
  exact ⟨hsumm, mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq⟩

end R01
end Splitting
end SmallParameterStandardMap
