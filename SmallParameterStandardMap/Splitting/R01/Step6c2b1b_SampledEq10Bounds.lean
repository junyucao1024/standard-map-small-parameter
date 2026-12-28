module

public import SmallParameterStandardMap.Splitting.R01.Step6c2b1a_SampledAlgAndInv
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# `R01` Stage 6c2b1b: `R01` Eq. `(10)` Sequence `ℓ²` / `ℓ^∞` Bounds and `Y'_0 / (2 a / 3) → 1`

Exports `sampled_eq10_bounds`: for `eps ∈ {1, -1}`, there exist `a_0 > 0`, `C_10 ≥ 1` such that
for all `0 < a ≤ a_0` (`η := π / (2 a)`):
- `∑' n : ℤ, (Eseq eps heps a n)^2 ≤ C_10 * exp (-2 * T_r01 * η)` (and identically for `E'seq`, `E''seq`),
- `∑' n : ℤ, (Y'seq eps heps a n)^2 ≤ C_10` and `∑' n : ℤ, (Y''seq eps heps a n)^2 ≤ C_10`,
- `∀ n : ℤ, |Y'seq eps heps a n| ≤ C_10 * a`,
and `Tendsto (fun a => Y'seq eps heps a 0 / (2 * a / 3)) (𝓝[>] 0) (𝓝 1)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

private lemma mode3_sampled_l2_bound {eps : ℝ} (F : ℂ → ZMod 3 → ℂ) (h : ZMod 3 → ℝ → ℂ)
    {M B α : ℝ} (hM : 0 ≤ M) (_hB : 0 ≤ B) (hα : 0 < α)
    (hh_c : ∀ l, Continuous (h l))
    (hh_bd : ∀ l ξ, ‖h l ξ‖ ≤ M * Real.exp (-α * |ξ|))
    (hinv : ∀ l (n : ℤ), mode3 (F (n : ℂ)) l = r01InvHat (h l) (n : ℝ))
    (hper_bd : ∀ l θ, 0 ≤ θ → θ ≤ 2 * Real.pi → ‖periodize2Pi (h l) θ‖ ≤ B) :
    Summable (fun n : ℤ => ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2) ∧
    (∑' n : ℤ, ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2) ≤ 36 * Real.pi ^ 2 * B ^ 2 := by
  have hl_l2 : ∀ l : ZMod 3, Summable (fun n : ℤ => ‖r01InvHat (h l) (n : ℝ)‖ ^ 2) ∧
      (∑' n : ℤ, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2) ≤ 4 * Real.pi ^ 2 * B ^ 2 := fun l => by
    have hp := tsum_sq_r01InvHat_int hM hα (hh_c l) (hh_bd l)
    refine ⟨hp.1, ?_⟩
    rw [hp.2]
    have hint_le : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi (h l) θ‖ ^ 2) ≤ 2 * Real.pi * B ^ 2 := by
      have hpc := (periodize2Pi_exp_bounds hM hα (hh_c l) (hh_bd l)).2.1
      have hi : IntegrableOn (fun θ => ‖periodize2Pi (h l) θ‖ ^ 2) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (hpc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      calc ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi (h l) θ‖ ^ 2
          ≤ ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), B ^ 2 :=
            setIntegral_mono_on hi (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioc fun θ hθ => pow_le_pow_left₀ (norm_nonneg _) (hper_bd l θ hθ.1.le hθ.2) 2
        _ = 2 * Real.pi * B ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal Real.two_pi_pos.le]
    calc 2 * Real.pi * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖periodize2Pi (h l) θ‖ ^ 2
        ≤ 2 * Real.pi * (2 * Real.pi * B ^ 2) := mul_le_mul_of_nonneg_left hint_le Real.two_pi_pos.le
      _ = 4 * Real.pi ^ 2 * B ^ 2 := by ring
  have hpt : ∀ n : ℤ, ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2 ≤
      3 * ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2 := fun n => by
    have hre_le : |(F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re| ≤
        ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ := by
      calc |(F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re|
          ≤ ‖F (n : ℂ) (epsMod3 eps * (n : ZMod 3))‖ := Complex.abs_re_le_norm _
        _ = ‖∑ l : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * l) * mode3 (F (n : ℂ)) l‖ := by
            have hsyn := congrFun (mode3_synth3_identities eps (F (n : ℂ)) 0).2.1 (epsMod3 eps * (n : ZMod 3))
            rw [← hsyn]; unfold synth3; congr 1
            have hcard : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
            have he0 : eMode3 0 = 1 := by unfold eMode3; simp
            rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
            simp only [zero_mul, one_mul, mul_zero, mul_one, mul_comm (2 : ZMod 3), he0]; ring
        _ ≤ ∑ l : ZMod 3, ‖eMode3 ((epsMod3 eps * (n : ZMod 3)) * l) * r01InvHat (h l) (n : ℝ)‖ := by
            simp_rw [hinv]; exact norm_sum_le _ _
        _ = ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ := by
            refine Finset.sum_congr rfl fun l _ => by rw [norm_mul, norm_eMode3, one_mul]
    have hcs : (∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖) ^ 2 ≤ 3 * ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod 3)))
        (f := fun l => ‖r01InvHat (h l) (n : ℝ)‖)
    calc ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2
        = |(F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      _ ≤ 3 * ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2 := hcs
  have hsum_rhs : Summable (fun n : ℤ => 3 * ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2) :=
    ((hasSum_sum fun l _ => (hl_l2 l).1.hasSum).summable).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hsum_rhs
  refine ⟨hs, ?_⟩
  calc ∑' n : ℤ, ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2
      ≤ ∑' n : ℤ, 3 * ∑ l : ZMod 3, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2 := hs.tsum_le_tsum hpt hsum_rhs
    _ = 3 * ∑ l : ZMod 3, ∑' n : ℤ, ‖r01InvHat (h l) (n : ℝ)‖ ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ => (hl_l2 l).1]
    _ ≤ 3 * ∑ _l : ZMod 3, (4 * Real.pi ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hl_l2 l).2) (by norm_num)
    _ = 36 * Real.pi ^ 2 * B ^ 2 := by simp; ring

theorem sampled_eq10_bounds {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ a_0 C_10 : ℝ, 0 < a_0 ∧ 1 ≤ C_10 ∧
      (∀ {a : ℝ}, 0 < a → a ≤ a_0 →
        let η := Real.pi / (2 * a)
        Summable (fun n : ℤ => (Eseq eps heps a n) ^ 2) ∧
        (∑' n : ℤ, (Eseq eps heps a n) ^ 2) ≤ C_10 * Real.exp (-2 * T_r01 * η) ∧
        Summable (fun n : ℤ => (E'seq eps heps a n) ^ 2) ∧
        (∑' n : ℤ, (E'seq eps heps a n) ^ 2) ≤ C_10 * Real.exp (-2 * T_r01 * η) ∧
        Summable (fun n : ℤ => (E''seq eps heps a n) ^ 2) ∧
        (∑' n : ℤ, (E''seq eps heps a n) ^ 2) ≤ C_10 * Real.exp (-2 * T_r01 * η) ∧
        Summable (fun n : ℤ => (Y'seq eps heps a n) ^ 2) ∧
        (∑' n : ℤ, (Y'seq eps heps a n) ^ 2) ≤ C_10 ∧
        Summable (fun n : ℤ => (Y''seq eps heps a n) ^ 2) ∧
        (∑' n : ℤ, (Y''seq eps heps a n) ^ 2) ≤ C_10 ∧
        (∀ n : ℤ, |Y'seq eps heps a n| ≤ C_10 * a)) ∧
      Tendsto (fun a : ℝ => Y'seq eps heps a 0 / (2 * a / 3)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_inv, hbinv_1026, hinv_all⟩ := sampled_real_inv_and_identities heps
  obtain ⟨b_p, C_p, hbp_1026, hCp_nn, hprof_all⟩ := strip_profile_bounds eps heps
  obtain ⟨b_F, C_8, hbF_1026, hC8_1, hF_all⟩ := strip_fourier_identities_and_bounds heps
  obtain ⟨b_u, R_u, _, hRu_1, _, hu_all⟩ := uSol_exists_and_eq P
  let b₀ : ℝ := max (max b_inv b_p) (max b_F b_u)
  have hb₀_1026 : 1026 ≤ b₀ := le_trans hbinv_1026 ((le_max_left _ _).trans (le_max_left _ _))
  have hb₀_inv : b_inv ≤ b₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hb₀_p : b_p ≤ b₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hb₀_F : b_F ≤ b₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hb₀_u : b_u ≤ b₀ := (le_max_right _ _).trans (le_max_right _ _)
  let a_0 : ℝ := 1 / (2 * (b₀ + 3))
  have ha0_pos : 0 < a_0 := by positivity
  let q0 : ℝ := Real.exp (-2 * Real.pi)
  have hq0_lt1 : q0 < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  let B_gap : ℝ := 2 + 2 / (1 - q0)
  let B_per : ℝ := 2 / (1 - q0)
  let M_E : ℝ := C_8 * Real.exp ((b₀ + 1) * T_r01) * B_gap
  let M_Y : ℝ := max 1 T'_r01 * C_8 * Real.exp (b₀ * T'_r01) * B_per
  let C_10 : ℝ := max 1 (max (36 * Real.pi ^ 2 * M_E ^ 2) (max (36 * Real.pi ^ 2 * M_Y ^ 2) (2 / 3 + R_u + C_p)))
  refine ⟨a_0, C_10, ha0_pos, le_max_left _ _, ?_, ?_⟩
  · intro a ha0 ha_le
    let η : ℝ := Real.pi / (2 * a)
    have hab3 : a * (b₀ + 3) ≤ 1 / 2 := by
      have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (b₀ + 3))).mp ha_le
      linarith
    have hab : a * b₀ ≤ 1 / 2 := by nlinarith
    have hη_ge : b₀ + 3 ≤ η := by
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      dsimp [η]; rw [le_div_iff₀ (by positivity : 0 < 2 * a)]; nlinarith
    have hα_ge1 : 1 ≤ η - (b₀ + 1) := by linarith
    have hα_pos : 0 < η - (b₀ + 1) := by linarith
    have hη_ge1 : 1 ≤ η := by linarith
    have hη_pos : 0 < η := by linarith
    have hinv := hinv_all ha0 (by nlinarith : a * (b_inv + 3) ≤ 1 / 2)
    have hF := hF_all ha0 hb₀_F hab
    have hE_exp_l2 : ∀ (F : ℂ → ZMod 3 → ℂ) (h : ZMod 3 → ℝ → ℂ),
        (∀ l, Continuous (h l)) →
        (∀ l ξ, ‖h l ξ‖ ≤ C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|)) →
        (∀ l ξ, |ξ| ≤ T_r01 → h l ξ = 0) →
        (∀ l (n : ℤ), mode3 (F (n : ℂ)) l = r01InvHat (h l) (n : ℝ)) →
        Summable (fun n : ℤ => ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2) ∧
        (∑' n : ℤ, ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2) ≤ C_10 * Real.exp (-2 * T_r01 * η) := by
      intro F h hh_c hh_bd hgap hinv_F
      have hB_nn : 0 ≤ M_E * Real.exp (-T_r01 * η) := by
        have : 0 ≤ B_gap := by dsimp [B_gap]; have := sub_pos.mpr hq0_lt1; positivity
        dsimp [M_E]; positivity
      have hper : ∀ l θ, 0 ≤ θ → θ ≤ 2 * Real.pi → ‖periodize2Pi (h l) θ‖ ≤ M_E * Real.exp (-T_r01 * η) := fun l θ h0 h2 => by
        have hTle : T_r01 ≤ 2 * Real.pi := by unfold T_r01 ω; linarith [Real.pi_pos]
        have h1 := periodize2Pi_gap_bound (by linarith : (0 : ℝ) ≤ C_8) hα_pos hTle (hh_c l) (hh_bd l) (hgap l) h0 h2
        have hq_le : Real.exp (-2 * Real.pi * (η - (b₀ + 1))) ≤ q0 := by
          dsimp [q0]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have hbg : 2 + 2 / (1 - Real.exp (-2 * Real.pi * (η - (b₀ + 1)))) ≤ B_gap := by
          dsimp [B_gap]; have hsub : 0 < 1 - q0 := sub_pos.mpr hq0_lt1; gcongr
        have hexp_eq : Real.exp (-(η - (b₀ + 1)) * T_r01) = Real.exp ((b₀ + 1) * T_r01) * Real.exp (-T_r01 * η) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖periodize2Pi (h l) θ‖
            ≤ C_8 * Real.exp (-(η - (b₀ + 1)) * T_r01) * (2 + 2 / (1 - Real.exp (-2 * Real.pi * (η - (b₀ + 1))))) := h1
          _ ≤ C_8 * Real.exp (-(η - (b₀ + 1)) * T_r01) * B_gap := mul_le_mul_of_nonneg_left hbg (by positivity)
          _ = M_E * Real.exp (-T_r01 * η) := by dsimp [M_E]; rw [hexp_eq]; ring
      have hres := mode3_sampled_l2_bound (eps := eps) F h (by linarith : (0 : ℝ) ≤ C_8) hB_nn hα_pos hh_c hh_bd hinv_F hper
      refine ⟨hres.1, hres.2.trans ?_⟩
      have hsq : (M_E * Real.exp (-T_r01 * η)) ^ 2 = M_E ^ 2 * Real.exp (-2 * T_r01 * η) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      rw [hsq, show 36 * Real.pi ^ 2 * (M_E ^ 2 * Real.exp (-2 * T_r01 * η)) =
        (36 * Real.pi ^ 2 * M_E ^ 2) * Real.exp (-2 * T_r01 * η) by ring]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
    have hY_l2 : ∀ (F : ℂ → ZMod 3 → ℂ) (h : ZMod 3 → ℝ → ℂ),
        (∀ l, Continuous (h l)) →
        (∀ l ξ, ‖h l ξ‖ ≤ (max 1 T'_r01 * C_8 * Real.exp (b₀ * T'_r01)) * Real.exp (-η * |ξ|)) →
        (∀ l (n : ℤ), mode3 (F (n : ℂ)) l = r01InvHat (h l) (n : ℝ)) →
        Summable (fun n : ℤ => ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2) ∧
        (∑' n : ℤ, ((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re) ^ 2) ≤ C_10 := by
      intro F h hh_c hh_bd hinv_F
      have hM_nn : 0 ≤ max 1 T'_r01 * C_8 * Real.exp (b₀ * T'_r01) := by positivity
      have hBp_nn : 0 ≤ B_per := div_nonneg (by norm_num) (sub_pos.mpr hq0_lt1).le
      have hMY_nn : 0 ≤ M_Y := mul_nonneg hM_nn hBp_nn
      have hper : ∀ l θ, 0 ≤ θ → θ ≤ 2 * Real.pi → ‖periodize2Pi (h l) θ‖ ≤ M_Y := fun l θ h0 h2 => by
        have h1 := (periodize2Pi_exp_bounds hM_nn hη_pos (hh_c l) (hh_bd l)).2.2 θ h0 h2
        have hq_le : Real.exp (-2 * Real.pi * η) ≤ q0 := by
          dsimp [q0]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have hbp : 2 / (1 - Real.exp (-2 * Real.pi * η)) ≤ B_per := by
          dsimp [B_per]; have hsub : 0 < 1 - q0 := sub_pos.mpr hq0_lt1; gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left hbp hM_nn)
      have hres := mode3_sampled_l2_bound (eps := eps) F h hM_nn hMY_nn hη_pos hh_c hh_bd hinv_F hper
      exact ⟨hres.1, hres.2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
    have hE_l2 := hE_exp_l2 (defectE P a) (fun l ξ => r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ)
      (fun l => (hinv.2.1 l).2)
      (fun l ξ => (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) (by linarith)))
      (fun l ξ hle => (hF l ξ).2.2.2.2.2.2.2.2.1 hle)
      (fun l n => (hinv.2.2.1 l (n : ℝ)).2.2.1)
    have hE'_l2 := hE_exp_l2 (defectE' P a) (fun l ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ)
      (fun l => (continuous_const.mul Complex.continuous_ofReal).mul (hinv.2.1 l).2)
      (fun l ξ => by
        by_cases h0 : ξ = 0
        · subst h0; simp; linarith
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.2 h0
          calc |ξ| * ‖r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ‖
              ≤ |ξ| * (C_8 * Real.exp (-(η - b₀) * |ξ|) / |ξ|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
            _ = C_8 * Real.exp (-(η - b₀) * |ξ|) := mul_div_cancel₀ _ (abs_ne_zero.mpr h0)
            _ ≤ C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) (by linarith))
      (fun l ξ hle => by rw [(hF l ξ).2.2.2.2.2.2.2.2.1 hle, mul_zero])
      (fun l n => (hinv.2.2.1 l (n : ℝ)).2.2.2.1)
    have hE''_l2 := hE_exp_l2 (defectE'' P a) (fun l ξ => -((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ)
      (fun l => ((Complex.continuous_ofReal.pow 2).neg).mul (hinv.2.1 l).2)
      (fun l ξ => by
        by_cases h0 : ξ = 0
        · subst h0; simp; linarith
        · have hxe : |ξ| * Real.exp (-|ξ|) ≤ 1 := by
            rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp |ξ|])
          rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have h1 := (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.2 h0
          calc |ξ| ^ 2 * ‖r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ‖
              ≤ |ξ| ^ 2 * (C_8 * Real.exp (-(η - b₀) * |ξ|) / |ξ|) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = C_8 * (|ξ| * Real.exp (-|ξ|)) * Real.exp (-(η - (b₀ + 1)) * |ξ|) := by
                have hsq : |ξ| ^ 2 / |ξ| = |ξ| := by field_simp [abs_ne_zero.mpr h0]
                have hexp : Real.exp (-(η - b₀) * |ξ|) = Real.exp (-|ξ|) * Real.exp (-(η - (b₀ + 1)) * |ξ|) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [hexp]; calc |ξ| ^ 2 * (C_8 * (Real.exp (-|ξ|) * Real.exp (-(η - (b₀ + 1)) * |ξ|)) / |ξ|)
                    = C_8 * ((|ξ| ^ 2 / |ξ|) * Real.exp (-|ξ|)) * Real.exp (-(η - (b₀ + 1)) * |ξ|) := by ring
                  _ = _ := by rw [hsq]
            _ ≤ C_8 * 1 * Real.exp (-(η - (b₀ + 1)) * |ξ|) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxe (by linarith)) (Real.exp_pos _).le
            _ = C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) := by rw [mul_one])
      (fun l ξ hle => by rw [(hF l ξ).2.2.2.2.2.2.2.2.1 hle, mul_zero])
      (fun l n => (hinv.2.2.1 l (n : ℝ)).2.2.2.2)
    have hY'_l2 := hY_l2 (ySol' P a) (fun l ξ => r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ)
      (fun l => (hinv.2.1 l).1)
      (fun l ξ => (hF l ξ).2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
        (by calc C_8 * Real.exp (b₀ * T'_r01) = 1 * C_8 * Real.exp (b₀ * T'_r01) := by ring
          _ ≤ max 1 T'_r01 * C_8 * Real.exp (b₀ * T'_r01) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.exp_pos _).le)
        (Real.exp_pos _).le))
      (fun l n => (hinv.2.2.1 l (n : ℝ)).1)
    have hY''_l2 := hY_l2 (ySol'' P a) (fun l ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ)
      (fun l => (continuous_const.mul Complex.continuous_ofReal).mul (hinv.2.1 l).1)
      (fun l ξ => by
        by_cases hbig : T'_r01 ≤ |ξ|
        · rw [(hF l ξ).2.2.2.2.2.2.1 hbig, mul_zero, norm_zero]; positivity
        · push Not at hbig
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |ξ| * ‖r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ‖
              ≤ T'_r01 * (C_8 * Real.exp (b₀ * T'_r01) * Real.exp (-η * |ξ|)) :=
                mul_le_mul hbig.le (hF l ξ).2.2.2.2.2.2.2.2.2.1 (norm_nonneg _) T'_r01_pos.le
            _ ≤ max 1 T'_r01 * C_8 * Real.exp (b₀ * T'_r01) * Real.exp (-η * |ξ|) := by
                rw [show T'_r01 * (C_8 * Real.exp (b₀ * T'_r01) * Real.exp (-η * |ξ|)) =
                  (T'_r01 * C_8 * Real.exp (b₀ * T'_r01)) * Real.exp (-η * |ξ|) by ring]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (Real.exp_pos _).le)
                  (Real.exp_pos _).le)
      (fun l n => (hinv.2.2.1 l (n : ℝ)).2.1)
    have hrho_real : ∀ x : ℝ, rhoS a (x : ℂ) = 1 / a := fun x => by
      unfold rhoS; simp only [Complex.ofReal_im, Complex.ofReal_re, abs_zero, sub_zero]
      exact min_eq_left (by
        have h1 : 1 / a ≤ Real.pi / (2 * a) := by
          rw [div_le_div_iff₀ ha0 (by positivity)]; nlinarith [Real.pi_gt_three, ha0]
        linarith [abs_nonneg x])
    have hreal_mem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b₀ := fun x => by
      rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1.le
    have hY'_inf : ∀ n : ℤ, |Y'seq eps heps a n| ≤ C_10 * a := fun n => by
      have ha_le1 : a ≤ 1 := by
        have h1 : a * 1026 ≤ 1 / 2 := by nlinarith [hab, hb₀_1026]
        linarith
      have hn_mem : (n : ℂ) ∈ stripS a b₀ := by simpa using hreal_mem (n : ℝ)
      have hrho_n : rhoS a (n : ℂ) = 1 / a := by simpa using hrho_real (n : ℝ)
      have hphi_le : ‖phiStrip a (n : ℂ)‖ ≤ (2 / 3 : ℝ) * a := by
        unfold phiStrip
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a / 3),
          show (a : ℂ) * (n : ℂ) = ((a * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
        exact (div_le_iff₀ (Real.cosh_pos _)).mpr (by nlinarith [Real.one_le_cosh (a * (n : ℝ))])
      have hu'_le : ‖(uSol P a).2.1 (n : ℂ)‖ ≤ R_u * a := by
        have h1 := ((hu_all ha0 hb₀_u hab).1.2.2.2.2 (n : ℂ) hn_mem).2.1
        rw [hrho_n, one_div, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le,
          show -(-(7 : ℝ) / 3) = (7 : ℝ) / 3 by ring] at h1
        have hpow : a ^ ((7 : ℝ) / 3) ≤ a := by
          simpa using Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num : (1 : ℝ) ≤ 7 / 3)
        calc ‖(uSol P a).2.1 (n : ℂ)‖
            ≤ R_u * a ^ ((7 : ℝ) / 3) * tailL a (n : ℂ) := h1
          _ ≤ R_u * a * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith))
              (tailL_le_one ha0.le _) (tailL_pos ha0.le _).le (by positivity)
          _ = R_u * a := mul_one _
      have hv'_le : ‖deriv (fun w => vSol P a (uSol P a) w (epsMod3 eps * (n : ZMod 3))) (n : ℂ)‖ ≤ C_p * a := by
        have h1 := (hprof_all ha0 hb₀_p hab (n : ℂ) hn_mem (epsMod3 eps * (n : ZMod 3))).2.1
        rw [hrho_n, one_div, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le, neg_neg] at h1
        have hpow : a ^ ((5 : ℝ) / 3) ≤ a := by
          simpa using Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num : (1 : ℝ) ≤ 5 / 3)
        calc ‖deriv (fun w => vSol P a (uSol P a) w (epsMod3 eps * (n : ZMod 3))) (n : ℂ)‖
            ≤ C_p * a ^ ((5 : ℝ) / 3) * tailL a (n : ℂ) := h1
          _ ≤ C_p * a * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow hCp_nn)
              (tailL_le_one ha0.le _) (tailL_pos ha0.le _).le (by positivity)
          _ = C_p * a := mul_one _
      have hC_ge : 2 / 3 + R_u + C_p ≤ C_10 :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      calc |Y'seq eps heps a n|
          ≤ ‖ySol' P a (n : ℂ) (epsMod3 eps * (n : ZMod 3))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖phiStrip a (n : ℂ)‖ + ‖(uSol P a).2.1 (n : ℂ)‖ +
              ‖deriv (fun w => vSol P a (uSol P a) w (epsMod3 eps * (n : ZMod 3))) (n : ℂ)‖ := by
            unfold ySol'; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (2 / 3) * a + R_u * a + C_p * a := add_le_add (add_le_add hphi_le hu'_le) hv'_le
        _ = (2 / 3 + R_u + C_p) * a := by ring
        _ ≤ C_10 * a := mul_le_mul_of_nonneg_right hC_ge ha0.le
    exact ⟨hE_l2.1, hE_l2.2, hE'_l2.1, hE'_l2.2, hE''_l2.1, hE''_l2.2,
      hY'_l2.1, hY'_l2.2, hY''_l2.1, hY''_l2.2, hY'_inf⟩
  · -- `Y'seq eps heps a 0 / (2 * a / 3) → 1` as `a → 0⁺`
    have hbd_0 : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), |Y'seq eps heps a 0 / (2 * a / 3) - 1| ≤
        (3 / 2) * (R_u + C_p) * a ^ ((2 : ℝ) / 3) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha0_pos zero_lt_one)] with a ⟨ha0, ha_ub⟩
      have ha_le : a ≤ a_0 := (ha_ub.trans_le (min_le_left _ _)).le
      have ha_le1 : a ≤ 1 := (ha_ub.trans_le (min_le_right _ _)).le
      have hab : a * b₀ ≤ 1 / 2 := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (b₀ + 3))).mp ha_le; nlinarith
      have h0_mem : (0 : ℂ) ∈ stripS a b₀ := by
        rw [mem_stripS, Complex.zero_im, abs_zero]; exact (openStripS_props ha0 hab).1.le
      have hrho0 : rhoS a 0 = 1 / a := by
        unfold rhoS; simp only [Complex.zero_im, Complex.zero_re, abs_zero, sub_zero, add_zero]
        exact min_eq_left (by rw [div_le_div_iff₀ ha0 (by positivity)]; nlinarith [Real.pi_gt_three, ha0])
      have hphi0 : phiStrip a 0 = ((2 * a / 3 : ℝ) : ℂ) := by unfold phiStrip; simp [Complex.cosh_zero]
      have hdiff0 : Y'seq eps heps a 0 - 2 * a / 3 = ((uSol P a).2.1 0 + deriv (fun w => vSol P a (uSol P a) w 0) 0).re := by
        unfold Y'seq ySol'; simp only [Int.cast_zero, mul_zero, hphi0, Complex.add_re, Complex.ofReal_re]; ring
      have hu'_0 : ‖(uSol P a).2.1 0‖ ≤ R_u * a ^ ((5 : ℝ) / 3) := by
        have h1 := ((hu_all ha0 hb₀_u hab).1.2.2.2.2 0 h0_mem).2.1
        rw [hrho0, one_div, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le,
          show -(-(7 : ℝ) / 3) = (7 : ℝ) / 3 by ring] at h1
        have hpow : a ^ ((7 : ℝ) / 3) ≤ a ^ ((5 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
        calc ‖(uSol P a).2.1 0‖
            ≤ R_u * a ^ ((7 : ℝ) / 3) * tailL a 0 := h1
          _ ≤ R_u * a ^ ((5 : ℝ) / 3) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith))
              (tailL_le_one ha0.le 0) (tailL_pos ha0.le 0).le (by positivity)
          _ = R_u * a ^ ((5 : ℝ) / 3) := mul_one _
      have hv'_0 : ‖deriv (fun w => vSol P a (uSol P a) w 0) 0‖ ≤ C_p * a ^ ((5 : ℝ) / 3) := by
        have h1 := (hprof_all ha0 hb₀_p hab 0 h0_mem 0).2.1
        rw [hrho0, one_div, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le, neg_neg] at h1
        calc ‖deriv (fun w => vSol P a (uSol P a) w 0) 0‖
            ≤ C_p * a ^ ((5 : ℝ) / 3) * tailL a 0 := h1
          _ ≤ C_p * a ^ ((5 : ℝ) / 3) * 1 := mul_le_mul_of_nonneg_left (tailL_le_one ha0.le 0) (by positivity)
          _ = C_p * a ^ ((5 : ℝ) / 3) := mul_one _
      have hnum : |Y'seq eps heps a 0 - 2 * a / 3| ≤ (R_u + C_p) * a ^ ((5 : ℝ) / 3) := by
        rw [hdiff0]
        calc |((uSol P a).2.1 0 + deriv (fun w => vSol P a (uSol P a) w 0) 0).re|
            ≤ ‖(uSol P a).2.1 0 + deriv (fun w => vSol P a (uSol P a) w 0) 0‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(uSol P a).2.1 0‖ + ‖deriv (fun w => vSol P a (uSol P a) w 0) 0‖ := norm_add_le _ _
          _ ≤ R_u * a ^ ((5 : ℝ) / 3) + C_p * a ^ ((5 : ℝ) / 3) := add_le_add hu'_0 hv'_0
          _ = (R_u + C_p) * a ^ ((5 : ℝ) / 3) := by ring
      have hdiv_eq : Y'seq eps heps a 0 / (2 * a / 3) - 1 = (Y'seq eps heps a 0 - 2 * a / 3) / (2 * a / 3) := by
        field_simp [ha0.ne']
      rw [hdiv_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * a / 3)]
      have hpow_div : a ^ ((5 : ℝ) / 3) / a = a ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_sub_one ha0.ne']; norm_num
      calc |Y'seq eps heps a 0 - 2 * a / 3| / (2 * a / 3)
          ≤ ((R_u + C_p) * a ^ ((5 : ℝ) / 3)) / (2 * a / 3) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = (3 / 2) * (R_u + C_p) * (a ^ ((5 : ℝ) / 3) / a) := by ring
        _ = (3 / 2) * (R_u + C_p) * a ^ ((2 : ℝ) / 3) := by rw [hpow_div]
    have hzero : Tendsto (fun a : ℝ => (3 / 2) * (R_u + C_p) * a ^ ((2 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => a ^ ((2 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [mul_zero] using h1.const_mul ((3 / 2) * (R_u + C_p))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm' (hbd_0.mono fun a ha => by simpa [Real.norm_eq_abs] using ha) hzero

end R01
end Splitting
end SmallParameterStandardMap
