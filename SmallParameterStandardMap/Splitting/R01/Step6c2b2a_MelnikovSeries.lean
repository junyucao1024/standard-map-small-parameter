module

public import SmallParameterStandardMap.Splitting.R01.Step6c2b1a_SampledAlgAndInv

@[expose] public section

/-!
# `R01` Stage 6c2b2a: Exact Fourier-Mode Series Decomposition of `melnikovJ`

1. Defines `melnikovTerm eps heps a m` (`I_term a m`).
2. Exports `melnikov_pair_bound` (reusable bound on `∫ ξ, hY' j ξ * hE k (m ω - ξ)` supported
   on `Ioo (-T'_r01) T'_r01`).
3. Exports `melnikovJ_mode_split`: for `0 < a`, `a * (b + 3) ≤ 1 / 2` (`b ≥ b_ser`):
   ```
   ((melnikovJ eps heps a : ℝ) : ℂ) =
     (4 * π : ℂ) * melnikovTerm eps heps a 1 +
     (2 * π : ℂ) * ∑' n : ℕ, (melnikovTerm eps heps a (n + 2) + melnikovTerm eps heps a (-(n + 2)))
   ```
   with both tail series summable.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

noncomputable def melnikovTerm (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (m : ℤ) : ℂ :=
  let P := r01KernelPack eps heps
  (Complex.I * (m : ℂ) * (ω : ℂ)) * ∑ j : ZMod 3,
    ∫ ξ : ℝ, r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) j) ξ *
      r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) (-(epsMod3 eps * (m : ZMod 3)) - j)) ((m : ℝ) * ω - ξ)

private lemma synth3_eq_sum_univ (v : ZMod 3 → ℂ) (r : ZMod 3) :
    synth3 v r = ∑ l : ZMod 3, eMode3 (r * l) * v l := by
  unfold synth3
  have hcard : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have he0 : eMode3 0 = 1 := by unfold eMode3; simp
  rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [zero_mul, one_mul, mul_zero, mul_one, mul_comm (2 : ZMod 3), he0]; ring

lemma melnikov_pair_bound {hY hE : ℝ → ℂ} {C_Y C_E η b m_real : ℝ}
    (hCY : 0 ≤ C_Y) (hCE : 0 ≤ C_E) (hb : 0 ≤ b) (hη : b ≤ η)
    (hYc : Continuous hY) (hEc : Continuous hE)
    (hY_supp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → hY ξ = 0)
    (hY_bd : ∀ ξ : ℝ, ‖hY ξ‖ ≤ C_Y * Real.exp (-η * |ξ|))
    (hE_bd : ∀ ν : ℝ, ‖hE ν‖ ≤ C_E * Real.exp (-(η - b) * |ν|)) :
    ‖∫ ξ : ℝ, hY ξ * hE (m_real - ξ)‖ ≤
      (2 * T'_r01 * C_Y * C_E * Real.exp (b * T'_r01)) * Real.exp (-(η - b) * |m_real|) := by
  have hsupp : ∀ ξ : ℝ, ξ ∉ Ioo (-T'_r01) T'_r01 → hY ξ * hE (m_real - ξ) = 0 := fun ξ hξ => by
    have hge : T'_r01 ≤ |ξ| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hξ
      rcases hξ with h1 | h2
      · rw [abs_of_nonpos (by linarith [T'_r01_pos])]; linarith
      · rw [abs_of_nonneg (by linarith [T'_r01_pos])]; linarith
    rw [hY_supp ξ hge, zero_mul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hpt : ∀ ξ ∈ Ioo (-T'_r01) T'_r01,
      ‖hY ξ * hE (m_real - ξ)‖ ≤ (C_Y * C_E * Real.exp (b * T'_r01)) * Real.exp (-(η - b) * |m_real|) := fun ξ hξ => by
    have hξ_abs : |ξ| ≤ T'_r01 := abs_le.mpr ⟨hξ.1.le, hξ.2.le⟩
    have htri : |m_real| ≤ |ξ| + |m_real - ξ| := by
      have := abs_add_le ξ (m_real - ξ); rwa [add_sub_cancel] at this
    have hub : |m_real - ξ| ≤ |m_real| + T'_r01 := (abs_sub _ _).trans (by linarith)
    calc ‖hY ξ * hE (m_real - ξ)‖ = ‖hY ξ‖ * ‖hE (m_real - ξ)‖ := norm_mul _ _
      _ ≤ (C_Y * Real.exp (-η * |ξ|)) * (C_E * Real.exp (-(η - b) * |m_real - ξ|)) :=
          mul_le_mul (hY_bd ξ) (hE_bd _) (norm_nonneg _) (by positivity)
      _ = C_Y * C_E * Real.exp (-η * |ξ| + -(η - b) * |m_real - ξ|) := by
          rw [show (C_Y * Real.exp (-η * |ξ|)) * (C_E * Real.exp (-(η - b) * |m_real - ξ|)) =
            C_Y * C_E * (Real.exp (-η * |ξ|) * Real.exp (-(η - b) * |m_real - ξ|)) by ring, ← Real.exp_add]
      _ ≤ C_Y * C_E * Real.exp (b * T'_r01 + -(η - b) * |m_real|) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hCY hCE)
          nlinarith [htri, hub, hb, hη]
      _ = _ := by rw [Real.exp_add]; ring
  have hint : IntegrableOn (fun ξ => ‖hY ξ * hE (m_real - ξ)‖) (Ioo (-T'_r01) T'_r01) volume :=
    (hYc.mul (hEc.comp (continuous_const.sub continuous_id))).norm.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc ‖∫ ξ in Ioo (-T'_r01) T'_r01, hY ξ * hE (m_real - ξ)‖
      ≤ ∫ ξ in Ioo (-T'_r01) T'_r01, ‖hY ξ * hE (m_real - ξ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioo (-T'_r01) T'_r01, (C_Y * C_E * Real.exp (b * T'_r01)) * Real.exp (-(η - b) * |m_real|) :=
        setIntegral_mono_on hint (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo hpt
    _ = (2 * T'_r01 * C_Y * C_E * Real.exp (b * T'_r01)) * Real.exp (-(η - b) * |m_real|) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [T'_r01_pos])]; ring

theorem melnikovJ_mode_split {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_ser : ℝ, 1026 ≤ b_ser ∧ ∀ {a b : ℝ}, 0 < a → b_ser ≤ b → a * (b + 3) ≤ 1 / 2 →
      ((melnikovJ eps heps a : ℝ) : ℂ) =
        (4 * Real.pi : ℂ) * melnikovTerm eps heps a 1 +
        (2 * Real.pi : ℂ) * ∑' n : ℕ,
          (melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ) + melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))) ∧
      Summable (fun n : ℕ => melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ)) ∧
      Summable (fun n : ℕ => melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_inv, hbinv_1026, hinv_all⟩ := sampled_real_inv_and_identities heps
  obtain ⟨b_F, C_8, hbF_1026, hC8_1, hF_all⟩ := strip_fourier_identities_and_bounds heps
  obtain ⟨b_s, hbs_1026, hsymm_all⟩ := strip_profile_symm_and_defect_alg heps
  let b_ser : ℝ := max (max b_inv b_F) b_s
  refine ⟨b_ser, le_trans hbinv_1026 ((le_max_left _ _).trans (le_max_left _ _)), fun {a b} ha0 hb hab3 => ?_⟩
  have hb_inv : b_inv ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb_F : b_F ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb_s : b_s ≤ b := (le_max_right _ _).trans hb
  have hb_ge1026 : 1026 ≤ b := le_trans (le_trans hbinv_1026 ((le_max_left _ _).trans (le_max_left _ _))) hb
  have hω_pos : 0 < ω := by unfold ω; positivity
  let η : ℝ := Real.pi / (2 * a)
  have hab : a * b ≤ 1 / 2 := by nlinarith
  have hη_ge : b + 3 ≤ η := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    dsimp [η]; rw [le_div_iff₀ (by positivity : 0 < 2 * a)]; nlinarith
  have hα_pos : 0 < η - (b + 1) := by linarith
  have hinv := hinv_all ha0 (by nlinarith : a * (b_inv + 3) ≤ 1 / 2)
  have hF := hF_all ha0 hb_F hab
  have hsymm := hsymm_all ha0 hb_s hab
  let hY' : ZMod 3 → ℝ → ℂ := fun l ξ => r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ
  let hE : ZMod 3 → ℝ → ℂ := fun l ξ => r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ
  -- Decay bounds at rate `α := η - (b + 1)`
  have hY'_bd : ∀ (l : ZMod 3) (ξ : ℝ), ‖hY' l ξ‖ ≤ (C_8 * Real.exp (b * T'_r01)) * Real.exp (-(η - (b + 1)) * |ξ|) := fun l ξ =>
    (hF l ξ).2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) (by positivity))
  have hξY'_bd : ∀ (l : ZMod 3) (ξ : ℝ), ‖Complex.I * (ξ : ℂ) * hY' l ξ‖ ≤
      (T'_r01 * C_8 * Real.exp (b * T'_r01)) * Real.exp (-(η - (b + 1)) * |ξ|) := fun l ξ => by
    by_cases hbig : T'_r01 ≤ |ξ|
    · dsimp [hY']; rw [(hF l ξ).2.2.2.2.2.2.1 hbig, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg T'_r01_pos.le (by linarith)) (Real.exp_pos _).le) (Real.exp_pos _).le
    · push Not at hbig
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |ξ| * ‖hY' l ξ‖ ≤ T'_r01 * ((C_8 * Real.exp (b * T'_r01)) * Real.exp (-(η - (b + 1)) * |ξ|)) :=
            mul_le_mul hbig.le (hY'_bd l ξ) (norm_nonneg _) T'_r01_pos.le
        _ = _ := by ring
  have hE_bd : ∀ (l : ZMod 3) (ξ : ℝ), ‖hE l ξ‖ ≤ C_8 * Real.exp (-(η - (b + 1)) * |ξ|) := fun l ξ =>
    (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) (by linarith))
  have hξE_bd : ∀ (l : ZMod 3) (ξ : ℝ), ‖Complex.I * (ξ : ℂ) * hE l ξ‖ ≤ C_8 * Real.exp (-(η - (b + 1)) * |ξ|) := fun l ξ => by
    by_cases h0 : ξ = 0
    · subst h0; simp; linarith
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.2 h0
      calc |ξ| * ‖hE l ξ‖ ≤ |ξ| * (C_8 * Real.exp (-(η - b) * |ξ|) / |ξ|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
        _ = C_8 * Real.exp (-(η - b) * |ξ|) := mul_div_cancel₀ _ (abs_ne_zero.mpr h0)
        _ ≤ C_8 * Real.exp (-(η - (b + 1)) * |ξ|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) (by linarith)
  have hp1 := tsum_sampled_mode3_mul (hF := hY') (hG := fun l ξ => Complex.I * (ξ : ℂ) * hE l ξ)
    heps (by positivity) (by linarith) hα_pos
    (fun l => (hinv.2.1 l).1) hY'_bd
    (fun l => (continuous_const.mul Complex.continuous_ofReal).mul (hinv.2.1 l).2) hξE_bd
  have hp2 := tsum_sampled_mode3_mul (hF := fun l ξ => Complex.I * (ξ : ℂ) * hY' l ξ) (hG := hE)
    heps (mul_nonneg (mul_nonneg T'_r01_pos.le (by linarith : (0 : ℝ) ≤ C_8)) (Real.exp_pos _).le) (by linarith) hα_pos
    (fun l => (continuous_const.mul Complex.continuous_ofReal).mul (hinv.2.1 l).1) hξY'_bd
    (fun l => (hinv.2.1 l).2) hE_bd
  have hseq_eq : ∀ (F : ℂ → ZMod 3 → ℂ) (h : ZMod 3 → ℝ → ℂ) (n : ℤ),
      (∀ l, mode3 (F (n : ℂ)) l = r01InvHat (h l) (n : ℝ)) →
      (F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).im = 0 →
      (∑ l : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * l) * r01InvHat (h l) (n : ℝ)) =
        (((F (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re : ℝ) : ℂ) := fun F h n hhi him => by
    simp_rw [← hhi]; rw [← synth3_eq_sum_univ, congrFun (mode3_synth3_identities eps (F (n : ℂ)) 0).2.1 _]
    apply Complex.ext <;> simp [him]
  have hY's : ∀ n : ℤ, (∑ j : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * j) * r01InvHat (hY' j) (n : ℝ)) =
      ((Y'seq eps heps a n : ℝ) : ℂ) := fun n =>
    hseq_eq (ySol' P a) hY' n (fun l => (hinv.2.2.1 l (n : ℝ)).1) (by simpa using (hsymm.2.1 (n : ℝ) _).2.1)
  have hY''s : ∀ n : ℤ, (∑ j : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * j) *
        r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * hY' j ξ) (n : ℝ)) =
      ((Y''seq eps heps a n : ℝ) : ℂ) := fun n =>
    hseq_eq (ySol'' P a) _ n (fun l => (hinv.2.2.1 l (n : ℝ)).2.1) (by simpa using (hinv.1 (n : ℝ) _).1)
  have hEs : ∀ n : ℤ, (∑ k : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * k) * r01InvHat (hE k) (n : ℝ)) =
      ((Eseq eps heps a n : ℝ) : ℂ) := fun n =>
    hseq_eq (defectE P a) hE n (fun l => (hinv.2.2.1 l (n : ℝ)).2.2.1) (by simpa using (hsymm.2.1 (n : ℝ) _).2.2.2.2.1)
  have hE's : ∀ n : ℤ, (∑ k : ZMod 3, eMode3 ((epsMod3 eps * (n : ZMod 3)) * k) *
        r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * hE k ξ) (n : ℝ)) =
      ((E'seq eps heps a n : ℝ) : ℂ) := fun n =>
    hseq_eq (defectE' P a) _ n (fun l => (hinv.2.2.1 l (n : ℝ)).2.2.2.1) (by simpa using (hsymm.2.1 (n : ℝ) _).2.2.2.2.2)
  have hp1' := hp1.2; have hp2' := hp2.2
  dsimp only at hp1 hp2 hp1' hp2'
  simp_rw [hY's, hE's] at hp1 hp1'
  simp_rw [hY''s, hEs] at hp2 hp2'
  -- Summability of `melnikovTerm eps heps a` and the two RHS series
  have hI_bd : ∀ m : ℤ, ‖melnikovTerm eps heps a m‖ ≤
      (6 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01)) * |(m : ℝ)| * Real.exp (-(η - b) * ω * |(m : ℝ)|) := fun m => by
    unfold melnikovTerm
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg hω_pos.le]
    have hsum_le : ‖∑ j : ZMod 3, ∫ ξ : ℝ, hY' j ξ * hE (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ)‖ ≤
        3 * ((2 * T'_r01 * (C_8 * Real.exp (b * T'_r01)) * C_8 * Real.exp (b * T'_r01)) * Real.exp (-(η - b) * |(m : ℝ) * ω|)) := by
      calc ‖∑ j : ZMod 3, _‖ ≤ ∑ j : ZMod 3, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j : ZMod 3, _ := Finset.sum_le_sum fun j _ =>
            melnikov_pair_bound (by positivity) (by linarith) (by linarith) (by linarith)
              (hinv.2.1 j).1 (hinv.2.1 _).2 (fun ξ h => (hF j ξ).2.2.2.2.2.2.1 h)
              (fun ξ => (hF j ξ).2.2.2.2.2.2.2.2.2.1) (fun ν => (hF _ ν).2.2.2.2.2.2.2.2.2.2.2.1)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]; ring
    calc |(m : ℝ)| * ω * ‖∑ j : ZMod 3, _‖
        ≤ |(m : ℝ)| * ω * (3 * ((2 * T'_r01 * (C_8 * Real.exp (b * T'_r01)) * C_8 * Real.exp (b * T'_r01)) *
            Real.exp (-(η - b) * |(m : ℝ) * ω|))) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by
          rw [abs_mul, abs_of_pos hω_pos, show -(η - b) * (|(m : ℝ)| * ω) = -(η - b) * ω * |(m : ℝ)| by ring,
            show Real.exp (2 * b * T'_r01) = Real.exp (b * T'_r01) * Real.exp (b * T'_r01) by rw [← Real.exp_add]; congr 1; ring]
          ring
  have hI_sum : Summable (melnikovTerm eps heps a) := by
    have hαw : 0 < ((η - b) * ω) / 2 := by nlinarith [hη_ge, hω_pos]
    refine Summable.of_norm_bounded ((summable_exp_neg_abs_int hαw).mul_left
      (6 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01) * (2 / ((η - b) * ω)))) fun m => ?_
    have hxe : ((η - b) * ω / 2) * |(m : ℝ)| * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) ≤ 1 := by
      rw [show -((η - b) * ω / 2) * |(m : ℝ)| = -(((η - b) * ω / 2) * |(m : ℝ)|) by ring, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (((η - b) * ω / 2) * |(m : ℝ)|)])
    have h1 : |(m : ℝ)| * Real.exp (-(η - b) * ω * |(m : ℝ)|) ≤
        (2 / ((η - b) * ω)) * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) := by
      have hsplit : Real.exp (-(η - b) * ω * |(m : ℝ)|) =
          Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos : 0 < (η - b) * ω := by nlinarith [hη_ge, hω_pos]
      have hcancel : (2 / ((η - b) * ω)) * (((η - b) * ω / 2) * |(m : ℝ)|) = |(m : ℝ)| := by
        field_simp [(by linarith : η - b ≠ 0), hω_pos.ne']
      rw [hsplit]
      calc |(m : ℝ)| * (Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|))
          = (2 / ((η - b) * ω)) * (((η - b) * ω / 2) * |(m : ℝ)| * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|)) *
              Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) := by
                rw [show (2 / ((η - b) * ω)) * (((η - b) * ω / 2) * |(m : ℝ)| * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|)) *
                  Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) =
                  ((2 / ((η - b) * ω)) * (((η - b) * ω / 2) * |(m : ℝ)|)) *
                    (Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|)) by ring, hcancel]
        _ ≤ (2 / ((η - b) * ω)) * 1 * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxe (by positivity)) (Real.exp_pos _).le
        _ = _ := by rw [mul_one]
    calc ‖melnikovTerm eps heps a m‖
        ≤ (6 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01)) * (|(m : ℝ)| * Real.exp (-(η - b) * ω * |(m : ℝ)|)) := by
          simpa [mul_assoc] using hI_bd m
      _ ≤ (6 * T'_r01 * ω * C_8 ^ 2 * Real.exp (2 * b * T'_r01)) *
            ((2 / ((η - b) * ω)) * Real.exp (-((η - b) * ω / 2) * |(m : ℝ)|)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) T'_r01_pos.le)
            hω_pos.le) (sq_nonneg C_8)) (Real.exp_pos _).le)
      _ = _ := by ring
  have hcomb_m : ∀ m : ℤ,
      (∑ j : ZMod 3, ∫ ξ : ℝ, hY' j ξ * (Complex.I * (((m : ℝ) * ω - ξ : ℝ) : ℂ) * hE (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ))) +
      (∑ j : ZMod 3, ∫ ξ : ℝ, (Complex.I * (ξ : ℂ) * hY' j ξ) * hE (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ)) =
      melnikovTerm eps heps a m := fun m => by
    unfold melnikovTerm; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k : ZMod 3 := -(epsMod3 eps * (m : ZMod 3)) - j
    have hi1 : Integrable (fun ξ : ℝ => hY' j ξ * (Complex.I * (((m : ℝ) * ω - ξ : ℝ) : ℂ) * hE k ((m : ℝ) * ω - ξ))) volume :=
      ((integrable_exp_neg_abs hα_pos).const_mul (C_8 * Real.exp (b * T'_r01) * C_8)).mono'
        ((hinv.2.1 j).1.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).mul
          ((hinv.2.1 k).2.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul]
          calc ‖hY' j ξ‖ * ‖Complex.I * (((m : ℝ) * ω - ξ : ℝ) : ℂ) * hE k ((m : ℝ) * ω - ξ)‖
              ≤ (C_8 * Real.exp (b * T'_r01) * Real.exp (-(η - (b + 1)) * |ξ|)) * (C_8 * 1) :=
                mul_le_mul (hY'_bd j ξ) ((hξE_bd k _).trans (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ((m : ℝ) * ω - ξ)])) (by linarith)))
                  (norm_nonneg _) (by positivity)
            _ = _ := by ring)
    have hi2 : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ) * hY' j ξ) * hE k ((m : ℝ) * ω - ξ)) volume :=
      ((integrable_exp_neg_abs hα_pos).const_mul (T'_r01 * C_8 * Real.exp (b * T'_r01) * C_8)).mono'
        (((continuous_const.mul Complex.continuous_ofReal).mul (hinv.2.1 j).1).mul
          ((hinv.2.1 k).2.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [norm_mul]
          calc ‖Complex.I * (ξ : ℂ) * hY' j ξ‖ * ‖hE k ((m : ℝ) * ω - ξ)‖
              ≤ (T'_r01 * C_8 * Real.exp (b * T'_r01) * Real.exp (-(η - (b + 1)) * |ξ|)) * (C_8 * 1) :=
                mul_le_mul (hξY'_bd j ξ) ((hE_bd k _).trans (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ((m : ℝ) * ω - ξ)])) (by linarith)))
                  (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg T'_r01_pos.le (by linarith)) (Real.exp_pos _).le) (Real.exp_pos _).le)
            _ = _ := by ring)
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by push_cast; ring)
  have hs2_m : Summable (fun m : ℤ => ∑ j : ZMod 3,
      ∫ ξ : ℝ, (Complex.I * (ξ : ℂ) * hY' j ξ) * hE (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ)) := by
    have hαw : 0 < (η - b) * ω := by nlinarith [hη_ge, hω_pos]
    refine Summable.of_norm_bounded ((summable_exp_neg_abs_int hαw).mul_left
      (6 * T'_r01 ^ 2 * C_8 ^ 2 * Real.exp (2 * b * T'_r01))) fun m => ?_
    calc ‖∑ j : ZMod 3, _‖ ≤ ∑ j : ZMod 3, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ZMod 3, ((2 * T'_r01 * (T'_r01 * C_8 * Real.exp (b * T'_r01)) * C_8 * Real.exp (b * T'_r01)) *
            Real.exp (-(η - b) * |(m : ℝ) * ω|)) :=
          Finset.sum_le_sum fun j _ =>
            melnikov_pair_bound (hY := fun ξ => Complex.I * (ξ : ℂ) * hY' j ξ)
              (mul_nonneg (mul_nonneg T'_r01_pos.le (by linarith : (0 : ℝ) ≤ C_8)) (Real.exp_pos _).le)
              (by linarith) (by linarith) (by linarith)
              ((continuous_const.mul Complex.continuous_ofReal).mul (hinv.2.1 j).1) (hinv.2.1 _).2
              (fun ξ h => by dsimp [hY']; rw [(hF j ξ).2.2.2.2.2.2.1 h, mul_zero])
              (fun ξ => by
                by_cases hbig : T'_r01 ≤ |ξ|
                · dsimp [hY']; rw [(hF j ξ).2.2.2.2.2.2.1 hbig, mul_zero, norm_zero]
                  exact mul_nonneg (mul_nonneg (mul_nonneg T'_r01_pos.le (by linarith)) (Real.exp_pos _).le) (Real.exp_pos _).le
                · push Not at hbig
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  calc |ξ| * ‖hY' j ξ‖ ≤ T'_r01 * (C_8 * Real.exp (b * T'_r01) * Real.exp (-η * |ξ|)) :=
                        mul_le_mul hbig.le (hF j ξ).2.2.2.2.2.2.2.2.2.1 (norm_nonneg _) T'_r01_pos.le
                    _ = _ := by ring)
              (fun ν => (hF _ ν).2.2.2.2.2.2.2.2.2.2.2.1)
      _ = _ := by
          rw [abs_mul, abs_of_pos hω_pos, show -(η - b) * (|(m : ℝ)| * ω) = -((η - b) * ω) * |(m : ℝ)| by ring,
            show Real.exp (2 * b * T'_r01) = Real.exp (b * T'_r01) * Real.exp (b * T'_r01) by rw [← Real.exp_add]; congr 1; ring]
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hs1_m : Summable (fun m : ℤ => ∑ j : ZMod 3,
      ∫ ξ : ℝ, hY' j ξ * (Complex.I * (((m : ℝ) * ω - ξ : ℝ) : ℂ) * hE (-(epsMod3 eps * (m : ZMod 3)) - j) ((m : ℝ) * ω - ξ))) :=
    (hI_sum.sub hs2_m).congr fun m => by linear_combination -(hcomb_m m)
  have hJ_c : ((melnikovJ eps heps a : ℝ) : ℂ) = (2 * Real.pi : ℂ) * ∑' m : ℤ, melnikovTerm eps heps a m := by
    unfold melnikovJ; rw [Complex.ofReal_tsum]
    have hadd_n : (∑' n : ℤ, ((Y'seq eps heps a n * E'seq eps heps a n + Y''seq eps heps a n * Eseq eps heps a n : ℝ) : ℂ)) =
        (∑' n : ℤ, ((Y'seq eps heps a n : ℝ) : ℂ) * ((E'seq eps heps a n : ℝ) : ℂ)) +
        (∑' n : ℤ, ((Y''seq eps heps a n : ℝ) : ℂ) * ((Eseq eps heps a n : ℝ) : ℂ)) := by
      rw [← hp1.1.tsum_add hp2.1]; exact tsum_congr fun n => by push_cast; rfl
    rw [hadd_n, hp1', hp2', ← mul_add, ← hs1_m.tsum_add hs2_m]
    congr 1; exact tsum_congr hcomb_m
  -- Symmetry `melnikovTerm (-1) = melnikovTerm 1` and `melnikovTerm 0 = 0`
  have hI0 : melnikovTerm eps heps a 0 = 0 := by simp [melnikovTerm]
  have hIm1 : melnikovTerm eps heps a (-1) = melnikovTerm eps heps a 1 := by
    unfold melnikovTerm
    have hsum_eq : (∑ j : ZMod 3, ∫ ξ : ℝ, hY' j ξ * hE (-(epsMod3 eps * ((-1 : ℤ) : ZMod 3)) - j) (((-1 : ℤ) : ℝ) * ω - ξ)) =
        -(∑ j : ZMod 3, ∫ ξ : ℝ, hY' j ξ * hE (-(epsMod3 eps * ((1 : ℤ) : ZMod 3)) - j) (((1 : ℤ) : ℝ) * ω - ξ)) := by
      rw [← Equiv.sum_comp (Equiv.neg (ZMod 3)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [Equiv.neg]; rw [← MeasureTheory.integral_neg_eq_self, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp [hY', hE]
      have hy_s := (hF (-j) ξ).2.2.2.1; rw [neg_neg] at hy_s
      have hE_s := (hF (-(-(epsMod3 eps * (1 : ZMod 3)) - j)) (ω - ξ)).2.2.2.2.1; rw [neg_neg] at hE_s
      have hidx : -(epsMod3 eps * ((-1 : ℤ) : ZMod 3)) - -j = -(-(epsMod3 eps * (1 : ZMod 3)) - j) := by push_cast; ring
      have harg : ((-1 : ℤ) : ℝ) * ω - -ξ = -(ω - ξ) := by push_cast; ring
      have harg1 : ((1 : ℤ) : ℝ) * ω - ξ = ω - ξ := by push_cast; ring
      have hidx1 : -(epsMod3 eps * ((1 : ℤ) : ZMod 3)) - j = -(epsMod3 eps * (1 : ZMod 3)) - j := by push_cast; rfl
      rw [hidx, hidx1, harg, harg1, hy_s, hE_s]; ring
    dsimp [hY', hE, P] at hsum_eq ⊢
    rw [hsum_eq]; push_cast; ring
  have hpos_sum : Summable (fun n : ℕ => melnikovTerm eps heps a n) := hI_sum.comp_injective Int.ofNat_injective
  have hpos1 : Summable (fun n : ℕ => melnikovTerm eps heps a ((n + 1 : ℕ) : ℤ)) :=
    hpos_sum.comp_injective Nat.succ_injective
  have hneg_sum : Summable (fun n : ℕ => melnikovTerm eps heps a (-(n + 1 : ℤ))) := hI_sum.comp_injective (fun _ _ h => by omega)
  have hpos2 : Summable (fun n : ℕ => melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ)) :=
    hpos1.comp_injective Nat.succ_injective
  have hneg2 : Summable (fun n : ℕ => melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))) :=
    (hneg_sum.comp_injective Nat.succ_injective).congr fun n => by dsimp only [Function.comp_apply]; congr 1
  have hts_split : ∑' m : ℤ, melnikovTerm eps heps a m =
      2 * melnikovTerm eps heps a 1 + ∑' n : ℕ,
        (melnikovTerm eps heps a ((n + 2 : ℕ) : ℤ) + melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ)))) := by
    rw [tsum_of_nat_of_neg_add_one hpos_sum hneg_sum, hpos_sum.tsum_eq_zero_add,
      hpos1.tsum_eq_zero_add, hneg_sum.tsum_eq_zero_add, hpos2.tsum_add hneg2]
    have hn_eq : (∑' n : ℕ, melnikovTerm eps heps a (-(((n + 1 : ℕ) : ℤ) + 1))) =
        ∑' n : ℕ, melnikovTerm eps heps a (-(((n + 2 : ℕ) : ℤ))) :=
      tsum_congr fun n => by congr 1
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    rw [hI0, hIm1, hn_eq]; ring
  refine ⟨?_, hpos2, hneg2⟩
  rw [hJ_c, hts_split]; ring

end R01
end Splitting
end SmallParameterStandardMap
