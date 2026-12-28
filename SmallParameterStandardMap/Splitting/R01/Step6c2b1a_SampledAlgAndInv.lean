module

public import SmallParameterStandardMap.Splitting.R01.Step6c2a2_SampledMode3Mul

@[expose] public section

/-!
# `R01` Stage 6c2b1a: Sampled Sequences, Fourier Inversion, and Discrete Operator Identities

1. Defines `ySol''`, `defectE''`, centered second difference `Δseq`, sampled real sequences
   `Yseq`, `Y'seq`, `Y''seq`, `Eseq`, `E'seq`, `E''seq`, and `melnikovJ`.
2. Proves `sampled_real_inv_and_identities`:
   - Real-valuedness of `ySol''` and `defectE''` on `ℝ`,
   - Continuity and Fourier-inversion formulas for `mode3 ySol'`, `mode3 ySol''`, `mode3 defectE`,
     `mode3 defectE'`, and `mode3 defectE''` on `ℝ`,
   - Parity symmetries (`Y`, `Y''`, `E`, `E''` odd; `Y'`, `E'` even) and exact discrete operator
     identities for `Eseq`, `E'seq`, `E''seq` on `ℤ`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

noncomputable def ySol'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  deriv (fun w => ySol' P a w r) t

noncomputable def defectE'' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  deriv (fun w => defectE' P a w r) t

noncomputable def Δseq (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  u (n + 1) - 2 * u n + u (n - 1)

noncomputable def Yseq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (ySol (r01KernelPack eps heps) a (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re

noncomputable def Y'seq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (ySol' (r01KernelPack eps heps) a (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re

noncomputable def Y''seq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (ySol'' (r01KernelPack eps heps) a (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re

noncomputable def Eseq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (defectE (r01KernelPack eps heps) a (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re

noncomputable def E'seq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (defectE' (r01KernelPack eps heps) a (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re

noncomputable def E''seq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) (n : ℤ) : ℝ :=
  (defectE'' (r01KernelPack eps heps) a (n : ℂ) (epsMod3 eps * (n : ZMod 3))).re

noncomputable def melnikovJ (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (a : ℝ) : ℝ :=
  ∑' n : ℤ, (Y'seq eps heps a n * E'seq eps heps a n + Y''seq eps heps a n * Eseq eps heps a n)

private lemma real_deriv_im_zero {f : ℂ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ)) (him : ∀ u : ℝ, (f (u : ℂ)).im = 0) :
    (deriv f (x : ℂ)).im = 0 := by
  have hd : HasDerivAt (fun u : ℝ => (f (u : ℂ)).im) ((deriv f (x : ℂ)).im) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.hasDerivAt.comp_ofReal)
  have hz : HasDerivAt (fun u : ℝ => (f (u : ℂ)).im) 0 x := by
    have : (fun u : ℝ => (f (u : ℂ)).im) = fun _ => (0 : ℝ) := funext him
    rw [this]; exact hasDerivAt_const x (0 : ℝ)
  exact hd.unique hz

lemma phase3_eps_mod_sin_cos {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (n : ℤ) (y : ℝ) :
    Real.sin ((((epsMod3 eps * (n : ZMod 3)).val : ℝ) * ω) + y) = Real.sin (eps * (n : ℝ) * ω + y) ∧
    Real.cos ((((epsMod3 eps * (n : ZMod 3)).val : ℝ) * ω) + y) = Real.cos (eps * (n : ℝ) * ω + y) := by
  let s : ℤ := if eps = 1 then 1 else -1
  have hs_r : (s : ℝ) = eps := by
    rcases heps with rfl | rfl
    · simp [s]
    · simp [s, show (-1 : ℝ) ≠ 1 by norm_num]
  have hs_z : (s : ZMod 3) = epsMod3 eps := by
    rcases heps with rfl | rfl
    · simp [s, epsMod3]
    · simp [s, epsMod3, show (-1 : ℝ) ≠ 1 by norm_num]
  have h0 : 0 ≤ (s * n) % 3 := Int.emod_nonneg (s * n) (by decide)
  have hlt : ((s * n) % 3).toNat < 3 := by
    have := Int.emod_lt_of_pos (s * n) (by decide : (0 : ℤ) < 3); omega
  have hval : ((epsMod3 eps * (n : ZMod 3)).val : ℤ) = (s * n) % 3 := by
    have hz : epsMod3 eps * (n : ZMod 3) = (((s * n) % 3).toNat : ZMod 3) := by
      have hdiv : (3 : ℤ) * ((s * n) / 3) + (s * n) % 3 = s * n := by omega
      calc epsMod3 eps * (n : ZMod 3) = ((s * n : ℤ) : ZMod 3) := by rw [← hs_z]; push_cast; rfl
        _ = (((3 : ℤ) * ((s * n) / 3) + (s * n) % 3 : ℤ) : ZMod 3) := by rw [hdiv]
        _ = (((s * n) % 3 : ℤ) : ZMod 3) := by push_cast; simp [show (3 : ZMod 3) = 0 by decide]
        _ = (((s * n) % 3).toNat : ZMod 3) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg h0]
  have hdiff : eps * (n : ℝ) * ω + y = (((epsMod3 eps * (n : ZMod 3)).val : ℝ) * ω + y) +
      (((s * n) / 3 : ℤ) : ℝ) * (2 * Real.pi) := by
    have hdiv : (s : ℝ) * (n : ℝ) = (((epsMod3 eps * (n : ZMod 3)).val : ℤ) : ℝ) + 3 * (((s * n) / 3 : ℤ) : ℝ) := by
      rw [hval]; exact_mod_cast (show s * n = (s * n) % 3 + 3 * ((s * n) / 3) by omega)
    rw [show eps * (n : ℝ) * ω = ((s : ℝ) * (n : ℝ)) * ω by rw [hs_r], hdiv]; unfold ω; push_cast; ring
  rw [hdiff]
  exact ⟨(Real.sin_periodic.int_mul ((s * n) / 3) _).symm, (Real.cos_periodic.int_mul ((s * n) / 3) _).symm⟩

theorem sampled_real_inv_and_identities {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_0 : ℝ, 1026 ≤ b_0 ∧ ∀ {a : ℝ}, 0 < a → a * (b_0 + 3) ≤ 1 / 2 →
      let P := r01KernelPack eps heps
      let K := 2 * a ^ ((2 : ℝ) / 3)
      -- (1) Real-valuedness of `ySol''` and `defectE''` on `ℝ`
      (∀ (x : ℝ) (r : ZMod 3), (ySol'' P a (x : ℂ) r).im = 0 ∧ (defectE'' P a (x : ℂ) r).im = 0) ∧
      -- (2) Continuity of `r01Hat (mode3 ySol' l)` and `r01Hat (mode3 defectE l)`
      (∀ l : ZMod 3, Continuous (r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l)) ∧
        Continuous (r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l))) ∧
      -- (3) Fourier inversion representations for all 5 derivatives / modes on `ℝ`
      (∀ (l : ZMod 3) (x : ℝ),
        mode3 (ySol' P a (x : ℂ)) l = r01InvHat (fun ξ => r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) x ∧
        mode3 (ySol'' P a (x : ℂ)) l = r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) x ∧
        mode3 (defectE P a (x : ℂ)) l = r01InvHat (fun ξ => r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x ∧
        mode3 (defectE' P a (x : ℂ)) l = r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x ∧
        mode3 (defectE'' P a (x : ℂ)) l = r01InvHat (fun ξ => -((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x) ∧
      -- (4) Parity & discrete operator identities on `ℤ`
      (∀ n : ℤ,
        Yseq eps heps a (-n) = -Yseq eps heps a n ∧
        Y'seq eps heps a (-n) = Y'seq eps heps a n ∧
        Y''seq eps heps a (-n) = -Y''seq eps heps a n ∧
        Eseq eps heps a (-n) = -Eseq eps heps a n ∧
        E'seq eps heps a (-n) = E'seq eps heps a n ∧
        E''seq eps heps a (-n) = -E''seq eps heps a n ∧
        Eseq eps heps a n = -K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) - Δseq (Yseq eps heps a) n ∧
        E'seq eps heps a n = -K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y'seq eps heps a n - Δseq (Y'seq eps heps a) n ∧
        E''seq eps heps a n = -K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y''seq eps heps a n +
          K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) * (Y'seq eps heps a n) ^ 2 - Δseq (Y''seq eps heps a) n) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_p, C_p, hbp_1026, hCp_nn, hprof_all⟩ := strip_profile_bounds eps heps
  obtain ⟨b_s, hbs_1026, hsymm_all⟩ := strip_profile_symm_and_defect_alg heps
  obtain ⟨b_d, C_d, hbd_1026, hCd_nn, hdef_all⟩ := strip_defect_bounds heps
  obtain ⟨b_F, C_8, hbF_1026, hC8_1, hF_all⟩ := strip_fourier_identities_and_bounds heps
  let b₀ : ℝ := max (max (max b_0 b_p) (max b_s b_d)) b_F
  have hb₀_1026 : 1026 ≤ b₀ := le_trans hb0_1026 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hb₀_0 : b_0 ≤ b₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hb₀_p : b_p ≤ b₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hb₀_s : b_s ≤ b₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hb₀_d : b_d ≤ b₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hb₀_F : b_F ≤ b₀ := le_max_right _ _
  refine ⟨b₀, hb₀_1026, fun {a} ha0 hab3 => ?_⟩
  let η : ℝ := Real.pi / (2 * a)
  let K : ℝ := 2 * a ^ ((2 : ℝ) / 3)
  have hab : a * b₀ ≤ 1 / 2 := by nlinarith
  have hab1 : a * (b₀ - 1) ≤ 1 / 2 := by nlinarith
  have hη_ge : b₀ + 3 ≤ η := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    dsimp [η]; rw [le_div_iff₀ (by positivity : 0 < 2 * a)]
    nlinarith [hab3, hpi]
  have hα_pos : 0 < η - (b₀ + 1) := by linarith
  have hη_pos : 0 < η := by linarith
  have hopen1 : IsOpen (openStripS a (b₀ - 1)) := (openStripS_props ha0 hab1).2.1
  have hsub1 : stripS a b₀ ⊆ openStripS a (b₀ - 1) := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b₀ := hz; linarith
  have hreal_mem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b₀ := fun x => by
    rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1.le
  have hholo := hholo_all ha0 hb₀_0 hab
  have hprof := hprof_all ha0 hb₀_p hab
  have hsymm := hsymm_all ha0 hb₀_s hab
  have hdef := hdef_all ha0 hb₀_d hab
  have hF := hF_all ha0 hb₀_F hab
  -- (1) Real-valuedness of `ySol''` and `defectE''` on `ℝ`
  have him2 : ∀ (x : ℝ) (r : ZMod 3), (ySol'' P a (x : ℂ) r).im = 0 ∧ (defectE'' P a (x : ℂ) r).im = 0 := fun x r => by
    have hd_y' : DifferentiableAt ℂ (fun w => ySol' P a w r) (x : ℂ) :=
      ((hholo.1 r).2.1 (x : ℂ) (hsub1 (hreal_mem x))).differentiableAt (hopen1.mem_nhds (hsub1 (hreal_mem x)))
    have hd_E' : DifferentiableAt ℂ (fun w => defectE' P a w r) (x : ℂ) :=
      (((hholo.1 r).2.2.2.deriv hopen1) (x : ℂ) (hsub1 (hreal_mem x))).differentiableAt (hopen1.mem_nhds (hsub1 (hreal_mem x)))
    exact ⟨real_deriv_im_zero hd_y' (fun u => (hsymm.2.1 u r).2.1),
      real_deriv_im_zero hd_E' (fun u => (hsymm.2.1 u r).2.2.2.2.2)⟩
  -- (2) & (3) Continuity and Fourier inversion
  have hmode_ci : ∀ (l : ZMod 3) (F : ℂ → ZMod 3 → ℂ) (C' d' : ℝ), 0 ≤ C' → 0 ≤ d' →
      (∀ r, DifferentiableOn ℂ (fun t => F t r) (openStripS a (b₀ - 1))) →
      (∀ t ∈ stripS a b₀, ∀ r, ‖F t r‖ ≤ C' * (rhoS a t) ^ (-d') * tailL a t) →
      Continuous (fun x : ℝ => mode3 (F (x : ℂ)) l) ∧ Integrable (fun x : ℝ => mode3 (F (x : ℂ)) l) volume := by
    intro l F C' d' hC' hd' hdiff hbd
    have hmd : DifferentiableOn ℂ (fun t => mode3 (F t) l) (openStripS a (b₀ - 1)) := by
      unfold mode3
      exact (((((differentiableOn_const _).mul (hdiff 0)).add ((differentiableOn_const _).mul (hdiff 1))).add
        ((differentiableOn_const _).mul (hdiff 2))).div_const (3 : ℂ))
    have hmc : ContinuousOn (fun t => mode3 (F t) l) (stripS a b₀) := hmd.continuousOn.mono hsub1
    have hmb : ∀ t ∈ stripS a b₀, ‖mode3 (F t) l‖ ≤ C' * (rhoS a t) ^ (-d') * tailL a t := fun t ht =>
      ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
        ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC' (Real.rpow_nonneg (rhoS_pos ha0 (by linarith) hab ht).le _))
          (tailL_pos ha0.le t).le)).mpr fun r => hbd t ht r)
    exact ⟨hmc.comp_continuous Complex.continuous_ofReal hreal_mem,
      (strip_star_integrable_and_vanish ha0 (by linarith) hab hd' hC' hmc hmb).1⟩
  have hhat_cont : ∀ l : ZMod 3, Continuous (r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l)) ∧
      Continuous (r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l)) := fun l =>
    ⟨r01Hat_continuous_of_integrable (hmode_ci l (ySol' P a) C_p 1 hCp_nn zero_le_one
        (fun r => (hholo.1 r).2.1) (fun t ht r => (hprof t ht r).1)).2,
      r01Hat_continuous_of_integrable (hmode_ci l (defectE P a) C_d (5 / 3) (by linarith) (by norm_num)
        (fun r => (hholo.1 r).2.2.2) (fun t ht r => (hdef t ht r).2.2.1)).2⟩
  have hfour_inv : ∀ (l : ZMod 3) (x : ℝ),
      mode3 (ySol' P a (x : ℂ)) l = r01InvHat (fun ξ => r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) x ∧
      mode3 (ySol'' P a (x : ℂ)) l = r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) x ∧
      mode3 (defectE P a (x : ℂ)) l = r01InvHat (fun ξ => r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x ∧
      mode3 (defectE' P a (x : ℂ)) l = r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x ∧
      mode3 (defectE'' P a (x : ℂ)) l = r01InvHat (fun ξ => -((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x := by
    intro l
    have hy'_ci := hmode_ci l (ySol' P a) C_p 1 hCp_nn zero_le_one (fun r => (hholo.1 r).2.1) (fun t ht r => (hprof t ht r).1)
    have hE_ci := hmode_ci l (defectE P a) C_d (5 / 3) (by linarith) (by norm_num) (fun r => (hholo.1 r).2.2.2) (fun t ht r => (hdef t ht r).2.2.1)
    have hhY'_c := (hhat_cont l).1
    have hhE_c := (hhat_cont l).2
    have hC8_nn : 0 ≤ C_8 := by linarith
    have hhY'_bd : ∀ ξ : ℝ, ‖r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ‖ ≤
        (C_8 * Real.exp (b₀ * T'_r01)) * Real.exp (-η * |ξ|) := fun ξ => by
      simpa [η, mul_assoc] using (hF l ξ).2.2.2.2.2.2.2.2.2.1
    have hξhY'_bd : ∀ ξ : ℝ, ‖(ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ‖ ≤
        (T'_r01 * C_8 * Real.exp (b₀ * T'_r01)) * Real.exp (-η * |ξ|) := fun ξ => by
      by_cases hbig : T'_r01 ≤ |ξ|
      · rw [(hF l ξ).2.2.2.2.2.2.1 hbig, mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg T'_r01_pos.le hC8_nn) (Real.exp_pos _).le) (Real.exp_pos _).le
      · push Not at hbig
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |ξ| * ‖r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ‖
            ≤ T'_r01 * ((C_8 * Real.exp (b₀ * T'_r01)) * Real.exp (-η * |ξ|)) :=
              mul_le_mul hbig.le (hhY'_bd ξ) (norm_nonneg _) T'_r01_pos.le
          _ = _ := by ring
    have hhE_bd : ∀ ξ : ℝ, ‖r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ‖ ≤
        C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) := fun ξ =>
      (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) hC8_nn)
    have hξhE_bd : ∀ ξ : ℝ, ‖(ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ‖ ≤
        C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) := fun ξ => by
      by_cases h0 : ξ = 0
      · subst h0; simp; exact hC8_nn
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := (hF l ξ).2.2.2.2.2.2.2.2.2.2.2.2 h0
        calc |ξ| * ‖r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ‖
            ≤ |ξ| * (C_8 * Real.exp (-(η - b₀) * |ξ|) / |ξ|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)
          _ = C_8 * Real.exp (-(η - b₀) * |ξ|) := mul_div_cancel₀ _ (abs_ne_zero.mpr h0)
          _ ≤ C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])) hC8_nn
    have hξ2hE_bd : ∀ ξ : ℝ, ‖((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ‖ ≤
        C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) := fun ξ => by
      by_cases h0 : ξ = 0
      · subst h0; simp; exact hC8_nn
      · have hxe : |ξ| * Real.exp (-|ξ|) ≤ 1 := by
          rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp |ξ|])
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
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
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxe hC8_nn) (Real.exp_pos _).le
          _ = C_8 * Real.exp (-(η - (b₀ + 1)) * |ξ|) := by rw [mul_one]
    have hhY'_int : Integrable (r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l)) volume :=
      ((integrable_exp_neg_abs hη_pos).const_mul _).mono' hhY'_c.aestronglyMeasurable (Eventually.of_forall hhY'_bd)
    have hξhY'_int : Integrable (fun ξ : ℝ => (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) volume :=
      ((integrable_exp_neg_abs hη_pos).const_mul _).mono' (Complex.continuous_ofReal.mul hhY'_c).aestronglyMeasurable
        (Eventually.of_forall hξhY'_bd)
    have hhE_int : Integrable (r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l)) volume :=
      ((integrable_exp_neg_abs hα_pos).const_mul _).mono' hhE_c.aestronglyMeasurable (Eventually.of_forall hhE_bd)
    have hξhE_int : Integrable (fun ξ : ℝ => (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) volume :=
      ((integrable_exp_neg_abs hα_pos).const_mul _).mono' (Complex.continuous_ofReal.mul hhE_c).aestronglyMeasurable
        (Eventually.of_forall hξhE_bd)
    have hξ2hE_int : Integrable (fun ξ : ℝ => (ξ : ℂ) * (Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ)) volume :=
      ((integrable_exp_neg_abs hα_pos).const_mul _).mono'
        (Complex.continuous_ofReal.mul ((continuous_const.mul Complex.continuous_ofReal).mul hhE_c)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [show (ξ : ℂ) * (Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) =
            Complex.I * (((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) by ring,
            norm_mul, Complex.norm_I, one_mul]; exact hξ2hE_bd ξ)
    have hinv_y' : ∀ x : ℝ, mode3 (ySol' P a (x : ℂ)) l =
        r01InvHat (fun ξ => r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) x := fun x =>
      (r01InvHat_r01Hat_eq hy'_ci.1 hy'_ci.2 hhY'_int x).symm
    have hinv_E : ∀ x : ℝ, mode3 (defectE P a (x : ℂ)) l =
        r01InvHat (fun ξ => r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x := fun x =>
      (r01InvHat_r01Hat_eq hE_ci.1 hE_ci.2 hhE_int x).symm
    have hd_mode : ∀ (F F' : ℂ → ZMod 3 → ℂ), (∀ x : ℝ, ∀ r : ZMod 3, HasDerivAt (fun w => F w r) (F' (x : ℂ) r) (x : ℂ)) →
        ∀ x : ℝ, HasDerivAt (fun u : ℝ => mode3 (F (u : ℂ)) l) (mode3 (F' (x : ℂ)) l) x := fun F F' hF' x => by
      unfold mode3
      exact ((((((hF' x 0).comp_ofReal.const_mul _).add ((hF' x 1).comp_ofReal.const_mul _)).add
        ((hF' x 2).comp_ofReal.const_mul _)).div_const (3 : ℂ)))
    have hinv_y'' : ∀ x : ℝ, mode3 (ySol'' P a (x : ℂ)) l =
        r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) ξ) x := fun x => by
      have hd1 := hd_mode (ySol' P a) (ySol'' P a) (fun u r =>
        (((hholo.1 r).2.1 (u : ℂ) (hsub1 (hreal_mem u))).differentiableAt (hopen1.mem_nhds (hsub1 (hreal_mem u)))).hasDerivAt) x
      have hd2 := hasDerivAt_r01InvHat hhY'_int hξhY'_int x
      rw [show (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l) = r01InvHat (r01Hat (fun u : ℝ => mode3 (ySol' P a (u : ℂ)) l)) from
        funext hinv_y'] at hd1
      exact hd1.unique hd2
    have hinv_E' : ∀ x : ℝ, mode3 (defectE' P a (x : ℂ)) l =
        r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x := fun x => by
      have hd1 := hd_mode (defectE P a) (defectE' P a) (fun u r => (hholo.2.2.2.2 (u : ℂ) (hreal_mem u) r).2.2.1) x
      have hd2 := hasDerivAt_r01InvHat hhE_int hξhE_int x
      rw [show (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) = r01InvHat (r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l)) from
        funext hinv_E] at hd1
      exact hd1.unique hd2
    have hinv_E'' : ∀ x : ℝ, mode3 (defectE'' P a (x : ℂ)) l =
        r01InvHat (fun ξ => -((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) x := fun x => by
      have hd1 := hd_mode (defectE' P a) (defectE'' P a) (fun u r =>
        ((((hholo.1 r).2.2.2.deriv hopen1) (u : ℂ) (hsub1 (hreal_mem u))).differentiableAt (hopen1.mem_nhds (hsub1 (hreal_mem u)))).hasDerivAt) x
      have hd2 := hasDerivAt_r01InvHat (hξhE_int.const_mul Complex.I |>.congr (Eventually.of_forall fun ξ => by ring)) hξ2hE_int x
      rw [show (fun u : ℝ => mode3 (defectE' P a (u : ℂ)) l) =
        r01InvHat (fun ξ => Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ) from funext hinv_E'] at hd1
      rw [hd1.unique hd2]; unfold r01InvHat
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; congr 1
      calc Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ)
          = Complex.I ^ 2 * (ξ : ℂ) ^ 2 * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ := by ring
        _ = -((ξ : ℂ) ^ 2) * r01Hat (fun u : ℝ => mode3 (defectE P a (u : ℂ)) l) ξ := by rw [Complex.I_sq]; ring
    intro x; exact ⟨hinv_y' x, hinv_y'' x, hinv_E x, hinv_E' x, hinv_E'' x⟩
  -- (4) Parity & discrete operator identities on `ℤ`
  have hid4 : ∀ n : ℤ,
      Yseq eps heps a (-n) = -Yseq eps heps a n ∧
      Y'seq eps heps a (-n) = Y'seq eps heps a n ∧
      Y''seq eps heps a (-n) = -Y''seq eps heps a n ∧
      Eseq eps heps a (-n) = -Eseq eps heps a n ∧
      E'seq eps heps a (-n) = E'seq eps heps a n ∧
      E''seq eps heps a (-n) = -E''seq eps heps a n ∧
      Eseq eps heps a n = -K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) - Δseq (Yseq eps heps a) n ∧
      E'seq eps heps a n = -K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y'seq eps heps a n - Δseq (Y'seq eps heps a) n ∧
      E''seq eps heps a n = -K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y''seq eps heps a n +
        K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) * (Y'seq eps heps a n) ^ 2 - Δseq (Y''seq eps heps a) n := by
    have hpar_deriv : ∀ (F : ℂ → ZMod 3 → ℂ),
        (∀ r, DifferentiableOn ℂ (fun t => F t r) (openStripS a (b₀ - 1))) →
        (∀ t ∈ stripS a b₀, ∀ r, F (-t) (-r) = F t r) →
        ∀ (x : ℝ) (r : ZMod 3), deriv (fun w => F w (-r)) (-(x : ℂ)) = -deriv (fun w => F w r) (x : ℂ) := by
      intro F hdiff heven x r
      have hx_m : (x : ℂ) ∈ openStripS a (b₀ - 1) := hsub1 (hreal_mem x)
      have hmx_m : -(x : ℂ) ∈ openStripS a (b₀ - 1) := by
        rw [mem_openStripS, Complex.neg_im, abs_neg]; exact hx_m
      have hd1 : HasDerivAt (fun u : ℝ => F (-(u : ℂ)) (-r)) (-deriv (fun w => F w (-r)) (-(x : ℂ))) x := by
        have hd := ((hdiff (-r) _ hmx_m).differentiableAt (hopen1.mem_nhds hmx_m)).hasDerivAt
        have hc := hd.comp (x : ℂ) (hasDerivAt_neg (x : ℂ))
        exact (hc.congr_deriv (by ring)).comp_ofReal
      have hd2 : HasDerivAt (fun u : ℝ => F (u : ℂ) r) (deriv (fun w => F w r) (x : ℂ)) x :=
        ((hdiff r _ hx_m).differentiableAt (hopen1.mem_nhds hx_m)).hasDerivAt.comp_ofReal
      have hfun : (fun u : ℝ => F (-(u : ℂ)) (-r)) = fun u : ℝ => F (u : ℂ) r :=
        funext fun u => heven (u : ℂ) (hreal_mem u) r
      rw [hfun] at hd1
      have := hd1.unique hd2; linear_combination -this
    intro n
    have hmr : epsMod3 eps * ((-n : ℤ) : ZMod 3) = -(epsMod3 eps * (n : ZMod 3)) := by push_cast; ring
    have hsn := hsymm.1 (n : ℂ) (hreal_mem n) (epsMod3 eps * (n : ZMod 3))
    have hY_odd : Yseq eps heps a (-n) = -Yseq eps heps a n := by
      unfold Yseq; rw [hmr, Int.cast_neg, hsn.1, Complex.neg_re]
    have hY'_even : Y'seq eps heps a (-n) = Y'seq eps heps a n := by
      unfold Y'seq; rw [hmr, Int.cast_neg, hsn.2.1]
    have hY''_odd : Y''seq eps heps a (-n) = -Y''seq eps heps a n := by
      unfold Y''seq ySol''; rw [hmr, show ((-n : ℤ) : ℂ) = -((n : ℝ) : ℂ) by push_cast; rfl,
        hpar_deriv (ySol' P a) (fun r => (hholo.1 r).2.1) (fun t ht r => (hsymm.1 t ht r).2.1) (n : ℝ) _, Complex.neg_re]
      simp [P]
    have hE_odd : Eseq eps heps a (-n) = -Eseq eps heps a n := by
      unfold Eseq; rw [hmr, Int.cast_neg, hsn.2.2.2.2.1, Complex.neg_re]
    have hE'_even : E'seq eps heps a (-n) = E'seq eps heps a n := by
      unfold E'seq; rw [hmr, Int.cast_neg, hsn.2.2.2.2.2]
    have hE''_odd : E''seq eps heps a (-n) = -E''seq eps heps a n := by
      unfold E''seq defectE''; rw [hmr, show ((-n : ℤ) : ℂ) = -((n : ℝ) : ℂ) by push_cast; rfl,
        hpar_deriv (defectE' P a) (fun r => (hholo.1 r).2.2.2.deriv hopen1) (fun t ht r => (hsymm.1 t ht r).2.2.2.2.2) (n : ℝ) _, Complex.neg_re]
      simp [P]
    let r_n : ZMod 3 := epsMod3 eps * (n : ZMod 3)
    have hph_real : phase3 r_n (fStrip a (n : ℂ) + (uSol P a).1 (n : ℂ)) + vSol P a (uSol P a) (n : ℂ) r_n =
        ((((r_n.val : ℝ) * ω + Yseq eps heps a n : ℝ)) : ℂ) := by
      have him_y : (ySol P a (n : ℂ) r_n).im = 0 := by simpa using (hsymm.2.1 (n : ℝ) r_n).1
      have hy_re : ySol P a (n : ℂ) r_n = ((Yseq eps heps a n : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using him_y
      unfold ySol at hy_re
      unfold phase3 ω omega3
      rw [add_assoc, hy_re]; push_cast; ring
    have hsc := phase3_eps_mod_sin_cos heps n (Yseq eps heps a n)
    have hr_p : r_n + epsMod3 eps = epsMod3 eps * ((n + 1 : ℤ) : ZMod 3) := by dsimp [r_n]; push_cast; ring
    have hr_m : r_n - epsMod3 eps = epsMod3 eps * ((n - 1 : ℤ) : ZMod 3) := by dsimp [r_n]; push_cast; ring
    have hdiff_re : ∀ (F : ℂ → ZMod 3 → ℂ), (diffEps eps F (n : ℂ) r_n).re =
        Δseq (fun k : ℤ => (F (k : ℂ) (epsMod3 eps * (k : ZMod 3))).re) n := fun F => by
      unfold diffEps Δseq
      rw [hr_p, hr_m, show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; rfl,
        show (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) by push_cast; rfl]
      simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
      ring
    have hE_id : Eseq eps heps a n = -K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) - Δseq (Yseq eps heps a) n := by
      unfold Eseq defectE; rw [Complex.sub_re, hdiff_re (ySol P a), forceY_eq_neg_K_sin, hph_real]
      rw [show -((K : ℝ) : ℂ) * Complex.sin ((((r_n.val : ℝ) * ω + Yseq eps heps a n : ℝ)) : ℂ) =
        (((-K * Real.sin ((r_n.val : ℝ) * ω + Yseq eps heps a n) : ℝ)) : ℂ) by
        rw [← Complex.ofReal_sin]; push_cast; ring, Complex.ofReal_re, hsc.1]
      rfl
    have hE'_id : E'seq eps heps a n = -K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y'seq eps heps a n -
        Δseq (Y'seq eps heps a) n := by
      unfold E'seq
      rw [hsymm.2.2.1 (n : ℂ) (hreal_mem n) r_n, Complex.sub_re, hdiff_re (ySol' P a),
        hholo.2.2.2.1 (n : ℂ) (hsub1 (hreal_mem n)) r_n, hph_real]
      have hy'_re : ySol' P a (n : ℂ) r_n = (((Y'seq eps heps a n : ℝ)) : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using (hsymm.2.1 (n : ℝ) r_n).2.1
      rw [hy'_re, show -((K : ℝ) : ℂ) * Complex.cos ((((r_n.val : ℝ) * ω + Yseq eps heps a n : ℝ)) : ℂ) *
        ((Y'seq eps heps a n : ℝ) : ℂ) =
        (((-K * Real.cos ((r_n.val : ℝ) * ω + Yseq eps heps a n) * Y'seq eps heps a n : ℝ)) : ℂ) by
        rw [← Complex.ofReal_cos]; push_cast; ring, Complex.ofReal_re, hsc.2]
      rfl
    have hE''_id : E''seq eps heps a n = -K * Real.cos (eps * (n : ℝ) * ω + Yseq eps heps a n) * Y''seq eps heps a n +
        K * Real.sin (eps * (n : ℝ) * ω + Yseq eps heps a n) * (Y'seq eps heps a n) ^ 2 - Δseq (Y''seq eps heps a) n := by
      have hd_lhs : HasDerivAt (fun w : ℂ => defectE' P a w r_n) (defectE'' P a (n : ℂ) r_n) (n : ℂ) :=
        ((((hholo.1 r_n).2.2.2.deriv hopen1) (n : ℂ) (hsub1 (hreal_mem n))).differentiableAt (hopen1.mem_nhds (hsub1 (hreal_mem n)))).hasDerivAt
      have hd_y : HasDerivAt (fun w : ℂ => phase3 r_n (fStrip a w + (uSol P a).1 w) + vSol P a (uSol P a) w r_n)
          (ySol' P a (n : ℂ) r_n) (n : ℂ) := by
        have h := (hholo.2.2.2.2 (n : ℂ) (hreal_mem n) r_n).1
        have heq : (fun w : ℂ => phase3 r_n (fStrip a w + (uSol P a).1 w) + vSol P a (uSol P a) w r_n) =
            fun w => ((r_n.val : ℝ) * ω : ℂ) + ySol P a w r_n := funext fun w => by
          unfold phase3 ySol ω omega3; push_cast; ring
        rw [heq]; simpa using h.const_add ((r_n.val : ℝ) * ω : ℂ)
      have hd_y' : ∀ (t : ℂ) (r : ZMod 3), t ∈ openStripS a (b₀ - 1) →
          HasDerivAt (fun w : ℂ => ySol' P a w r) (ySol'' P a t r) t := fun t r ht =>
        (((hholo.1 r).2.1 t ht).differentiableAt (hopen1.mem_nhds ht)).hasDerivAt
      have hd_term1 : HasDerivAt (fun w : ℂ => -((K : ℝ) : ℂ) *
            Complex.cos (phase3 r_n (fStrip a w + (uSol P a).1 w) + vSol P a (uSol P a) w r_n) * ySol' P a w r_n)
          (-((K : ℝ) : ℂ) * Complex.cos (phase3 r_n (fStrip a (n : ℂ) + (uSol P a).1 (n : ℂ)) + vSol P a (uSol P a) (n : ℂ) r_n) *
              ySol'' P a (n : ℂ) r_n +
            ((K : ℝ) : ℂ) * Complex.sin (phase3 r_n (fStrip a (n : ℂ) + (uSol P a).1 (n : ℂ)) + vSol P a (uSol P a) (n : ℂ) r_n) *
              (ySol' P a (n : ℂ) r_n) ^ 2) (n : ℂ) := by
        have h1 := ((hd_y.ccos).const_mul (-((K : ℝ) : ℂ))).mul (hd_y' (n : ℂ) r_n (hsub1 (hreal_mem n)))
        exact h1.congr_deriv (by ring)
      have hd_diff : HasDerivAt (fun w : ℂ => diffEps eps (ySol' P a) w r_n)
          (diffEps eps (ySol'' P a) (n : ℂ) r_n) (n : ℂ) := by
        unfold diffEps
        have hm_p : (n : ℂ) + 1 ∈ openStripS a (b₀ - 1) := by
          have : (n : ℂ) + 1 = (((n + 1 : ℤ) : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact hsub1 (hreal_mem _)
        have hm_m : (n : ℂ) - 1 ∈ openStripS a (b₀ - 1) := by
          have : (n : ℂ) - 1 = (((n - 1 : ℤ) : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact hsub1 (hreal_mem _)
        have h1 := ((hd_y' ((n : ℂ) + 1) (r_n + epsMod3 eps) hm_p).comp
          (n : ℂ) ((hasDerivAt_id' (n : ℂ)).add_const 1)).congr_deriv (mul_one _)
        have h2 := (hd_y' (n : ℂ) r_n (hsub1 (hreal_mem n))).const_mul (2 : ℂ)
        have h3 := ((hd_y' ((n : ℂ) - 1) (r_n - epsMod3 eps) hm_m).comp
          (n : ℂ) ((hasDerivAt_id' (n : ℂ)).sub_const 1)).congr_deriv (mul_one _)
        exact (h1.sub h2).add h3
      have hev_eq : (fun w : ℂ => defectE' P a w r_n) =ᶠ[𝓝 (n : ℂ)]
          fun w => -((K : ℝ) : ℂ) * Complex.cos (phase3 r_n (fStrip a w + (uSol P a).1 w) + vSol P a (uSol P a) w r_n) *
            ySol' P a w r_n - diffEps eps (ySol' P a) w r_n := by
        filter_upwards [Metric.ball_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
        have hw_s : w ∈ stripS a b₀ := by
          have h1 : |w.im| ≤ 1 / 2 := by
            have := (Complex.abs_im_le_norm (w - (n : ℂ))).trans (mem_ball_iff_norm.mp hw).le
            simpa [Complex.sub_im] using this
          rw [mem_stripS]; linarith
        rw [hsymm.2.2.1 w hw_s r_n, hholo.2.2.2.1 w (hsub1 hw_s) r_n]
      have hE''_c := hd_lhs.unique ((hd_term1.sub hd_diff).congr_of_eventuallyEq hev_eq)
      unfold E''seq; rw [hE''_c, Complex.sub_re, Complex.add_re, hdiff_re (ySol'' P a), hph_real]
      have hy'_re : ySol' P a (n : ℂ) r_n = (((Y'seq eps heps a n : ℝ)) : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using (hsymm.2.1 (n : ℝ) r_n).2.1
      have hy''_re : ySol'' P a (n : ℂ) r_n = (((Y''seq eps heps a n : ℝ)) : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using (him2 (n : ℝ) r_n).1
      rw [hy'_re, hy''_re,
        show -((K : ℝ) : ℂ) * Complex.cos ((((r_n.val : ℝ) * ω + Yseq eps heps a n : ℝ)) : ℂ) *
          ((Y''seq eps heps a n : ℝ) : ℂ) =
          (((-K * Real.cos ((r_n.val : ℝ) * ω + Yseq eps heps a n) * Y''seq eps heps a n : ℝ)) : ℂ) by
          rw [← Complex.ofReal_cos]; push_cast; ring,
        show ((K : ℝ) : ℂ) * Complex.sin ((((r_n.val : ℝ) * ω + Yseq eps heps a n : ℝ)) : ℂ) *
          (((Y'seq eps heps a n : ℝ) : ℂ) ^ 2) =
          (((K * Real.sin ((r_n.val : ℝ) * ω + Yseq eps heps a n) * (Y'seq eps heps a n) ^ 2 : ℝ)) : ℂ) by
          rw [← Complex.ofReal_sin]; push_cast; ring,
        Complex.ofReal_re, Complex.ofReal_re, hsc.1, hsc.2]
      rfl
    exact ⟨hY_odd, hY'_even, hY''_odd, hE_odd, hE'_even, hE''_odd, hE_id, hE'_id, hE''_id⟩
  exact ⟨him2, hhat_cont, hfour_inv, hid4⟩

end R01
end Splitting
end SmallParameterStandardMap
