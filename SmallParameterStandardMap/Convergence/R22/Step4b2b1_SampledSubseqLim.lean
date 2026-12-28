module

public import SmallParameterStandardMap.Convergence.R22.Step4b2a_CanonicalSecantTransport
public import SmallParameterStandardMap.Convergence.R22.Step4a2b_OutwardLocalFormError

@[expose] public section

/-!
# R22 Step 4b2b1: Outward Subsequence Contraction & Local Form Limit (`R22` L123–140)

Helper lemmas extracted from `sampled_coeff_jet_full_convergence`:
1. `det2_eucComp_decomp_deriv`: algebraic derivative identity for `Ĉ = det2 (eucComp V_0) E_norm`.
2. `canon_vec_from_outward_contraction`: identifies any unit limit `e0` of an outward-contracting
   sequence with `α₀ • B (canonVecOrb C t_lim E_t k)`.
3. `outward_L_form_subseq_lim`: proves summability of `scheduleSecantTerm` and dominated
   convergence of the finite outward local form `L_form` along a constant-shift subsequence.
-/

namespace SmallParameterStandardMap.R22.Step4b

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step4a
open scoped BigOperators Topology Matrix Classical

noncomputable section

lemma hasDerivAt_eucComp {V : ℝ → ℝ × ℝ} {V' : ℝ × ℝ} {t : ℝ}
    (hV : HasDerivAt V V' t) (hV_ne : V t ≠ (0, 0)) :
    let ns := normSq2 (V t)
    let ns' := 2 * ((V t).1 * V'.1 + (V t).2 * V'.2)
    HasDerivAt (fun s => eucComp (V s))
      ((V'.2 * ns - (V t).2 * ns') / ns ^ 2, (-V'.1 * ns - (-(V t).1) * ns') / ns ^ 2) t := by
  intro ns ns'
  have hns_ne : ns ≠ 0 := fun h0 => hV_ne (by
    have : (V t).1 ^ 2 + (V t).2 ^ 2 = 0 := h0
    exact Prod.ext (by nlinarith [sq_nonneg (V t).1, sq_nonneg (V t).2])
      (by nlinarith [sq_nonneg (V t).1, sq_nonneg (V t).2]))
  have h1 : HasDerivAt (fun s => (V s).1) V'.1 t := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV
  have h2 : HasDerivAt (fun s => (V s).2) V'.2 t := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV
  have hns : HasDerivAt (fun s => normSq2 (V s)) ns' t := by
    have h := (h1.pow 2).add (h2.pow 2)
    have hfun : (fun s => normSq2 (V s)) = (fun s => (V s).1 ^ 2) + (fun s => (V s).2 ^ 2) := rfl
    rw [hfun]; convert h using 1; ring
  exact (h2.div hns hns_ne).prodMk (h1.neg.div hns hns_ne)

lemma matApp_smul_vec (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ) :
    matApp M (c • v) = c • matApp M v := by
  ext <;> simp [matApp] <;> ring

lemma tendsto_matApp {M : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {M₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {w : ℕ → ℝ × ℝ} {w₀ : ℝ × ℝ}
    (hM : ∀ a b, Tendsto (fun r => M r a b) atTop (𝓝 (M₀ a b))) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun r => matApp (M r) (w r)) atTop (𝓝 (matApp M₀ w₀)) :=
  (((hM 0 0).mul (continuous_fst.continuousAt.tendsto.comp hw)).add
    ((hM 0 1).mul (continuous_snd.continuousAt.tendsto.comp hw))).prodMk_nhds
  (((hM 1 0).mul (continuous_fst.continuousAt.tendsto.comp hw)).add
    ((hM 1 1).mul (continuous_snd.continuousAt.tendsto.comp hw)))

lemma tendsto_det2 {u v : ℕ → ℝ × ℝ} {u₀ v₀ : ℝ × ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun r => det2 (u r) (v r)) atTop (𝓝 (det2 u₀ v₀)) :=
  ((continuous_fst.continuousAt.tendsto.comp hu).mul (continuous_snd.continuousAt.tendsto.comp hv)).sub
    ((continuous_snd.continuousAt.tendsto.comp hu).mul (continuous_fst.continuousAt.tendsto.comp hv))

lemma abs_entry_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    |M a b| ≤ eucOpNorm M := by
  let eb : ℝ × ℝ := if b = 0 then (1, 0) else (0, 1)
  have heb : norm2 eb = 1 := by fin_cases b <;> simp [eb, norm2, normSq2]
  have hle := norm2_matApp_le_eucOpNorm M eb
  rw [heb, mul_one] at hle
  have hcomp : |M a b| ≤ norm2 (matApp M eb) := by
    rw [← Real.sqrt_sq_eq_abs]; unfold norm2 normSq2
    refine Real.sqrt_le_sqrt ?_
    fin_cases a <;> fin_cases b <;> simp [eb, matApp] <;>
      nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
  exact hcomp.trans hle

lemma normSq2_ne_zero_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ (0, 0)) : normSq2 v ≠ 0 := fun h0 =>
  hv (Prod.ext (by unfold normSq2 at h0; nlinarith [sq_nonneg v.1, sq_nonneg v.2])
    (by unfold normSq2 at h0; nlinarith [sq_nonneg v.1, sq_nonneg v.2]))

lemma det2_eucComp_decomp_deriv {M_tr : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {V_0 l_arg : ℝ → ℝ × ℝ} {l_arg' : ℝ × ℝ} {t : ℝ}
    (hV0d : DifferentiableAt ℝ V_0 t) (hMdet : (M_tr t).det = 1)
    (hMd : ∀ a b : Fin 2, DifferentiableAt ℝ (fun s => M_tr s a b) t)
    (hlarg : HasDerivAt l_arg l_arg' t)
    (hαne : det2 (matApp (M_tr t) (l_arg t)) (V_0 t) ≠ 0)
    (hV0ne : V_0 t ≠ (0, 0)) :
    let l_trans : ℝ → ℝ × ℝ := fun s => matApp (M_tr s) (l_arg s)
    let E_norm : ℝ → ℝ × ℝ := fun s => (det2 (l_trans s) (V_0 s))⁻¹ • l_trans s
    let C_hat : ℝ → ℝ := fun s => det2 (eucComp (V_0 s)) (E_norm s)
    let M' : Matrix (Fin 2) (Fin 2) ℝ := fun a b => deriv (fun s => M_tr s a b) t
    let v := V_0 t; let v' := deriv V_0 t; let ns := normSq2 v; let ns' := 2 * (v.1 * v'.1 + v.2 * v'.2)
    let D' : ℝ × ℝ := ((v'.2 * ns - v.2 * ns') / ns ^ 2, (-v'.1 * ns - (-v.1) * ns') / ns ^ 2)
    deriv C_hat t =
      (det2 (l_trans t) (V_0 t))⁻¹ ^ 2 *
        (det2 (l_arg t) l_arg' + det2 (l_trans t) (matApp M' (l_arg t))) -
      det2 (E_norm t) (D' + C_hat t • v') := by
  intro l_trans E_norm C_hat M' v v' ns ns' D'
  obtain ⟨hl_der, hl_det⟩ := det2_pushforward_deriv_step hMdet (fun a b => (hMd a b).hasDerivAt) hlarg
  have hα_der : HasDerivAt (fun s => det2 (l_trans s) (V_0 s)) _ t :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hl_der).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV0d.hasDerivAt)).sub
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hl_der).mul
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV0d.hasDerivAt))
  obtain ⟨hEn_der, hEn_det⟩ := det2_normalizer_deriv hl_der hα_der hαne
  have hD_der := hasDerivAt_eucComp hV0d.hasDerivAt hV0ne
  have hChat_der : HasDerivAt C_hat _ t :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hD_der).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hEn_der)).sub
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hD_der).mul
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hEn_der))
  have hDV_det : det2 (eucComp (V_0 t)) (V_0 t) = 1 := by
    have hns_ne := normSq2_ne_zero_of_ne_zero hV0ne
    unfold normSq2 at hns_ne; unfold det2 eucComp normSq2; field_simp [hns_ne]; ring
  have hE_decomp : ∀ᶠ s in 𝓝 t, E_norm s = eucComp (V_0 s) + C_hat s • V_0 s := by
    filter_upwards [hα_der.continuousAt.eventually (isOpen_ne.mem_nhds hαne),
      hV0d.continuousAt.eventually (isOpen_ne.mem_nhds hV0ne)] with s hαs hVs
    have hns_ne := normSq2_ne_zero_of_ne_zero hVs
    have hαs' : (l_trans s).1 * (V_0 s).2 - (l_trans s).2 * (V_0 s).1 ≠ 0 := hαs
    have hdetE : det2 (E_norm s) (V_0 s) = 1 := by
      dsimp only [E_norm]; unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hαs']
    dsimp only [C_hat]; unfold det2 at hdetE; unfold normSq2 at hns_ne; unfold det2 eucComp normSq2
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hns_ne]; linear_combination (V_0 s).2 * hdetE
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hns_ne]; linear_combination -(V_0 s).1 * hdetE
  obtain ⟨hE_der2, hc'_eq⟩ := coeff_deriv_eq_det2_sub hDV_det hD_der hV0d.hasDerivAt hChat_der
  have hder_eq := (hEn_der.congr_of_eventuallyEq (hE_decomp.mono fun _ h => h.symm)).unique hE_der2
  have hEt_eq : eucComp (V_0 t) + C_hat t • V_0 t = E_norm t := hE_decomp.self_of_nhds.symm
  rw [hChat_der.deriv, hc'_eq, ← hder_eq]; dsimp only; rw [hEt_eq]
  dsimp only [E_norm, l_trans, M', v, v', ns, ns', D'] at hEn_det hl_det ⊢
  rw [hEn_det, hl_det]

lemma outTransfer_subseq_lim
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z₀ E₀ Y₀ : ℝ × ℝ}
    (C : CanonicalStableCurve A d i₀.val z₀ E₀ Y₀ B.det)
    {t_lim : ℝ} {k : ℤ} {A_sub : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hstep : ∀ m : ℕ,
      let z_cur := scheduleTwoSidedOrb A d (i₀.val + k) (C.Γ k t_lim) (-(m : ℤ))
      let idx := (i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ)
      ∀ a b : Fin 2, Tendsto (fun r => A_sub r m a b) atTop
        (𝓝 ((B * invStepDerivMat A d idx z_cur * B⁻¹) a b))) :
    ∀ (m : ℕ) (w : ℕ → ℝ × ℝ) (w₀ : ℝ × ℝ), Tendsto w atTop (𝓝 w₀) →
      Tendsto (fun r => matApp (outTransfer (A_sub r) 0 m) (w r)) atTop
        (𝓝 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ w₀) m))) := by
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hBR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  have hB_inv_app : ∀ v, matApp B⁻¹ (matApp B v) = v := fun v => by rw [← matApp_mul, hBL, matApp_one]
  have hB_app_inv : ∀ v, matApp B (matApp B⁻¹ v) = v := fun v => by rw [← matApp_mul, hBR, matApp_one]
  have hT_lim : ∀ (m : ℕ) (v : ℝ × ℝ),
      Tendsto (fun r => matApp (outTransfer (A_sub r) 0 m) v) atTop
        (𝓝 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ v) m))) := by
    intro m; induction m with
    | zero =>
      intro v; simp only [outTransfer_self, matApp_one, scheduleVecPast]
      rw [hB_app_inv]; exact tendsto_const_nhds
    | succ m ih =>
      intro v
      have h1 := (tendsto_matApp (hstep m) (ih v)).congr fun r => by
        rw [← matApp_mul, ← outTransfer_succ _ (Nat.zero_le m)]
      have hlim_eq : matApp (B * invStepDerivMat A d ((i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ))
            (scheduleTwoSidedOrb A d (i₀.val + k) (C.Γ k t_lim) (-(m : ℤ))) * B⁻¹)
            (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ v) m)) =
          matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ v) (m + 1)) := by
        rw [matApp_mul, matApp_mul, hB_inv_app, invStepDerivMat_eq_inv_scheduleLiftDeriv]
        have hst : scheduleLiftInv A d ((i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ))
            (scheduleTwoSidedOrb A d ((i₀.val : ℤ) + k) (C.Γ k t_lim) (-(m : ℤ))) =
            scheduleTwoSidedOrb A d ((i₀.val : ℤ) + k) (C.Γ k t_lim) (-((m + 1 : ℕ) : ℤ)) := by cases m <;> rfl
        rw [hst, show ((i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ)) = (i₀.val : ℤ) + k + -((m + 1 : ℕ) : ℤ) by ring]; rfl
      rwa [hlim_eq] at h1
  intro m w w₀ hw
  have h1 := hT_lim m (1, 0); have h2 := hT_lim m (0, 1)
  let L_mat : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
    match a, b with
    | 0, 0 => (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ (1, 0)) m)).1
    | 0, 1 => (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ (0, 1)) m)).1
    | 1, 0 => (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ (1, 0)) m)).2
    | 1, 1 => (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ (0, 1)) m)).2
  have hTm : ∀ a b : Fin 2, Tendsto (fun r => outTransfer (A_sub r) 0 m a b) atTop (𝓝 (L_mat a b)) := by
    intro a b; fin_cases a <;> fin_cases b
    · exact (continuous_fst.continuousAt.tendsto.comp h1).congr fun r => by simp [matApp]
    · exact (continuous_fst.continuousAt.tendsto.comp h2).congr fun r => by simp [matApp]
    · exact (continuous_snd.continuousAt.tendsto.comp h1).congr fun r => by simp [matApp]
    · exact (continuous_snd.continuousAt.tendsto.comp h2).congr fun r => by simp [matApp]
  have hlim := tendsto_matApp hTm hw
  have hlin_past : ∀ (n : ℕ) (w₁ w₂ : ℝ × ℝ) (c₁ c₂ : ℝ),
      scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (c₁ • w₁ + c₂ • w₂) n =
        c₁ • scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) w₁ n +
        c₂ • scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) w₂ n := by
    intro n w₁ w₂ c₁ c₂; induction n with
    | zero => rfl
    | succ m' ihm => dsimp only [scheduleVecPast]; rw [ihm]; ext <;> simp [matApp] <;> ring
  have heq : matApp L_mat w₀ = matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ w₀) m) := by
    have hu : matApp B⁻¹ w₀ = w₀.1 • matApp B⁻¹ (1, 0) + w₀.2 • matApp B⁻¹ (0, 1) := by
      ext <;> simp [matApp] <;> ring
    rw [hu, hlin_past m]; ext <;> simp [matApp, L_mat] <;> ring
  rwa [heq] at hlim

lemma canon_vec_from_outward_contraction
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z₀ E₀ Y₀ : ℝ × ℝ}
    (C : CanonicalStableCurve A d i₀.val z₀ E₀ Y₀ B.det)
    {t_lim : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : B.det * det2 E_t (deriv (C.Γ 0) t_lim) = 1)
    (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t_lim)) E_t (deriv (C.Γ 0) t_lim) χ_t)
    {C_B : ℝ} (hCB0 : 0 < C_B) {k : ℤ} {e0 : ℝ × ℝ}
    (hα₀_ne : det2 e0 (matApp B (deriv (C.Γ k) t_lim)) ≠ 0)
    {N_sub : ℕ → ℕ} {e_sub : ℕ → ℝ × ℝ} {A_sub : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hN_top : Tendsto N_sub atTop atTop)
    (he_unit : ∀ᶠ r in atTop, norm2 (e_sub r) = 1)
    (hrec : ∀ᶠ r in atTop, ∀ m ≤ N_sub r,
      let E_m := matApp (outTransfer (A_sub r) 0 m) (e_sub r)
      let P_m := outRecMax (fun u => matApp (outTransfer (A_sub r) 0 u) (e_sub r)) m
      norm2 E_m ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * P_m) ∧
      (m : ℝ) ≤ C_B * (2 + P_m) ^ (4 / 3 : ℝ))
    (hEout_lim : ∀ m : ℕ,
      Tendsto (fun r => matApp (outTransfer (A_sub r) 0 m) (e_sub r)) atTop
        (𝓝 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m)))) :
    (det2 e0 (matApp B (deriv (C.Γ k) t_lim)))⁻¹ • e0 = matApp B (canonVecOrb C t_lim E_t k) := by
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hBR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  have hB_inv_app : ∀ v, matApp B⁻¹ (matApp B v) = v := fun v => by rw [← matApp_mul, hBL, matApp_one]
  have hB_app_inv : ∀ v, matApp B (matApp B⁻¹ v) = v := fun v => by rw [← matApp_mul, hBR, matApp_one]
  have hdetB : ∀ u w : ℝ × ℝ, det2 (matApp B u) (matApp B w) = B.det * det2 u w := fun u w => by
    unfold det2 matApp; simp [Matrix.det_fin_two]; ring
  set α₀ : ℝ := det2 e0 (matApp B (deriv (C.Γ k) t_lim))
  set E_cand : ℝ × ℝ := α₀⁻¹ • matApp B⁻¹ e0
  set E_k_rad : ℝ × ℝ := canonVecOrb C t_lim E_t k
  have hPm_lb : ∀ (P : ℝ) (m : ℕ), 0 ≤ P → (m : ℝ) ≤ C_B * (2 + P) ^ (4 / 3 : ℝ) →
      C_B ^ (-(3 / 4 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ) - 2 ≤ P := fun P m hP hm => by
    have hdiv : (m : ℝ) / C_B ≤ (2 + P) ^ (4 / 3 : ℝ) := (div_le_iff₀ hCB0).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul (by linarith : 0 ≤ 2 + P), show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one, div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg m) (by positivity),
      Real.inv_rpow hCB0.le, ← Real.rpow_neg hCB0.le] at hpow
    linarith
  have hbr_cand : det2 E_cand (deriv (C.Γ k) t_lim) = B.det⁻¹ := by
    have h1 : B.det * det2 E_cand (deriv (C.Γ k) t_lim) = 1 := by
      rw [← hdetB, show matApp B E_cand = α₀⁻¹ • e0 by dsimp [E_cand]; rw [matApp_smul_vec, hB_app_inv],
        show det2 (α₀⁻¹ • e0) (matApp B (deriv (C.Γ k) t_lim)) = α₀⁻¹ * α₀ by dsimp only [α₀]; unfold det2; simp; ring,
        inv_mul_cancel₀ hα₀_ne]
    rw [← one_mul (det2 E_cand _), ← inv_mul_cancel₀ hB, mul_assoc, h1, mul_one]
  have hbr_canon : det2 E_k_rad (deriv (C.Γ k) t_lim) = B.det⁻¹ := by
    have hstep : ∀ j : ℤ, det2 (canonVecOrb C t_lim E_t (j + 1)) (deriv (C.Γ (j + 1)) t_lim) =
        det2 (canonVecOrb C t_lim E_t j) (deriv (C.Γ j) t_lim) := fun j => by
      rw [canonVecOrb_step, canonCurve_deriv_step]
      have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∀ u w, det2 (matApp M u) (matApp M w) = M.det * det2 u w :=
        fun M u w => by unfold det2 matApp; simp [Matrix.det_fin_two]; ring
      rw [h1, show (scheduleLiftDeriv A d (i₀.val + j) (C.Γ j t_lim)).det = 1 by simp [scheduleLiftDeriv, Matrix.det_fin_two], one_mul]
    have hdet_const : ∀ j : ℤ, det2 (canonVecOrb C t_lim E_t j) (deriv (C.Γ j) t_lim) =
        det2 E_t (deriv (C.Γ 0) t_lim) := fun j => by
      induction j using Int.induction_on with
      | zero => simp [canonVecOrb, scheduleLiftDerivIter, matApp_one]
      | succ n ih => rw [hstep, ih]
      | pred n ih => rw [← hstep (-(n : ℤ) - 1), show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih]
    rw [hdet_const k, ← one_mul (det2 E_t _), ← inv_mul_cancel₀ hB, mul_assoc, hbr_t, mul_one]
  have hcand_zero : Tendsto (fun m : ℕ =>
      norm2 (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) E_cand m)) atTop (𝓝 0) := by
    have hbd_m : ∀ m : ℕ,
        norm2 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m)) ≤
          C_B * Real.exp (2 * (995 / 1000 : ℝ)) *
            Real.exp (-(995 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ)) := fun m => by
      refine le_of_tendsto ((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt.tendsto.comp
        (hEout_lim m)) ?_
      filter_upwards [he_unit, hrec, hN_top.eventually (eventually_ge_atTop m)] with r he1 hrc hNm
      set E_seq := fun u => matApp (outTransfer (A_sub r) 0 u) (e_sub r)
      have hE0 : norm2 (E_seq 0) = 1 := by simp [E_seq, outTransfer_self, matApp_one, he1]
      have hPlb := hPm_lb (outRecMax E_seq m) m (outRecMax_nonneg hE0 m) (hrc m hNm).2
      refine (hrc m hNm).1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCB0.le
    have h_lim0 : Tendsto (fun m : ℕ =>
        eucOpNorm B⁻¹ * |α₀⁻¹| * (C_B * Real.exp (2 * (995 / 1000 : ℝ)) *
          Real.exp (-(995 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ)))) atTop (𝓝 0) := by
      have hrpow : Tendsto (fun m : ℕ => (m : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have hneg : -((995 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ))) < 0 := by
        have : 0 < (995 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ)) := by positivity
        linarith
      have hexp0 : Tendsto (fun m : ℕ => Real.exp (-((995 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ))) * (m : ℝ) ^ (3 / 4 : ℝ)))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (hrpow.const_mul_atTop_of_neg hneg)
      exact (hexp0.const_mul (eucOpNorm B⁻¹ * |α₀⁻¹| * (C_B * Real.exp (2 * (995 / 1000 : ℝ))))).congr
        (fun m => by rw [neg_mul]; ring) |>.trans (by simp)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun m => ?_) h_lim0
    have hsm : scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) E_cand m =
        α₀⁻¹ • scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m := by
      induction m with
      | zero => rfl
      | succ m' ihm => dsimp only [scheduleVecPast]; rw [ihm, matApp_smul_vec]
    rw [hsm, norm2_smul]
    have h1 := norm2_matApp_le_eucOpNorm B⁻¹ (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m))
    rw [hB_inv_app] at h1
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hbd_m m) (eucOpNorm_nonneg B⁻¹))) (abs_nonneg α₀⁻¹)
    linarith
  have hcanon_zero : Tendsto (fun m : ℕ =>
      norm2 (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) E_k_rad m)) atTop (𝓝 0) := by
    have h0_zero : Tendsto (fun m : ℕ => norm2 (scheduleVecPast A d i₀.val (C.Γ 0 t_lim) E_t m)) atTop (𝓝 0) := by
      have hle_exp : ∀ᶠ m : ℕ in atTop,
          norm2 (scheduleVecPast A d i₀.val (C.Γ 0 t_lim) E_t m) ≤ Real.exp (-(χ_t / 2) * (m : ℝ)) := by
        filter_upwards [hreg_t.2.2.2.2.1.eventually (Iio_mem_nhds (show -χ_t < -(χ_t / 2) by linarith [hreg_t.1])),
          eventually_gt_atTop 0] with m hlt hmpos
        rw [(scheduleVecPast_eq_cocycleInv A d i₀ (C.Γ 0 t_lim) E_t m).2.2]
        have hlog_le := (div_le_iff₀ (Nat.cast_pos.mpr hmpos)).mp hlt.le
        by_cases hpos : 0 < norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
            (i₀, radianLiftProj (C.Γ 0 t_lim)) m) E_t)
        · exact (Real.log_le_iff_le_exp hpos).mp hlog_le
        · exact (le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)).trans_le (Real.exp_pos _).le
      exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hle_exp
        (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith [hreg_t.1])))
    have hshift_past : ∀ (j : ℤ) (m : ℕ),
        scheduleVecPast A d (i₀.val + (j + 1)) (C.Γ (j + 1) t_lim) (canonVecOrb C t_lim E_t (j + 1)) (m + 1) =
          scheduleVecPast A d (i₀.val + j) (C.Γ j t_lim) (canonVecOrb C t_lim E_t j) m := by
      intro j m
      have hM0L : (scheduleLiftDeriv A d (i₀.val + j) (C.Γ j t_lim))⁻¹ *
          scheduleLiftDeriv A d (i₀.val + j) (C.Γ j t_lim) = 1 :=
        Matrix.nonsing_inv_mul _ (by simp [scheduleLiftDeriv, Matrix.det_fin_two])
      rw [show i₀.val + (j + 1) = (i₀.val + j) + 1 by ring, C.transport j t_lim, canonVecOrb_step]
      induction m with
      | zero =>
        dsimp only [scheduleVecPast]
        have h1 : (i₀.val + j) + 1 + -((1 : ℕ) : ℤ) = i₀.val + j := by omega
        have h2 : scheduleTwoSidedOrb A d ((i₀.val + j) + 1) (scheduleLift A d (i₀.val + j) (C.Γ j t_lim)) (-((1 : ℕ) : ℤ)) =
            C.Γ j t_lim := by
          simpa [scheduleTwoSidedOrb, scheduleLiftIter] using scheduleTwoSidedOrb_shift_one A d (i₀.val + j) (C.Γ j t_lim) (-1)
        rw [h1, h2, ← matApp_mul, hM0L, matApp_one]
      | succ m ih =>
        change matApp _ (scheduleVecPast _ _ _ _ _ (m + 1)) = matApp _ (scheduleVecPast _ _ _ _ _ m)
        have h1 : (i₀.val + j) + 1 + -((m + 2 : ℕ) : ℤ) = (i₀.val + j) + -((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have h2 : scheduleTwoSidedOrb A d ((i₀.val + j) + 1) (scheduleLift A d (i₀.val + j) (C.Γ j t_lim)) (-((m + 2 : ℕ) : ℤ)) =
            scheduleTwoSidedOrb A d (i₀.val + j) (C.Γ j t_lim) (-((m + 1 : ℕ) : ℤ)) := by
          have h := scheduleTwoSidedOrb_shift_one A d (i₀.val + j) (C.Γ j t_lim) (-((m + 2 : ℕ) : ℤ))
          rwa [show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at h
        rw [h1, h2, ih]
    have hshift_all : ∀ j : ℤ,
        Tendsto (fun m : ℕ => norm2 (scheduleVecPast A d (i₀.val + j) (C.Γ j t_lim) (canonVecOrb C t_lim E_t j) m))
          atTop (𝓝 0) := fun j => by
      induction j using Int.induction_on with
      | zero => simpa [canonVecOrb, scheduleLiftDerivIter, matApp_one] using h0_zero
      | succ n ih => rw [← tendsto_add_atTop_iff_nat 1]; exact ih.congr fun m => by rw [hshift_past (n : ℤ) m]
      | pred n ih =>
        exact (ih.comp (tendsto_add_atTop_nat 1)).congr fun m => by
          have hs := hshift_past (-(n : ℤ) - 1) m
          rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hs; exact congrArg norm2 hs
    exact hshift_all k
  have huniq := unique_contracting_unit_bracket_vector (A := A) (d := d) (i₀ := i₀.val + k)
    (z₀ := C.Γ k t_lim) (y := deriv (C.Γ k) t_lim) (E₁ := E_cand) (E₂ := E_k_rad)
    (by rw [hbr_cand]; exact inv_ne_zero hB) (by rw [hbr_cand, hbr_canon])
    (by simpa using hcand_zero.mul hcanon_zero)
  rw [← huniq]; dsimp only [E_cand]; rw [matApp_smul_vec, hB_app_inv]

lemma outward_L_form_subseq_lim
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z₀ E₀ Y₀ : ℝ × ℝ}
    (C : CanonicalStableCurve A d i₀.val z₀ E₀ Y₀ B.det)
    {t_lim : ℝ} {E_t : ℝ × ℝ} {k : ℤ} {e0 : ℝ × ℝ} {α₀ : ℝ} (hα₀_ne : α₀ ≠ 0)
    (he0_eq_canon : α₀⁻¹ • e0 = matApp B (canonVecOrb C t_lim E_t k))
    {C_B : ℝ} {maj : ℕ → ℝ} (hmaj_sum : Summable maj) (hmaj_nn : ∀ m, 0 ≤ maj m)
    {N_sub : ℕ → ℕ} {e_sub : ℕ → ℝ × ℝ}
    {A_sub : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {DA_sub : ℕ → ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hN_top : Tendsto N_sub atTop atTop)
    (hDA_bd : ∀ᶠ r in atTop, ∀ m < N_sub r, ∀ v : ℝ × ℝ,
      eucOpNorm (DA_sub r m v) ≤ C_B * (2 + (m : ℝ)) ^ C_B * norm2 v)
    (hterm_dom : ∀ᶠ r in atTop, ∀ m < N_sub r, ∀ v : ℝ × ℝ,
      |det2 (matApp (outTransfer (A_sub r) 0 (m + 1)) (e_sub r))
        (matApp (DA_sub r m (matApp (outTransfer (A_sub r) 0 m) v))
          (matApp (outTransfer (A_sub r) 0 m) (e_sub r)))| ≤ maj m * norm2 v)
    (hTv_lim : ∀ (m : ℕ) (w : ℕ → ℝ × ℝ) (w₀ : ℝ × ℝ), Tendsto w atTop (𝓝 w₀) →
      Tendsto (fun r => matApp (outTransfer (A_sub r) 0 m) (w r)) atTop
        (𝓝 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ w₀) m))))
    (hEout_lim : ∀ m : ℕ,
      Tendsto (fun r => matApp (outTransfer (A_sub r) 0 m) (e_sub r)) atTop
        (𝓝 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m))))
    (hDA_step_lim : ∀ m : ℕ,
      let z_cur := scheduleTwoSidedOrb A d (i₀.val + k) (C.Γ k t_lim) (-(m : ℤ))
      let idx := (i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ)
      ∀ v : ℝ × ℝ, ∀ a b : Fin 2, Tendsto (fun r => DA_sub r m v a b) atTop
        (𝓝 ((B * invStepDerivMatD A d idx z_cur (matApp B⁻¹ v) * B⁻¹) a b)))
    {v_seq : ℕ → ℝ × ℝ} {v_lim : ℝ × ℝ} (hv_lim : Tendsto v_seq atTop (𝓝 v_lim)) :
    Summable (scheduleSecantTerm A d (i₀.val + k) (C.Γ k t_lim)
        (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0) ∧
    Tendsto (fun r =>
      -∑ m ∈ Finset.range (N_sub r),
        det2 (matApp (outTransfer (A_sub r) 0 (m + 1)) (e_sub r))
          (matApp (DA_sub r m (matApp (outTransfer (A_sub r) 0 m) (v_seq r)))
            (matApp (outTransfer (A_sub r) 0 m) (e_sub r)))) atTop
      (𝓝 (α₀ ^ 2 * (B.det * scheduleSignedSecant A d (i₀.val + k) (C.Γ k t_lim)
        (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0))) := by
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hB_inv_app : ∀ v, matApp B⁻¹ (matApp B v) = v := fun v => by rw [← matApp_mul, hBL, matApp_one]
  have hv_bd : ∀ᶠ r in atTop, norm2 (v_seq r) ≤ norm2 v_lim + 1 := by
    filter_upwards [(Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt.tendsto.comp
      hv_lim |>.eventually (Iio_mem_nhds (lt_add_one (norm2 v_lim)))] with r hr; exact hr.le
  have hpt : ∀ m : ℕ, Tendsto (fun r =>
      -det2 (matApp (outTransfer (A_sub r) 0 (m + 1)) (e_sub r))
        (matApp (DA_sub r m (matApp (outTransfer (A_sub r) 0 m) (v_seq r)))
          (matApp (outTransfer (A_sub r) 0 m) (e_sub r)))) atTop
      (𝓝 (α₀ ^ 2 * (B.det * scheduleSecantTerm A d (i₀.val + k) (C.Γ k t_lim)
        (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0 m))) := by
    intro m
    set z_cur := scheduleTwoSidedOrb A d (i₀.val + k) (C.Γ k t_lim) (-(m : ℤ))
    set idx : ℤ := (i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ)
    set e_cur_rad := scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m
    set v_cur_rad := scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ v_lim) m
    have hTv := hTv_lim m v_seq v_lim hv_lim
    have hDA_lim : ∀ a b : Fin 2,
        Tendsto (fun r => DA_sub r m (matApp (outTransfer (A_sub r) 0 m) (v_seq r)) a b) atTop
          (𝓝 ((B * invStepDerivMatD A d idx z_cur v_cur_rad * B⁻¹) a b)) := by
      intro a b
      have h0 := hDA_step_lim m (matApp B v_cur_rad) a b; rw [hB_inv_app] at h0
      have hdiff0 : Tendsto (fun r => DA_sub r m (matApp (outTransfer (A_sub r) 0 m) (v_seq r) - matApp B v_cur_rad) a b)
          atTop (𝓝 0) := by
        have hnorm0 : Tendsto (fun r => norm2 (matApp (outTransfer (A_sub r) 0 m) (v_seq r) - matApp B v_cur_rad))
            atTop (𝓝 0) := by
          have hsub := hTv.sub (tendsto_const_nhds (x := matApp B v_cur_rad)); rw [sub_self] at hsub
          have h1 := ((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt.tendsto.comp hsub)
          have h2 : (((fun x : ℝ => Real.sqrt x) ∘ (Prod.fst ^ 2 + Prod.snd ^ 2)) (0 : ℝ × ℝ)) = 0 := by simp
          rw [h2] at h1
          exact h1.congr fun _ => rfl
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hnorm0.const_mul (C_B * (2 + (m : ℝ)) ^ C_B))
        filter_upwards [hDA_bd, hN_top.eventually (eventually_gt_atTop m)] with r hda hm
        rw [Real.norm_eq_abs]; exact (abs_entry_le_eucOpNorm _ a b).trans (hda m hm _)
      have hadd := h0.add hdiff0; rw [add_zero] at hadd
      exact hadd.congr fun r => by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b)
          (map_sub (DA_sub r m) (matApp (outTransfer (A_sub r) 0 m) (v_seq r)) (matApp B v_cur_rad))
        simp only [Matrix.sub_apply] at this; linarith
    have hdet_lim := (tendsto_det2 (hEout_lim (m + 1)) (tendsto_matApp hDA_lim (hEout_lim m))).neg
    have hlim_eq : -det2 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) (m + 1)))
          (matApp (B * invStepDerivMatD A d idx z_cur v_cur_rad * B⁻¹) (matApp B e_cur_rad)) =
        α₀ ^ 2 * (B.det * scheduleSecantTerm A d (i₀.val + k) (C.Γ k t_lim)
          (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0 m) := by
      have hstep_z : scheduleLiftInv A d idx z_cur =
          scheduleTwoSidedOrb A d (i₀.val + k) (C.Γ k t_lim) (-((m + 1 : ℕ) : ℤ)) := by cases m <;> rfl
      have hidx_eq : idx = (i₀.val : ℤ) + k + -((m + 1 : ℕ) : ℤ) := by dsimp [idx]; ring
      have hnext_e : matApp (invStepDerivMat A d idx z_cur) e_cur_rad =
          scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) (m + 1) := by
        rw [invStepDerivMat_eq_inv_scheduleLiftDeriv, hstep_z, hidx_eq]; rfl
      have hnext_v : matApp (invStepDerivMat A d idx z_cur) v_cur_rad =
          scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ v_lim) (m + 1) := by
        rw [invStepDerivMat_eq_inv_scheduleLiftDeriv, hstep_z, hidx_eq]; rfl
      rw [← hnext_e, neg_det2_conj_invStepDerivMatD_eq hB A d idx z_cur e_cur_rad v_cur_rad,
        hnext_e, hnext_v, hstep_z, hidx_eq]
      have he_sc : matApp B⁻¹ e0 = α₀ • canonVecOrb C t_lim E_t k := by
        have h1 := congrArg (matApp B⁻¹) he0_eq_canon
        rw [hB_inv_app, matApp_smul_vec] at h1
        rw [← h1, smul_smul, mul_inv_cancel₀ hα₀_ne, one_smul]
      have hpast_sc : ∀ u : ℕ, scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) u =
          α₀ • scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (canonVecOrb C t_lim E_t k) u := fun u => by
        rw [he_sc]; induction u with
        | zero => rfl
        | succ u ih => dsimp only [scheduleVecPast]; rw [ih, matApp_smul_vec]
      dsimp only [e_cur_rad, scheduleSecantTerm]
      rw [hpast_sc m, hpast_sc (m + 1), scheduleVarPast_zero_eq_vecPast]
      unfold det2 scheduleLiftDeriv2
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, zero_mul, add_zero]
      ring
    rwa [hlim_eq] at hdet_lim
  have hdom_all : ∀ᶠ r in atTop, ∀ m < N_sub r,
      |-det2 (matApp (outTransfer (A_sub r) 0 (m + 1)) (e_sub r))
        (matApp (DA_sub r m (matApp (outTransfer (A_sub r) 0 m) (v_seq r)))
          (matApp (outTransfer (A_sub r) 0 m) (e_sub r)))| ≤
      (norm2 v_lim + 1) * maj m := by
    filter_upwards [hterm_dom, hv_bd] with r hd hv m hm
    rw [abs_neg]
    exact (hd m hm (v_seq r)).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hv (hmaj_nn m))
  obtain ⟨hsum_sc, hlim_sc⟩ := tendsto_range_sum_of_dominated hN_top
    (hmaj_sum.mul_left (norm2 v_lim + 1)) hdom_all hpt
  have hsum_raw : Summable (scheduleSecantTerm A d (i₀.val + k) (C.Γ k t_lim)
      (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0) :=
    (hsum_sc.mul_left (α₀ ^ 2 * B.det)⁻¹).congr fun m => by field_simp [hα₀_ne, hB]
  refine ⟨hsum_raw, ?_⟩
  have htsum_eq : ∑' m : ℕ, α₀ ^ 2 * (B.det * scheduleSecantTerm A d (i₀.val + k) (C.Γ k t_lim)
      (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0 m) =
      α₀ ^ 2 * (B.det * scheduleSignedSecant A d (i₀.val + k) (C.Γ k t_lim)
        (canonVecOrb C t_lim E_t k) (matApp B⁻¹ v_lim) 0) := by
    unfold scheduleSignedSecant; rw [tsum_mul_left, tsum_mul_left]
  rw [← htsum_eq]
  exact hlim_sc.congr fun r => by rw [Finset.sum_neg_distrib]

end

end SmallParameterStandardMap.R22.Step4b
