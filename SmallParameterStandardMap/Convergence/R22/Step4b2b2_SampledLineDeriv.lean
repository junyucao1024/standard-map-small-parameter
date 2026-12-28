module

public import SmallParameterStandardMap.Convergence.R22.Step4b2b1_SampledSubseqLim
public import SmallParameterStandardMap.Convergence.R22.Step3a2b2_ShearFullConvergence
public import SmallParameterStandardMap.Convergence.R22.Step0a_FramesAndSecant

@[expose] public section

/-!
# R22 Step 4b2b2: Full-Sequence Sampled Line Derivative & Profile Jet Convergence (`R22` L123–140)

Completes `R22` L123–140 using `Step4b2b1_SampledSubseqLim`, `Step3a2b2_ShearFullConvergence`, and
`Step0a_FramesAndSecant`:
1. `sampled_coeff_jet_full_convergence`: pigeonholes bounded exterior shifts `|k_n| ≤ K_shift` and
   unit circle starts `e_start`, invokes `canon_vec_from_outward_contraction` and
   `outward_L_form_subseq_lim`, transports from `k` to `0` via `canonPhysTransferToZero_secant`,
   and deduces full-sequence convergence of `Ĉ_n(t_n)` and `deriv (Ĉ_n) (t_n)`.
2. `sampled_profile_jet_convergence`: combines `sampled_coeff_jet_full_convergence` with
   `Step3a2b2` shear convergence and `Step0a.borelProfile_and_dirDeriv_eq_of_regular`.
-/

namespace SmallParameterStandardMap.R22.Step4b

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma tendsto_of_subseq_unique {α : Type*} [MetricSpace α] {x : ℕ → α} {L : α}
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => x (ψ (φ n))) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  let ψ : ℕ → ℕ := Nat.rec (hbad 0).choose fun _ prev => (hbad (prev + 1)).choose
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m => by
    have h1 : ψ m + 1 ≤ ψ (m + 1) := (hbad (ψ m + 1)).choose_spec.1; omega
  have hψ_bad : ∀ m, ε ≤ dist (x (ψ m)) L := fun m => by
    cases m with
    | zero => exact (hbad 0).choose_spec.2
    | succ m => exact (hbad (ψ m + 1)).choose_spec.2
  obtain ⟨φ, _, hconv⟩ := hsub ψ hψ
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hconv ε hε
  exact absurd (hm m le_rfl) (not_lt_of_ge (hψ_bad (φ m)))

/-- **Sampled line derivative full convergence (`R22` L123–140):**
Proves summability of `scheduleSecantTerm` at `t_lim` and full-sequence convergence of both
`Ĉ_n(t_n)` and `deriv (Ĉ_n) (t_n)` to the canonical `c(t_lim)` and
`B.det * scheduleSignedSecant ... 0 - B.det * det2 E_t (D₀' + c(t_lim) • y₀')`. -/
theorem sampled_coeff_jet_full_convergence
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z₀ E₀ Y₀ : ℝ × ℝ}
    (C : CanonicalStableCurve A d i₀.val z₀ E₀ Y₀ B.det)
    {t_lim : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : B.det * det2 E_t (deriv (C.Γ 0) t_lim) = 1)
    (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t_lim)) E_t (deriv (C.Γ 0) t_lim) χ_t)
    {K_shift : ℕ} {C_B c_det : ℝ} (hCB : 1 ≤ C_B) (hcdet : 0 < c_det)
    {k_n : ℕ → ℤ} {N_n : ℕ → ℕ} {t_n : ℕ → ℝ}
    (hk_bd : ∀ᶠ n in atTop, |k_n n| ≤ (K_shift : ℤ))
    (hN_top : Tendsto N_n atTop atTop)
    {e_start : ℕ → ℝ × ℝ} {A_out : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {DA_out : ℕ → ℕ → (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (he_unit : ∀ᶠ n in atTop, norm2 (e_start n) = 1)
    (hrec : ∀ᶠ n in atTop, ∀ m ≤ N_n n,
      let E_m := matApp (outTransfer (A_out n) 0 m) (e_start n)
      let P_m := outRecMax (fun u => matApp (outTransfer (A_out n) 0 u) (e_start n)) m
      norm2 E_m ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * P_m) ∧
      eucOpNorm (outTransfer (A_out n) 0 m) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * P_m) ∧
      (m : ℝ) ≤ C_B * (2 + P_m) ^ (4 / 3 : ℝ))
    (hDA_bd : ∀ᶠ n in atTop, ∀ m < N_n n, ∀ v : ℝ × ℝ,
      eucOpNorm (DA_out n m v) ≤ C_B * (2 + (m : ℝ)) ^ C_B * norm2 v)
    {V_0 V_k : ℕ → ℝ → ℝ × ℝ} {M_tr : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {ζ_k : ℕ → ℝ → ℝ × ℝ}
    (hV0_diff : ∀ᶠ n in atTop, DifferentiableAt ℝ (V_0 n) (t_n n))
    (hM_det : ∀ᶠ n in atTop, (M_tr n (t_n n)).det = 1)
    (hM_diff : ∀ᶠ n in atTop, ∀ a b : Fin 2, DifferentiableAt ℝ (fun s => M_tr n s a b) (t_n n))
    (hζ_diff : ∀ᶠ n in atTop, HasDerivAt (ζ_k n) (V_k n (t_n n)) (t_n n))
    (hζ_zero : Tendsto (fun n => ζ_k n (t_n n)) atTop (𝓝 (0, 0)))
    (hdet_lb : ∀ᶠ n in atTop, c_det ≤ |det2 (e_start n) (V_k n (t_n n))|)
    (hV0_lim : Tendsto (fun n => V_0 n (t_n n)) atTop (𝓝 (matApp B (deriv (C.Γ 0) t_lim))))
    (hV0'_lim : Tendsto (fun n => deriv (V_0 n) (t_n n)) atTop (𝓝 (matApp B (deriv (deriv (C.Γ 0)) t_lim))))
    (hshift_conv : ∀ (k : ℤ) (σ : ℕ → ℕ), StrictMono σ → (∀ n, k_n (σ n) = k) →
      Tendsto (fun n => V_k (σ n) (t_n (σ n))) atTop (𝓝 (matApp B (deriv (C.Γ k) t_lim))) ∧
      (∀ m : ℕ,
        let z_cur := scheduleTwoSidedOrb A d (i₀.val + k) (C.Γ k t_lim) (-(m : ℤ))
        let idx := (i₀.val : ℤ) + k - ((m + 1 : ℕ) : ℤ)
        (∀ a b : Fin 2, Tendsto (fun n => A_out (σ n) m a b) atTop
          (𝓝 ((B * invStepDerivMat A d idx z_cur * B⁻¹) a b))) ∧
        (∀ v : ℝ × ℝ, ∀ a b : Fin 2, Tendsto (fun n => DA_out (σ n) m v a b) atTop
          (𝓝 ((B * invStepDerivMatD A d idx z_cur (matApp B⁻¹ v) * B⁻¹) a b)))) ∧
      (∀ a b : Fin 2,
        Tendsto (fun n => M_tr (σ n) (t_n (σ n)) a b) atTop
          (𝓝 (canonPhysTransferToZero B C k t_lim a b)) ∧
        Tendsto (fun n => deriv (fun s => M_tr (σ n) s a b) (t_n (σ n))) atTop
          (𝓝 (deriv (fun s => canonPhysTransferToZero B C k s a b) t_lim)))) :
    let L_form : ℕ → ℝ × ℝ → ℝ := fun n v =>
      -∑ m ∈ Finset.range (N_n n),
        det2 (matApp (outTransfer (A_out n) 0 (m + 1)) (e_start n))
          (matApp (DA_out n m (matApp (outTransfer (A_out n) 0 m) v))
            (matApp (outTransfer (A_out n) 0 m) (e_start n)))
    let l_trans : ℕ → ℝ → ℝ × ℝ := fun n s =>
      matApp (M_tr n s) (e_start n + L_form n (ζ_k n s) • rot90 (e_start n))
    let E_norm : ℕ → ℝ → ℝ × ℝ := fun n s =>
      (det2 (l_trans n s) (V_0 n s))⁻¹ • l_trans n s
    let C_hat : ℕ → ℝ → ℝ := fun n s => det2 (eucComp (V_0 n s)) (E_norm n s)
    let c_lim : ℝ := B.det * det2 (curveCompSeq B C 0 t_lim) E_t
    Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0) ∧
    Tendsto (fun n => C_hat n (t_n n)) atTop (𝓝 c_lim) ∧
    Tendsto (fun n => deriv (C_hat n) (t_n n)) atTop
      (𝓝 (B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0 -
        B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim + c_lim • deriv (deriv (C.Γ 0)) t_lim))) := by
  intro L_form l_trans E_norm C_hat c_lim
  have hCB0 : 0 < C_B := by linarith
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hBR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  have hB_inv_app : ∀ v, matApp B⁻¹ (matApp B v) = v := fun v => by rw [← matApp_mul, hBL, matApp_one]
  have hB_app_inv : ∀ v, matApp B (matApp B⁻¹ v) = v := fun v => by rw [← matApp_mul, hBR, matApp_one]
  have hdetB : ∀ u w : ℝ × ℝ, det2 (matApp B u) (matApp B w) = B.det * det2 u w := fun u w => by
    unfold det2 matApp; simp [Matrix.det_fin_two]; ring
  have hV0_lim_ne : matApp B (deriv (C.Γ 0) t_lim) ≠ (0, 0) := fun h0 => by
    have h1 := hdetB E_t (deriv (C.Γ 0) t_lim); rw [h0, hbr_t] at h1; simp [det2] at h1
  have hPm_lb : ∀ (P : ℝ) (m : ℕ), 0 ≤ P → (m : ℝ) ≤ C_B * (2 + P) ^ (4 / 3 : ℝ) →
      C_B ^ (-(3 / 4 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ) - 2 ≤ P := fun P m hP hm => by
    have hdiv : (m : ℝ) / C_B ≤ (2 + P) ^ (4 / 3 : ℝ) := (div_le_iff₀ hCB0).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul (by linarith : 0 ≤ 2 + P), show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one, div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg m) (by positivity),
      Real.inv_rpow hCB0.le, ← Real.rpow_neg hCB0.le] at hpow
    linarith
  let c_str : ℝ := (985 / 1000 : ℝ) * C_B ^ (-(3 / 4 : ℝ))
  have hc_str_pos : 0 < c_str := by dsimp [c_str]; positivity
  let C_maj : ℝ := C_B ^ 4 * Real.exp 2
  let maj : ℕ → ℝ := fun m => C_maj * (2 + (m : ℝ)) ^ C_B * Real.exp (-c_str * (m : ℝ) ^ (3 / 4 : ℝ))
  have hmaj_sum : Summable maj :=
    ((summable_poly_stretched_exp (C_u := C_B) hc_str_pos).mul_left C_maj).congr fun m => by dsimp [maj]; ring
  have hmaj_nn : ∀ m, 0 ≤ maj m := fun m => by dsimp [maj, C_maj]; positivity
  have hterm_dom : ∀ᶠ n in atTop, ∀ m < N_n n, ∀ v : ℝ × ℝ,
      |det2 (matApp (outTransfer (A_out n) 0 (m + 1)) (e_start n))
        (matApp (DA_out n m (matApp (outTransfer (A_out n) 0 m) v))
          (matApp (outTransfer (A_out n) 0 m) (e_start n)))| ≤ maj m * norm2 v := by
    filter_upwards [he_unit, hrec, hDA_bd] with n he1 hrc hda m hm v
    set E_seq := fun u => matApp (outTransfer (A_out n) 0 u) (e_start n)
    have hE0 : norm2 (E_seq 0) = 1 := by simp [E_seq, outTransfer_self, matApp_one, he1]
    have hPm_mono : outRecMax E_seq m ≤ outRecMax E_seq (m + 1) := outRecMax_mono E_seq (Nat.le_succ m)
    have hE1 : norm2 (E_seq (m + 1)) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) :=
      (hrc (m + 1) hm).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCB0.le)
    have hPlb := hPm_lb (outRecMax E_seq m) m (outRecMax_nonneg hE0 m) (hrc m hm.le).2.2
    have habs_det : ∀ u w : ℝ × ℝ, |det2 u w| ≤ norm2 u * norm2 w := fun u w => by
      unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by unfold det2; nlinarith [sq_nonneg (u.1 * w.1 + u.2 * w.2)])
    have hexp : Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) *
        (Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) *
         Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m)) ≤
        Real.exp 2 * Real.exp (-c_str * (m : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [c_str]; nlinarith)
    have hfac_nn : 0 ≤ C_B * (2 + (m : ℝ)) ^ C_B := mul_nonneg hCB0.le (Real.rpow_nonneg (by positivity) _)
    calc |det2 (E_seq (m + 1)) (matApp (DA_out n m (matApp (outTransfer (A_out n) 0 m) v)) (E_seq m))|
        ≤ norm2 (E_seq (m + 1)) * (eucOpNorm (DA_out n m (matApp (outTransfer (A_out n) 0 m) v)) * norm2 (E_seq m)) :=
          (habs_det _ _).trans (mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (Real.sqrt_nonneg _))
      _ ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m)) *
          ((C_B * (2 + (m : ℝ)) ^ C_B * (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) * norm2 v)) *
            (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m))) := by
          have hnn_mid : 0 ≤ C_B * (2 + (m : ℝ)) ^ C_B *
              (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) * norm2 v) :=
            mul_nonneg hfac_nn (mul_nonneg (mul_nonneg hCB0.le (Real.exp_pos _).le) (Real.sqrt_nonneg _))
          refine mul_le_mul hE1 (mul_le_mul ((hda m hm _).trans ?_) (hrc m hm.le).1 (Real.sqrt_nonneg _) hnn_mid)
            (mul_nonneg (eucOpNorm_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hCB0.le (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_left
            ((norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right (hrc m hm.le).2.1 (Real.sqrt_nonneg _)))
            hfac_nn
      _ = C_B ^ 4 * (2 + (m : ℝ)) ^ C_B *
          (Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m) *
            (Real.exp ((1005 / 1000 : ℝ) * outRecMax E_seq m) *
             Real.exp (-(995 / 1000 : ℝ) * outRecMax E_seq m))) * norm2 v := by ring
      _ ≤ C_B ^ 4 * (2 + (m : ℝ)) ^ C_B * (Real.exp 2 * Real.exp (-c_str * (m : ℝ) ^ (3 / 4 : ℝ))) * norm2 v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.sqrt_nonneg _)
      _ = maj m * norm2 v := by dsimp [maj, C_maj]; ring
  have hL_deriv : ∀ n, HasDerivAt (ζ_k n) (V_k n (t_n n)) (t_n n) →
      HasDerivAt (fun s => L_form n (ζ_k n s)) (L_form n (V_k n (t_n n))) (t_n n) := fun n hζ => by
    let lf : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      { toFun := L_form n
        map_add' := fun u w => by
          dsimp only [L_form]; rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          have h1 : matApp (outTransfer (A_out n) 0 m) (u + w) =
              matApp (outTransfer (A_out n) 0 m) u + matApp (outTransfer (A_out n) 0 m) w := by
            ext <;> simp [matApp] <;> ring
          rw [h1, map_add]; unfold det2 matApp; simp [Matrix.add_apply]; ring
        map_smul' := fun c u => by
          dsimp only [L_form, RingHom.id_apply, smul_eq_mul]; rw [mul_neg, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [matApp_smul_vec, map_smul]; unfold det2 matApp; simp [Matrix.smul_apply]; ring }
    exact lf.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (t_n n) hζ
  have hsubseq : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0) ∧
        Tendsto (fun n => C_hat (ψ (φ n)) (t_n (ψ (φ n)))) atTop (𝓝 c_lim) ∧
        Tendsto (fun n => deriv (C_hat (ψ (φ n))) (t_n (ψ (φ n)))) atTop
          (𝓝 (B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0 -
            B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim + c_lim • deriv (deriv (C.Γ 0)) t_lim))) := by
    intro ψ hψ
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hψ.tendsto_atTop.eventually (hk_bd.and he_unit))
    let I_sh : Finset ℤ := Finset.Icc (-(K_shift : ℤ)) (K_shift : ℤ)
    have hmaps : ∀ m : ℕ, k_n (ψ (m + M₀)) ∈ (I_sh : Set ℤ) := fun m =>
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp (hM₀ (m + M₀) (Nat.le_add_left _ _)).1))
    obtain ⟨k_sub, hk_inf⟩ :=
      Finite.exists_infinite_fiber (fun m : ℕ => (⟨k_n (ψ (m + M₀)), hmaps m⟩ : ↥(I_sh : Set ℤ)))
    have hinf_m : { m : ℕ | k_n (ψ (m + M₀)) = k_sub.val }.Infinite :=
      (Set.infinite_coe_iff.mp hk_inf).mono fun m hm =>
        congrArg Subtype.val (hm : (⟨k_n (ψ (m + M₀)), hmaps m⟩ : ↥(I_sh : Set ℤ)) = k_sub)
    have hex_k : ∀ a : ℕ, ∃ b > a, k_n (ψ (b + M₀)) = k_sub.val := fun a => by
      obtain ⟨b, hb1, hb2⟩ := hinf_m.exists_gt a; exact ⟨b, hb2, hb1⟩
    let τ₁ : ℕ → ℕ := Nat.rec (hex_k 0).choose fun _ prev => (hex_k prev).choose
    have hτ₁ : StrictMono τ₁ := strictMono_nat_of_lt_succ fun r => (hex_k (τ₁ r)).choose_spec.1
    have hτ₁_k : ∀ r, k_n (ψ (τ₁ r + M₀)) = k_sub.val := fun r => by
      cases r with | zero => exact (hex_k 0).choose_spec.2 | succ r => exact (hex_k (τ₁ r)).choose_spec.2
    have hS1_cpt : IsCompact { v : ℝ × ℝ | norm2 v = 1 } := by
      have hcl : IsClosed { v : ℝ × ℝ | norm2 v = 1 } :=
        isClosed_eq (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))) continuous_const
      have hsub_cb : { v : ℝ × ℝ | norm2 v = 1 } ⊆ closedBall (0 : ℝ × ℝ) 1 := fun v hv => by
        rw [mem_closedBall, Prod.dist_eq]
        simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right, Real.norm_eq_abs]
        have hsq : v.1 ^ 2 + v.2 ^ 2 = 1 := by
          have := congrArg (· ^ 2) hv; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
        exact max_le (by nlinarith [sq_abs v.1, sq_nonneg v.2]) (by nlinarith [sq_abs v.2, sq_nonneg v.1])
      exact (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hcl hsub_cb
    obtain ⟨e0, he0_mem, τ₂, hτ₂, he0_lim_raw⟩ :=
      hS1_cpt.tendsto_subseq (fun r => (hM₀ (τ₁ r + M₀) (Nat.le_add_left _ _)).2)
    let φ : ℕ → ℕ := fun r => τ₁ (τ₂ r) + M₀
    have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hτ₁ (hτ₂ hab)) M₀
    let σ : ℕ → ℕ := ψ ∘ φ
    have hσ : StrictMono σ := hψ.comp hφ
    have hσ_k : ∀ r, k_n (σ r) = k_sub.val := fun r => hτ₁_k (τ₂ r)
    have he0_lim : Tendsto (fun r => e_start (σ r)) atTop (𝓝 e0) := he0_lim_raw
    set k := k_sub.val
    obtain ⟨hVk_lim, hstep_lim, hMtr_lim⟩ := hshift_conv k σ hσ hσ_k
    have hTv_lim := outTransfer_subseq_lim hB C (fun m => (hstep_lim m).1)
    have hEout_lim : ∀ m : ℕ,
        Tendsto (fun r => matApp (outTransfer (A_out (σ r)) 0 m) (e_start (σ r))) atTop
          (𝓝 (matApp B (scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (matApp B⁻¹ e0) m))) :=
      fun m => hTv_lim m (fun r => e_start (σ r)) e0 he0_lim
    set V_k_lim : ℝ × ℝ := matApp B (deriv (C.Γ k) t_lim)
    set α₀ : ℝ := det2 e0 V_k_lim
    have hα₀_ne : α₀ ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le hcdet (ge_of_tendsto (tendsto_det2 he0_lim hVk_lim).abs (hσ.tendsto_atTop.eventually hdet_lb)))
    have he0_eq_canon : α₀⁻¹ • e0 = matApp B (canonVecOrb C t_lim E_t k) :=
      canon_vec_from_outward_contraction hB C hbr_t hreg_t hCB0 hα₀_ne (hN_top.comp hσ.tendsto_atTop)
        (hσ.tendsto_atTop.eventually he_unit)
        ((hσ.tendsto_atTop.eventually hrec).mono fun r hr m hm => ⟨(hr m hm).1, (hr m hm).2.2⟩)
        hEout_lim
    have hLV := outward_L_form_subseq_lim hB C hα₀_ne he0_eq_canon hmaj_sum hmaj_nn
      (hN_top.comp hσ.tendsto_atTop) (hσ.tendsto_atTop.eventually hDA_bd) (hσ.tendsto_atTop.eventually hterm_dom)
      hTv_lim hEout_lim (fun m => (hstep_lim m).2) hVk_lim
    have hLζ := outward_L_form_subseq_lim hB C hα₀_ne he0_eq_canon hmaj_sum hmaj_nn
      (hN_top.comp hσ.tendsto_atTop) (hσ.tendsto_atTop.eventually hDA_bd) (hσ.tendsto_atTop.eventually hterm_dom)
      hTv_lim hEout_lim (fun m => (hstep_lim m).2) (hζ_zero.comp hσ.tendsto_atTop)
    have hBk_inv : matApp B⁻¹ V_k_lim = deriv (C.Γ k) t_lim := hB_inv_app _
    rw [hBk_inv] at hLV
    have hLζ_zero : Tendsto (fun r => L_form (σ r) (ζ_k (σ r) (t_n (σ r)))) atTop (𝓝 0) := by
      have h0 : scheduleSignedSecant A d (i₀.val + k) (C.Γ k t_lim) (canonVecOrb C t_lim E_t k) (matApp B⁻¹ (0, 0)) 0 = 0 := by
        have hmat0 : matApp B⁻¹ (0, 0) = (0, 0) := by simp [matApp]
        have hv0 : ∀ m, scheduleVecPast A d (i₀.val + k) (C.Γ k t_lim) (0, 0) m = (0, 0) := fun m => by
          induction m with | zero => rfl | succ m ih => dsimp only [scheduleVecPast]; rw [ih]; simp [matApp]
        unfold scheduleSignedSecant
        have hterm0 : ∀ m, scheduleSecantTerm A d (i₀.val + k) (C.Γ k t_lim) (canonVecOrb C t_lim E_t k) (matApp B⁻¹ (0, 0)) 0 m = 0 := fun m => by
          unfold scheduleSecantTerm; rw [hmat0, scheduleVarPast_zero_eq_vecPast, hv0]; simp [scheduleLiftDeriv2, det2]
        simp_rw [hterm0]; exact tsum_zero
      simpa [h0] using hLζ.2
    set W_k : ℝ := scheduleSignedSecant A d (i₀.val + k) (C.Γ k t_lim) (canonVecOrb C t_lim E_t k) (deriv (C.Γ k) t_lim) 0
    let E_k_lim : ℝ → ℝ × ℝ := fun s => α₀⁻¹ • (e0 + ((s - t_lim) * (α₀ ^ 2 * (B.det * W_k))) • rot90 e0)
    have hEk_val : E_k_lim t_lim = matApp B (canonVecOrb C t_lim E_t k) := by dsimp only [E_k_lim]; simp [he0_eq_canon]
    have hEk_der : HasDerivAt E_k_lim (α₀⁻¹ • ((α₀ ^ 2 * (B.det * W_k)) • rot90 e0)) t_lim := by
      have hlin : HasDerivAt (fun s : ℝ => (s - t_lim) * (α₀ ^ 2 * (B.det * W_k))) (α₀ ^ 2 * (B.det * W_k)) t_lim := by
        simpa using ((hasDerivAt_id t_lim).sub_const t_lim).mul_const (α₀ ^ 2 * (B.det * W_k))
      exact ((hlin.smul_const (rot90 e0)).const_add e0).const_smul α₀⁻¹
    have hsq_e0 : normSq2 e0 = 1 := by
      have := congrArg (· ^ 2) he0_mem; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
    have hEk_det : det2 (E_k_lim t_lim) (α₀⁻¹ • ((α₀ ^ 2 * (B.det * W_k)) • rot90 e0)) = B.det * W_k := by
      dsimp only [E_k_lim]; simp only [sub_self, zero_mul, zero_smul, add_zero]
      have hcalc : det2 (α₀⁻¹ • e0) (α₀⁻¹ • ((α₀ ^ 2 * (B.det * W_k)) • rot90 e0)) =
          (α₀⁻¹ * α₀⁻¹ * α₀ ^ 2) * (B.det * W_k) * normSq2 e0 := by unfold det2 rot90 normSq2; simp; ring
      rw [hcalc, hsq_e0, mul_one, show α₀⁻¹ * α₀⁻¹ * α₀ ^ 2 = 1 by field_simp [hα₀_ne], one_mul]
    obtain ⟨E_0', hsum0, hMtr_diff0, hMtr_det0, hT0_val, hT0_der, hT0_det⟩ :=
      canonPhysTransferToZero_secant hB C t_lim E_t k hEk_val hEk_der hLV.1 hEk_det
    have hrot_lim : Tendsto (fun r => rot90 (e_start (σ r))) atTop (𝓝 (rot90 e0)) :=
      ((continuous_snd.neg).prodMk continuous_fst).continuousAt.tendsto.comp he0_lim
    have harg_lim : Tendsto (fun r => e_start (σ r) + L_form (σ r) (ζ_k (σ r) (t_n (σ r))) • rot90 (e_start (σ r)))
        atTop (𝓝 e0) := by simpa using he0_lim.add (hLζ_zero.smul hrot_lim)
    have hl_lim : Tendsto (fun r => l_trans (σ r) (t_n (σ r))) atTop (𝓝 (α₀ • matApp B E_t)) := by
      have h1 := tendsto_matApp (fun a b => (hMtr_lim a b).1) harg_lim
      have heq : matApp (canonPhysTransferToZero B C k t_lim) e0 = α₀ • matApp B E_t := by
        have h2 : e0 = α₀ • E_k_lim t_lim := by rw [hEk_val, ← he0_eq_canon, smul_smul, mul_inv_cancel₀ hα₀_ne, one_smul]
        rw [h2, matApp_smul_vec, hT0_val]
      rwa [heq] at h1
    have hα_lim : Tendsto (fun r => det2 (l_trans (σ r) (t_n (σ r))) (V_0 (σ r) (t_n (σ r)))) atTop (𝓝 α₀) := by
      have h1 := tendsto_det2 hl_lim (hV0_lim.comp hσ.tendsto_atTop)
      have heq : det2 (α₀ • matApp B E_t) (matApp B (deriv (C.Γ 0) t_lim)) = α₀ := by
        rw [show det2 (α₀ • matApp B E_t) (matApp B (deriv (C.Γ 0) t_lim)) =
          α₀ * det2 (matApp B E_t) (matApp B (deriv (C.Γ 0) t_lim)) by unfold det2; simp; ring,
          hdetB, hbr_t, mul_one]
      rwa [heq] at h1
    have hE_norm_lim : Tendsto (fun r => E_norm (σ r) (t_n (σ r))) atTop (𝓝 (matApp B E_t)) := by
      have h1 := (hα_lim.inv₀ hα₀_ne).smul hl_lim
      rwa [smul_smul, inv_mul_cancel₀ hα₀_ne, one_smul] at h1
    have hns_ne0 : normSq2 (matApp B (deriv (C.Γ 0) t_lim)) ≠ 0 := normSq2_ne_zero_of_ne_zero hV0_lim_ne
    have heuc_lim : Tendsto (fun r => eucComp (V_0 (σ r) (t_n (σ r)))) atTop
        (𝓝 (matApp B (curveCompSeq B C 0 t_lim))) := by
      have hc : ContinuousAt eucComp (matApp B (deriv (C.Γ 0) t_lim)) :=
        (continuousAt_snd.div ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)) hns_ne0).prodMk
          (continuousAt_fst.neg.div ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)) hns_ne0)
      have h1 := hc.tendsto.comp (hV0_lim.comp hσ.tendsto_atTop)
      have heq : eucComp (matApp B (deriv (C.Γ 0) t_lim)) = matApp B (curveCompSeq B C 0 t_lim) := by
        unfold curveCompSeq; exact (hB_app_inv _).symm
      rwa [heq] at h1
    have hChat_lim : Tendsto (fun r => C_hat (σ r) (t_n (σ r))) atTop (𝓝 c_lim) := by
      simpa [hdetB, c_lim] using tendsto_det2 heuc_lim hE_norm_lim
    have hChat'_lim : Tendsto (fun r => deriv (C_hat (σ r)) (t_n (σ r))) atTop
        (𝓝 (B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0 -
          B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim + c_lim • deriv (deriv (C.Γ 0)) t_lim))) := by
      let M'_r : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun r a b => deriv (fun s => M_tr (σ r) s a b) (t_n (σ r))
      let e'_r : ℕ → ℝ × ℝ := fun r => L_form (σ r) (V_k (σ r) (t_n (σ r))) • rot90 (e_start (σ r))
      let l_arg_r : ℕ → ℝ × ℝ := fun r =>
        e_start (σ r) + L_form (σ r) (ζ_k (σ r) (t_n (σ r))) • rot90 (e_start (σ r))
      let D'_r : ℕ → ℝ × ℝ := fun r =>
        let v := V_0 (σ r) (t_n (σ r)); let v' := deriv (V_0 (σ r)) (t_n (σ r))
        let ns := normSq2 v; let ns' := 2 * (v.1 * v'.1 + v.2 * v'.2)
        ((v'.2 * ns - v.2 * ns') / ns ^ 2, (-v'.1 * ns - (-v.1) * ns') / ns ^ 2)
      let rhs_r : ℕ → ℝ := fun r =>
        (det2 (l_trans (σ r) (t_n (σ r))) (V_0 (σ r) (t_n (σ r))))⁻¹ ^ 2 *
          (det2 (l_arg_r r) (e'_r r) + det2 (l_trans (σ r) (t_n (σ r))) (matApp (M'_r r) (l_arg_r r))) -
        det2 (E_norm (σ r) (t_n (σ r))) (D'_r r + C_hat (σ r) (t_n (σ r)) • deriv (V_0 (σ r)) (t_n (σ r)))
      have hev_eq : ∀ᶠ r in atTop, deriv (C_hat (σ r)) (t_n (σ r)) = rhs_r r := by
        filter_upwards [hσ.tendsto_atTop.eventually hV0_diff, hσ.tendsto_atTop.eventually hM_det,
          hσ.tendsto_atTop.eventually hM_diff, hσ.tendsto_atTop.eventually hζ_diff,
          hα_lim.eventually (isOpen_ne.mem_nhds hα₀_ne),
          (hV0_lim.comp hσ.tendsto_atTop).eventually (isOpen_ne.mem_nhds hV0_lim_ne)] with
            r hV0d hMdet hMd hζd hαne hV0ne
        have harg_der : HasDerivAt (fun s => e_start (σ r) + L_form (σ r) (ζ_k (σ r) s) • rot90 (e_start (σ r)))
            (e'_r r) (t_n (σ r)) := ((hL_deriv (σ r) hζd).smul_const (rot90 (e_start (σ r)))).const_add (e_start (σ r))
        exact det2_eucComp_decomp_deriv hV0d hMdet hMd harg_der hαne hV0ne
      have hterm1_lim : Tendsto (fun r =>
          (det2 (l_trans (σ r) (t_n (σ r))) (V_0 (σ r) (t_n (σ r))))⁻¹ ^ 2 *
            (det2 (l_arg_r r) (e'_r r) + det2 (l_trans (σ r) (t_n (σ r))) (matApp (M'_r r) (l_arg_r r))))
          atTop (𝓝 (B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0)) := by
        let M'_lim : Matrix (Fin 2) (Fin 2) ℝ := fun a b => deriv (fun s => canonPhysTransferToZero B C k s a b) t_lim
        have hdet1 := tendsto_det2 harg_lim (hLV.2.smul hrot_lim)
        have hdet2 := tendsto_det2 hl_lim (tendsto_matApp (fun a b => (hMtr_lim a b).2) harg_lim)
        have hprod := ((hα_lim.inv₀ hα₀_ne).pow 2).mul (hdet1.add hdet2)
        have heq : α₀⁻¹ ^ 2 * (det2 e0 ((α₀ ^ 2 * (B.det * W_k)) • rot90 e0) +
              det2 (α₀ • matApp B E_t) (matApp M'_lim e0)) =
            B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0 := by
          obtain ⟨hT0_der2, hT0_det2⟩ := det2_pushforward_deriv_step hMtr_det0
            (fun a b => (hMtr_diff0 a b).hasDerivAt) hEk_der
          have hE0'_eq := hT0_der.unique hT0_der2
          have h1 : det2 e0 ((α₀ ^ 2 * (B.det * W_k)) • rot90 e0) = α₀ ^ 2 * (B.det * W_k) := by
            have : det2 e0 ((α₀ ^ 2 * (B.det * W_k)) • rot90 e0) = (α₀ ^ 2 * (B.det * W_k)) * normSq2 e0 := by
              unfold det2 rot90 normSq2; simp; ring
            rw [this, hsq_e0, mul_one]
          have he0_rel : e0 = α₀ • E_k_lim t_lim := by
            rw [hEk_val, ← he0_eq_canon, smul_smul, mul_inv_cancel₀ hα₀_ne, one_smul]
          have h2 : det2 (α₀ • matApp B E_t) (matApp M'_lim e0) =
              α₀ ^ 2 * det2 (matApp (canonPhysTransferToZero B C k t_lim) (E_k_lim t_lim))
                (matApp M'_lim (E_k_lim t_lim)) := by
            rw [← hT0_val, he0_rel]; unfold det2 matApp; simp; ring
          rw [h1, h2, ← hT0_det, hE0'_eq, ← hT0_val, hT0_det2, hEk_det]
          dsimp only [M'_lim]; field_simp [hα₀_ne]
        rwa [heq] at hprod
      have hterm2_lim : Tendsto (fun r =>
          det2 (E_norm (σ r) (t_n (σ r))) (D'_r r + C_hat (σ r) (t_n (σ r)) • deriv (V_0 (σ r)) (t_n (σ r))))
          atTop (𝓝 (B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim + c_lim • deriv (deriv (C.Γ 0)) t_lim))) := by
        have hD'_lim : Tendsto D'_r atTop (𝓝 (matApp B (deriv (curveCompSeq B C 0) t_lim))) := by
          set V_lim := matApp B (deriv (C.Γ 0) t_lim); set V'_lim := matApp B (deriv (deriv (C.Γ 0)) t_lim)
          have hV := hV0_lim.comp hσ.tendsto_atTop; have hV' := hV0'_lim.comp hσ.tendsto_atTop
          have hv1 := continuous_fst.continuousAt.tendsto.comp hV; have hv2 := continuous_snd.continuousAt.tendsto.comp hV
          have hv1' := continuous_fst.continuousAt.tendsto.comp hV'; have hv2' := continuous_snd.continuousAt.tendsto.comp hV'
          have hns_lim : Tendsto (fun r => normSq2 (V_0 (σ r) (t_n (σ r)))) atTop (𝓝 (normSq2 V_lim)) :=
            (hv1.pow 2).add (hv2.pow 2)
          have hns'_lim := ((hv1.mul hv1').add (hv2.mul hv2')).const_mul 2
          have h1 := (((hv2'.mul hns_lim).sub (hv2.mul hns'_lim)).div (hns_lim.pow 2) (pow_ne_zero 2 hns_ne0)).prodMk_nhds
            (((hv1'.neg.mul hns_lim).sub (hv1.neg.mul hns'_lim)).div (hns_lim.pow 2) (pow_ne_zero 2 hns_ne0))
          have heq : ((V'_lim.2 * normSq2 V_lim - V_lim.2 * (2 * (V_lim.1 * V'_lim.1 + V_lim.2 * V'_lim.2))) / normSq2 V_lim ^ 2,
              (-V'_lim.1 * normSq2 V_lim - -V_lim.1 * (2 * (V_lim.1 * V'_lim.1 + V_lim.2 * V'_lim.2))) / normSq2 V_lim ^ 2) =
              matApp B (deriv (curveCompSeq B C 0) t_lim) := by
            have hC_da : HasDerivAt (fun s => matApp B (deriv (C.Γ 0) s)) V'_lim t_lim := by
              have hy_da := (C.analytic 0 t_lim trivial).deriv.differentiableAt.hasDerivAt
              have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_lim hy_da
              have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_lim hy_da
              exact ((h1.const_mul (B 0 0)).add (h2.const_mul (B 0 1))).prodMk
                ((h1.const_mul (B 1 0)).add (h2.const_mul (B 1 1)))
            have heuc_da := hasDerivAt_eucComp hC_da hV0_lim_ne
            have hda_c : DifferentiableAt ℝ (curveCompSeq B C 0) t_lim := by
              have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp t_lim heuc_da.differentiableAt
              have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp t_lim heuc_da.differentiableAt
              exact ((h1.const_mul (B⁻¹ 0 0)).add (h2.const_mul (B⁻¹ 0 1))).prodMk
                ((h1.const_mul (B⁻¹ 1 0)).add (h2.const_mul (B⁻¹ 1 1)))
            have hB_euc : HasDerivAt (fun s => matApp B (curveCompSeq B C 0 s))
                (matApp B (deriv (curveCompSeq B C 0) t_lim)) t_lim := by
              have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_lim hda_c.hasDerivAt
              have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_lim hda_c.hasDerivAt
              exact ((h1.const_mul (B 0 0)).add (h2.const_mul (B 0 1))).prodMk
                ((h1.const_mul (B 1 0)).add (h2.const_mul (B 1 1)))
            have hfun_eq : (fun s => matApp B (curveCompSeq B C 0 s)) = fun s => eucComp (matApp B (deriv (C.Γ 0) s)) :=
              funext fun s => by unfold curveCompSeq; exact hB_app_inv _
            rw [hfun_eq] at hB_euc; exact heuc_da.unique hB_euc
          rwa [heq] at h1
        have hdet := tendsto_det2 hE_norm_lim (hD'_lim.add (hChat_lim.smul (hV0'_lim.comp hσ.tendsto_atTop)))
        have heq : det2 (matApp B E_t) (matApp B (deriv (curveCompSeq B C 0) t_lim) + c_lim • matApp B (deriv (deriv (C.Γ 0)) t_lim)) =
            B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim + c_lim • deriv (deriv (C.Γ 0)) t_lim) := by
          have hlin : matApp B (deriv (curveCompSeq B C 0) t_lim) + c_lim • matApp B (deriv (deriv (C.Γ 0)) t_lim) =
              matApp B (deriv (curveCompSeq B C 0) t_lim + c_lim • deriv (deriv (C.Γ 0)) t_lim) := by
            ext <;> simp [matApp] <;> ring
          rw [hlin, hdetB]
        rwa [heq] at hdet
      exact (hterm1_lim.sub hterm2_lim).congr' (hev_eq.mono fun _ h => h.symm)
    exact ⟨φ, hφ, hsum0, hChat_lim, hChat'_lim⟩
  obtain ⟨_, _, hsum0, _, _⟩ := hsubseq id strictMono_id
  exact ⟨hsum0,
    tendsto_of_subseq_unique fun ψ hψ => let ⟨φ, hφ, _, h1, _⟩ := hsubseq ψ hψ; ⟨φ, hφ, h1⟩,
    tendsto_of_subseq_unique fun ψ hψ => let ⟨φ, hφ, _, _, h2⟩ := hsubseq ψ hψ; ⟨φ, hφ, h2⟩⟩

/-- **Combined profile jet convergence (`R22` L140):**
Adding `[U_o]_q → G - tayQ G q` (and its derivative) to `(Ĉ_n, Ĉ_n')` gives convergence of
`(H_n, H_n')` at `t_n → t_lim` to `(borelProfile - tayQ G q, borelDirDeriv - deriv (tayQ G q))`. -/
theorem sampled_profile_jet_convergence
    {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E₀ Y₀ : ℝ × ℝ} {χ₀ : ℝ}
    (hR23 : RegularProfilesProp) (hA : 0 < A) (hB : B.det ≠ 0)
    (hbr₀ : B.det * det2 E₀ Y₀ = 1)
    (hreg₀ : IsScheduleRegular A d (i₀, radianLiftProj z₀) E₀ Y₀ χ₀)
    (C : CanonicalStableCurve A d i₀.val z₀ E₀ Y₀ B.det)
    {t_lim : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : B.det * det2 E_t (deriv (C.Γ 0) t_lim) = 1)
    (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t_lim)) E_t (deriv (C.Γ 0) t_lim) χ_t)
    (hsum_t : Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0))
    {q : ℕ} {U_q U_q' C_hat C_hat' : ℕ → ℝ}
    (hU : Tendsto U_q atTop (𝓝 (curveShearSeries B C t_lim - tayQ (curveShearSeries B C) q t_lim)))
    (hU' : Tendsto U_q' atTop (𝓝 (deriv (fun s => curveShearSeries B C s - tayQ (curveShearSeries B C) q s) t_lim)))
    (hC : Tendsto C_hat atTop (𝓝 (B.det * det2 (curveCompSeq B C 0 t_lim) E_t)))
    (hC' : Tendsto C_hat' atTop
      (𝓝 (B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0 -
        B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim +
          (B.det * det2 (curveCompSeq B C 0 t_lim) E_t) • deriv (deriv (C.Γ 0)) t_lim)))) :
    Tendsto (fun n => U_q n + C_hat n) atTop
      (𝓝 (borelProfile B A d i₀ z₀ Y₀ t_lim - tayQ (curveShearSeries B C) q t_lim)) ∧
    Tendsto (fun n => U_q' n + C_hat' n) atTop
      (𝓝 (borelDirDeriv B A d i₀ z₀ Y₀ t_lim - deriv (tayQ (curveShearSeries B C) q) t_lim)) := by
  obtain ⟨hF, hFdir⟩ := borelProfile_and_dirDeriv_eq_of_regular hR23 hA hB hbr₀ hreg₀ C hbr_t hreg_t hsum_t
  obtain ⟨⟨C₀, _, hC₀_ana⟩, hC_uniq, _, _⟩ := (hR23.1 d A B hA hB).1 (i₀, radianLiftProj z₀) z₀ E₀ Y₀ χ₀ rfl hreg₀ hbr₀
  have hG_ana : AnalyticOnNhd ℝ (curveShearSeries B C) univ := by
    have hC_eq : ∀ i, C.Γ i = C₀.Γ i := fun i => funext (hC_uniq C C₀ i)
    have hstep_eq : ∀ i, curveShearStep B C i = curveShearStep B C₀ i := fun i =>
      funext fun s => by simp only [curveShearStep, curveCompSeq, hC_eq]
    have heq : curveShearSeries B C = curveShearSeries B C₀ :=
      funext fun s => by simp only [curveShearSeries, hstep_eq]
    rwa [heq]
  have hG_diff : DifferentiableAt ℝ (curveShearSeries B C) t_lim := (hG_ana t_lim (mem_univ _)).differentiableAt
  have hT_diff : DifferentiableAt ℝ (tayQ (curveShearSeries B C) q) t_lim :=
    DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul (differentiableAt_id.pow k)
  have hder_sub : deriv (fun s => curveShearSeries B C s - tayQ (curveShearSeries B C) q s) t_lim =
      deriv (curveShearSeries B C) t_lim - deriv (tayQ (curveShearSeries B C) q) t_lim :=
    (hG_diff.hasDerivAt.sub hT_diff.hasDerivAt).deriv
  refine ⟨?_, ?_⟩
  · have h1 := hU.add hC
    rwa [show curveShearSeries B C t_lim - tayQ (curveShearSeries B C) q t_lim +
        B.det * det2 (curveCompSeq B C 0 t_lim) E_t =
        borelProfile B A d i₀ z₀ Y₀ t_lim - tayQ (curveShearSeries B C) q t_lim by rw [hF]; ring] at h1
  · have h1 := hU'.add hC'
    rwa [hder_sub, show deriv (curveShearSeries B C) t_lim - deriv (tayQ (curveShearSeries B C) q) t_lim +
        (B.det * scheduleSignedSecant A d i₀.val (C.Γ 0 t_lim) E_t (deriv (C.Γ 0) t_lim) 0 -
          B.det * det2 E_t (deriv (curveCompSeq B C 0) t_lim +
            (B.det * det2 (curveCompSeq B C 0 t_lim) E_t) • deriv (deriv (C.Γ 0)) t_lim)) =
        borelDirDeriv B A d i₀ z₀ Y₀ t_lim - deriv (tayQ (curveShearSeries B C) q) t_lim by rw [hFdir]; ring] at h1

end

end SmallParameterStandardMap.R22.Step4b
