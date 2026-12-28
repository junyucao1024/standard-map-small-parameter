module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b1b2b_LambdaXPointwise

@[expose] public section

/-!
# R22 Step 6a2b2a2b1b2c: Subsequence `lam_X` Package Builder (`build_lambda_X_package`)

Combines `build_X_arm_subseq`, `inner_arm_B_z_bounds`, `exists_split_boundary_at_height`,
`deepArm_subchain_shear_data`, `inward_fast_state_converges`, `centered_germ_limit_eventually`,
and `lambda_X_pointwise_assemble` to extract a sub-subsequence `σ = ψ ∘ φ` along which
`LambdaXAt` holds eventually with uniform constants `(r_X, M_D, M_lam_rem)`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma poly_exp_decay_eventually (q : ℕ) {κ : ℝ} (hqκ : 3 < ((q + 1 : ℕ) : ℝ) * κ) :
    ∀ᶠ x : ℝ in atTop,
      (2 + x / 6) ^ 2 * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * (x / 6)) ≤ 1 := by
  have hα : 0 < ((q + 1 : ℕ) : ℝ) * κ - 3 := by linarith
  have hlim : Tendsto (fun u : ℝ => (2 + u) ^ 2 * Real.exp (-(((q + 1 : ℕ) : ℝ) * κ - 3) * u)) atTop (𝓝 0) := by
    have hsq := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp := hsq.comp (Tendsto.const_mul_atTop hα (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hsc := hcomp.const_mul (Real.exp (2 * (((q + 1 : ℕ) : ℝ) * κ - 3)) / (((q + 1 : ℕ) : ℝ) * κ - 3) ^ 2)
    simp only [mul_zero] at hsc
    refine hsc.congr fun u => ?_
    simp only [Function.comp_apply, id_eq]
    have hne : (((q + 1 : ℕ) : ℝ) * κ - 3) ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    have hexp : Real.exp (2 * (((q + 1 : ℕ) : ℝ) * κ - 3)) * Real.exp (-((((q + 1 : ℕ) : ℝ) * κ - 3) * (u + 2))) =
        Real.exp (-(((q + 1 : ℕ) : ℝ) * κ - 3) * u) := by rw [← Real.exp_add]; congr 1; ring
    have halg : Real.exp (2 * (((q + 1 : ℕ) : ℝ) * κ - 3)) / (((q + 1 : ℕ) : ℝ) * κ - 3) ^ 2 *
        (((((q + 1 : ℕ) : ℝ) * κ - 3) * (u + 2)) ^ 2 * Real.exp (-((((q + 1 : ℕ) : ℝ) * κ - 3) * (u + 2)))) =
        (2 + u) ^ 2 * (Real.exp (2 * (((q + 1 : ℕ) : ℝ) * κ - 3)) * Real.exp (-((((q + 1 : ℕ) : ℝ) * κ - 3) * (u + 2)))) := by
      field_simp [hne]; ring
    rw [halg, hexp]
  have hcomp := hlim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  filter_upwards [hcomp.eventually (Iio_mem_nhds zero_lt_one)] with x hx
  have h1 : (2 + x / 6) ^ 2 * Real.exp (-(((q + 1 : ℕ) : ℝ) * κ - 3) * (x / 6)) < 1 := hx
  rw [show (3 - ((q + 1 : ℕ) : ℝ) * κ) * (x / 6) = -(((q + 1 : ℕ) : ℝ) * κ - 3) * (x / 6) by ring]
  exact h1.le

private def DeepArmSubchainShearProp {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (C_s C_e K_end C_sh lam W_const m_disk_cut C_tr C_adj : ℝ)
    (q : ℕ) (M_sh_cut C_cnt C_tail : ℝ) : Prop :=
  let κ : ℝ := (2 - lam) / 1000
  ∀ (k : ℝ) (orb : ℤ → Torus)
    (h_base H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (e₁ e₂ J_peak : ℤ) (goNeg : Bool)
    (armLen splitIdx : ℕ) (v_J : ℝ × ℝ) (M_cut T : ℝ)
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J (det2 (e J_peak) v_J) κ C_tr C_adj M_cut)
    (s₁ s₂ : Fin (out.numBlocks + 1)),
    s₁.val ≤ s₂.val →
    let u (s : Fin (out.numBlocks + 1)) : ℤ := if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)
    let M_lo : ℝ := H (u s₂)
    let M_hi : ℝ := H (u s₁)
    M_sh_cut ≤ M_lo → 0 ≤ T → T + 1 ≤ Real.exp (κ * M_lo) →
    0 < det2 (e J_peak) v_J →
    IsConsistentSectionOrbit F k orb h_base e →
    (∃ c_off : ℝ, ∀ t : ℤ, H t = h_base t + c_off) →
    (∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s) →
    (∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
        (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
      ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t) →
    (∀ j ≤ armLen, ∀ l ≤ j,
      H (if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ)) ≤
        (2 - (2 - lam) / 24) * H (if goNeg then J_peak - (l : ℤ) else J_peak + (l : ℤ)) + C_sh) →
    (∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧
      (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧
      (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1)) →
    HasScaleTransferDisks F k orb e₁ W_const m_disk_cut →
    HasScaleTransferDisks F k orb e₂ W_const m_disk_cut →
    (∀ D_end : ℂ → ℂ × ℂ,
      DifferentiableOn ℂ D_end (ball (0 : ℂ) (Real.exp (4 * κ * M_lo))) →
      (∀ x : ℝ, |x| < Real.exp (4 * κ * M_lo) → (D_end x).1.im = 0 ∧ (D_end x).2.im = 0) →
      (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * M_lo)),
        Step3.det2C (D_end t) (deriv (out.u_arm (u s₂)) t) = 1 ∧ norm2C (D_end t) ≤ 4 * Real.exp M_lo) →
      ∃ (L_blk : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_chain : ℂ → ℂ),
        DifferentiableOn ℂ U_chain (ball (0 : ℂ) (Real.exp (2 * κ * M_lo))) ∧
        (∀ x : ℝ, |x| < Real.exp (2 * κ * M_lo) → (U_chain x).im = 0) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
          IsFrameShearC (blockCompCLM (fun r => L_blk r t) (s₂.val - s₁.val))
            (if s₁.val = s₂.val then D_end t else eucCompC (deriv (out.u_arm (u s₁)) t))
            (deriv (out.u_arm (u s₁)) t) (D_end t) (deriv (out.u_arm (u s₂)) t) (U_chain t)) ∧
        (∀ r : Fin (s₂.val - s₁.val), ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
          let u_r := u ⟨s₁.val + r.val, by omega⟩
          let u_next := u ⟨s₁.val + r.val + 1, by omega⟩
          ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
            let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
            let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
            (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
            (∀ i ∈ I_seg, DifferentiableOn ℂ (Φ i) U_disk) ∧
            (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
              ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
              Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
            ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
            (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)), Φ u_next (out.u_arm u_r w) = out.u_arm u_next w) ∧
            L_blk r.val t = fderiv ℂ (Φ u_next) (out.u_arm u_r t)) ∧
        (∀ k_deg : ℕ, ‖iteratedDslope U_chain k_deg 0‖ ≤ C_cnt * (2 + M_hi) ^ 2 * 2 ^ k_deg * Real.exp (3 * M_hi)) ∧
        (∀ z ∈ closedBall (0 : ℂ) T,
          ‖taylorRemZero U_chain q z‖ ≤
            C_tail * (2 + M_lo) ^ 2 * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo) ∧
          ‖deriv (taylorRemZero U_chain q) z‖ ≤
            C_tail * (2 + M_lo) ^ 2 * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo)))

private lemma arm_step_mem_aux {J a : ℤ} {j l : ℕ} {goNeg : Bool}
    (hord : if goNeg then a < J else J < a) (hj : j ≤ (J - a).natAbs) (hl : l ≤ j) :
    let dj := if goNeg then J - (j : ℤ) else J + (j : ℤ)
    let dl := if goNeg then J - (l : ℤ) else J + (l : ℤ)
    (min J a ≤ dj ∧ dj ≤ max J a) ∧ (min J dj ≤ dl ∧ dl ≤ max J dj) ∧ (min J a ≤ dl ∧ dl ≤ max J a) := by
  cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega

private lemma other_dist_gt_aux {J a a_other u_sh : ℤ} {K_hi : ℕ} {goNeg : Bool}
    (hord : if goNeg then a < J else J < a)
    (hside : if goNeg then J ≤ a_other else a_other ≤ J)
    (hJ : K_hi < (J - a_other).natAbs)
    (hu1 : min J a ≤ u_sh) (hu2 : u_sh ≤ max J a) :
    K_hi < (u_sh - a_other).natAbs := by
  cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord hside <;> omega

private lemma mid_dist_le_aux {J a i : ℤ} {idx_sh idx_last K_hi : ℕ} {goNeg : Bool}
    (hord : if goNeg then a < J else J < a)
    (hle1 : idx_sh ≤ idx_last) (hle2 : idx_last ≤ (J - a).natAbs)
    (hush : ((if goNeg then J - (idx_sh : ℤ) else J + (idx_sh : ℤ)) - a).natAbs ≤ K_hi)
    (hi1 : min (if goNeg then J - (idx_sh : ℤ) else J + (idx_sh : ℤ))
      (if goNeg then J - (idx_last : ℤ) else J + (idx_last : ℤ)) ≤ i)
    (hi2 : i ≤ max (if goNeg then J - (idx_sh : ℤ) else J + (idx_sh : ℤ))
      (if goNeg then J - (idx_last : ℤ) else J + (idx_last : ℤ))) :
    (i - a).natAbs ≤ K_hi := by
  cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord hush hi1 hi2 <;> omega

private lemma build_lambda_X_outer_subchain {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x C_tr_X C_adj_X M_X C_B0 C_B R_X M_hi B_hi M_sh_X C_cnt_X C_tail_X : ℝ}
    {K_fix K_hi M_idx : ℕ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J a a_other : ℤ} {v_J : ℝ × ℝ} {goNeg_out : Bool}
    (deg : R22Degrees lam)
    (out_X : DeepArmMotionOutput F k orb (fun t => h t + (99 / 100 : ℝ) * x) J goNeg_out
      (J - a).natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_X C_adj_X M_X)
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hRX : 1 ≤ R_X)
    (hCB0 : 1 ≤ C_B0) (hCB0_le : C_B0 ≤ C_B) (hCB1 : 1 ≤ C_B)
    (hBhi_def : B_hi = C_B * (2 + (K_hi : ℝ)) ^ C_B)
    (hKhi_ge : (C_B * (2 * M_hi + C_B)) ^ (5 / 4 : ℝ) ≤ (K_hi : ℝ))
    (hMX4 : 4 ≤ M_X) (hMhi_MX : M_X ≤ M_hi) (hMhi_sh : M_sh_X ≤ M_hi)
    (hMhi_RX : Real.log (R_X + 3) / deg.κ + 1 ≤ M_hi)
    (hx_3M : 3 * M_hi + 2 < x)
    (hhalf_X : ∀ m' : ℝ, M_hi ≤ m' → m' / 2 ≤ m' - 2 - C_adj_X * Real.log (2 + m'))
    (hd_pos : 0 < det2 (e J) v_J) (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_out : if goNeg_out then a < J else J < a)
    (hJ_other : K_hi < (J - a_other).natAbs)
    (hside_other : if goNeg_out then J ≤ a_other else a_other ≤ J)
    (hax_sub : min a a_other ≤ min J a ∧ max J a ≤ max a a_other)
    (hu_last_eq : (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
      else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = inwardDate a goNeg_out K_fix)
    (hH_last_le : h (inwardDate a goNeg_out K_fix) + (99 / 100 : ℝ) * x ≤ M_X)
    (hMX_8 : Real.log 8 / (15 * deg.κ) + 1 ≤ M_X / 2)
    (hhJ_nn : 0 ≤ h J) (hh_a_abs : |h a + (99 / 100 : ℝ) * x| ≤ C_B0)
    (hh_a_min : ∀ t : ℤ, min J a ≤ t → t ≤ max J a → h a ≤ h t)
    (hsb_X : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B0 * (2 + min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ)) ^ C_B0)
    (hend_X : ∀ t : ℤ, min a a_other ≤ t → t ≤ max a a_other →
      (min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤
        (99 / 100 : ℝ) * x + h t)
    (hsh_out_law : ∀ t : ℤ, min J a ≤ t → t ≤ max J a → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      (99 / 100 : ℝ) * x + h t ≤ lam * ((99 / 100 : ℝ) * x + h s) + C_B0)
    (hd_a : HasScaleTransferDisks F k orb a ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hd_a_other : HasScaleTransferDisks F k orb a_other ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hgerm_n : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧ (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1))
    (hsub_X : DeepArmSubchainShearProp F (2 * C_B) C_B 1 (2 * C_B) lam ((M_idx + 1 : ℕ) : ℝ) C_B C_tr_X C_adj_X deg.q M_sh_X C_cnt_X C_tail_X) :
    ∃ (s_sh : Fin (out_X.numBlocks + 1)) (L_blk_X : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_deep_X : ℂ → ℂ),
      let u_sh := if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)
      let m_sh := h u_sh + (99 / 100 : ℝ) * x
      out_X.idx (Fin.last out_X.numBlocks) - out_X.idx s_sh ≤ K_hi ∧
      M_hi ≤ m_sh ∧ m_sh ≤ 2 * M_hi ∧
      (∀ i ∈ Set.Icc (min u_sh (inwardDate a goNeg_out K_fix)) (max u_sh (inwardDate a goNeg_out K_fix)),
        (F.sec k).stepBound (orb i) ≤ B_hi) ∧
      DifferentiableOn ℂ U_deep_X (ball (0 : ℂ) (Real.exp (2 * deg.κ * m_sh))) ∧
      (∀ y : ℝ, |y| < Real.exp (2 * deg.κ * m_sh) → (U_deep_X y).im = 0) ∧
      (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * m_sh)),
        IsFrameShearC (blockCompCLM (fun r' => L_blk_X r' w) s_sh.val)
          (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w)
          (eucCompC (deriv (out_X.u_arm u_sh) w)) (deriv (out_X.u_arm u_sh) w) (U_deep_X w)) ∧
      (∀ r' : Fin s_sh.val, ∀ w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * m_sh)),
        let u_r := if goNeg_out then J - (out_X.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_X.idx ⟨r'.val, by omega⟩ : ℤ)
        let u_next := if goNeg_out then J - (out_X.idx ⟨r'.val + 1, by omega⟩ : ℤ) else J + (out_X.idx ⟨r'.val + 1, by omega⟩ : ℤ)
        ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
          let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
          (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
          (∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (Φ i) U_disk) ∧
          (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
            ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
            Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
          ‖(out_X.u_arm u_r w).1‖ ^ 2 + ‖(out_X.u_arm u_r w).2‖ ^ 2 < rad ^ 2 ∧
          (∀ z ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * m_sh)), Φ u_next (out_X.u_arm u_r z) = out_X.u_arm u_next z) ∧
          L_blk_X r'.val w = fderiv ℂ (Φ u_next) (out_X.u_arm u_r w)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R_X + 1),
        ‖taylorRemZero U_deep_X deg.q z‖ ≤
          C_tail_X * (2 + m_sh) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) * Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * m_sh)) := by
  let X_off := (99 / 100 : ℝ) * x
  have hκ_eq : deg.κ = (2 - lam) / 1000 := deg.hκ_eq
  have hHJ_ge : M_hi ≤ h J + X_off := by dsimp only [X_off]; linarith only [hhJ_nn, hx_3M, hMhi_MX, hMX4]
  obtain ⟨s_sh, _, hH_sh_ge, hH_sh_le_raw⟩ := exists_split_boundary_at_height out_X 0 hhalf_X
    (by simp only [out_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self]; exact hHJ_ge)
    (by rw [hu_last_eq]; exact hH_last_le)
  have hH_sh_le : h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + X_off ≤ 2 * M_hi :=
    hH_sh_le_raw.trans (max_le (by linarith only [hMhi_MX, hMX4]) le_rfl)
  have hssh_ne0 : s_sh.val ≠ 0 := by
    intro h0; have heq : s_sh = 0 := Fin.ext h0
    rw [heq] at hH_sh_le; simp only [out_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self] at hH_sh_le
    dsimp only [X_off] at hH_sh_le; linarith only [hH_sh_le, hhJ_nn, hx_3M, hMhi_MX, hMX4]
  let u_sh : ℤ := if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)
  have hu_sh_mem : min J a ≤ u_sh ∧ u_sh ≤ max J a := by
    have hle := out_X.idx_le s_sh; dsimp only [u_sh]
    cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_out ⊢ <;> omega
  have hush_dist : (u_sh - a).natAbs ≤ K_hi := by
    have hend := hend_X u_sh (le_trans hax_sub.1 hu_sh_mem.1) (le_trans hu_sh_mem.2 hax_sub.2)
    let m_ab : ℕ := min (u_sh - a).natAbs (u_sh - a_other).natAbs
    have hcast_min : (m_ab : ℝ) = min ((u_sh - a).natAbs : ℝ) ((u_sh - a_other).natAbs : ℝ) :=
      Nat.cast_min (u_sh - a).natAbs (u_sh - a_other).natAbs
    have hm_rpow : (m_ab : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (2 * M_hi + C_B) := by
      have h1 : (m_ab : ℝ) ^ (4 / 5 : ℝ) / C_B - C_B ≤ (m_ab : ℝ) ^ (4 / 5 : ℝ) / C_B0 - C_B0 := by
        have hd := div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg m_ab) (4 / 5 : ℝ)) (by linarith only [hCB0]) hCB0_le
        linarith only [hd, hCB0_le]
      rw [← hcast_min] at hend
      have h2 : (m_ab : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 2 * M_hi + C_B := by
        dsimp only [X_off] at hH_sh_le; linarith only [hend, h1, hH_sh_le]
      exact (div_le_iff₀ (by linarith only [hCB1])).mp h2 |>.trans_eq (by ring)
    have hm_le : (m_ab : ℝ) ≤ (C_B * (2 * M_hi + C_B)) ^ (5 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg m_ab) _) hm_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [← Real.rpow_mul (Nat.cast_nonneg m_ab), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hm_nat : m_ab ≤ K_hi := by exact_mod_cast hm_le.trans hKhi_ge
    have hother_gt : K_hi < (u_sh - a_other).natAbs :=
      other_dist_gt_aux hord_out hside_other hJ_other hu_sh_mem.1 hu_sh_mem.2
    dsimp only [m_ab] at hm_nat; omega
  have hmid_len : out_X.idx (Fin.last out_X.numBlocks) - out_X.idx s_sh ≤ K_hi := by
    have hle := out_X.idx_le (Fin.last out_X.numBlocks)
    have hle2 := out_X.idx_strictMono.monotone (show s_sh ≤ Fin.last out_X.numBlocks from Fin.le_last _)
    have h1 : (J - a).natAbs - out_X.idx s_sh = (u_sh - a).natAbs := by
      dsimp only [u_sh]; cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_out ⊢ <;> omega
    omega
  have hmid_sb : ∀ i ∈ Set.Icc (min u_sh (inwardDate a goNeg_out K_fix)) (max u_sh (inwardDate a goNeg_out K_fix)),
      (F.sec k).stepBound (orb i) ≤ B_hi := fun i hi => by
    simp only [Set.mem_Icc] at hi
    have hia : (i - a).natAbs ≤ K_hi := by
      rw [← hu_last_eq] at hi
      exact mid_dist_le_aux hord_out (out_X.idx_strictMono.monotone (Fin.le_last _))
        (out_X.idx_le (Fin.last out_X.numBlocks)) hush_dist hi.1 hi.2
    have hsb := hsb_X i
    have hmin_le : min ((i - a).natAbs : ℝ) ((i - a_other).natAbs : ℝ) ≤ (K_hi : ℝ) :=
      (min_le_left _ _).trans (by exact_mod_cast hia)
    have hpow1 := Real.rpow_le_rpow (by linarith only [le_min (Nat.cast_nonneg (α := ℝ) (i - a).natAbs) (Nat.cast_nonneg (α := ℝ) (i - a_other).natAbs)])
      (by linarith only [hmin_le] : 2 + min ((i - a).natAbs : ℝ) ((i - a_other).natAbs : ℝ) ≤ 2 + (K_hi : ℝ)) (by linarith only [hCB0])
    have hpow2 := Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) K_hi] : (1 : ℝ) ≤ 2 + (K_hi : ℝ)) hCB0_le
    rw [hBhi_def]
    calc (F.sec k).stepBound (orb i) ≤ C_B0 * (2 + (K_hi : ℝ)) ^ C_B0 := hsb.trans (mul_le_mul_of_nonneg_left hpow1 (by linarith only [hCB0]))
      _ ≤ C_B * (2 + (K_hi : ℝ)) ^ C_B := mul_le_mul hCB0_le hpow2 (by positivity) (by linarith only [hCB1])
  have hret_X : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_B) * (2 + min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ)) ^ (2 * C_B) := fun t => by
    refine (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans ?_
    have hs := hsb_X t
    have hmn : (0 : ℝ) ≤ min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + _) (by linarith only [hCB0_le, hCB1] : C_B0 ≤ 2 * C_B)
    calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + _) ^ C_B0 := by
          nlinarith only [hs, hCB0_le, Real.rpow_nonneg (by linarith only [hmn] : (0 : ℝ) ≤ 2 + _) C_B0]
      _ ≤ (2 * C_B) * (2 + _) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hD_sh := eucCompC_on_deep_boundary_of_out (by rw [← hκ_eq]; exact deg.hκ_pos) hcons ⟨X_off, fun _ => rfl⟩ hd_pos
    out_X s_sh (by
      conv_lhs => rw [← hκ_eq]
      dsimp only [X_off]; linarith only [hMX_8, hH_sh_ge, hMhi_MX, hMX4])
  have hsub_X_out := hsub_X k orb h (fun t => h t + X_off) e a a_other J goNeg_out
    (J - a).natAbs 0 v_J M_X (R_X + 1) out_X 0 s_sh (Nat.zero_le _)
    (by dsimp only [X_off]; linarith only [hMhi_sh, hH_sh_ge]) (by linarith only [hRX])
    (by
      dsimp only [X_off]
      have h1 : Real.log (R_X + 3) ≤ ((2 - lam) / 1000) * (h u_sh + (99 / 100 : ℝ) * x) := by
        rw [← hκ_eq]
        have hdiv := (div_le_iff₀ deg.hκ_pos).mp (by linarith only [hMhi_RX, hH_sh_ge] : Real.log (R_X + 3) / deg.κ ≤ h u_sh + (99 / 100 : ℝ) * x)
        nlinarith only [hdiv]
      calc (R_X + 1) + 1 ≤ R_X + 3 := by linarith only
        _ = Real.exp (Real.log (R_X + 3)) := (Real.exp_log (by linarith only [hRX])).symm
        _ ≤ Real.exp (((2 - lam) / 1000) * (h u_sh + (99 / 100 : ℝ) * x)) := Real.exp_le_exp.mpr h1)
    hd_pos hcons ⟨X_off, fun _ => rfl⟩ (fun t _ => hret_X t)
    (fun t ht => by
      have ha_eq : (if goNeg_out then J - ((J - a).natAbs : ℤ) else J + ((J - a).natAbs : ℤ)) = a := by
        cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_out ⊢ <;> omega
      simp only [Set.mem_Icc, ha_eq] at ht
      have hend := hend_X t (le_trans hax_sub.1 ht.1) (le_trans ht.2 hax_sub.2)
      have hmn : (0 : ℝ) ≤ min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hdiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hmn (4 / 5 : ℝ)) (by linarith only [hCB0]) hCB0_le
      dsimp only [X_off]; linarith only [hend, hdiv, hCB0_le])
    (fun j hj l hl => by
      obtain ⟨hdj, hdl, hdl_a⟩ := arm_step_mem_aux hord_out hj hl
      let dj := if goNeg_out then J - (j : ℤ) else J + (j : ℤ)
      let dl := if goNeg_out then J - (l : ℤ) else J + (l : ℤ)
      have hsh := hsh_out_law dj hdj.1 hdj.2 dl hdl.1 hdl.2
      have hlb : -C_B0 ≤ h dl + X_off := by
        dsimp only [X_off]; linarith only [neg_abs_le (h a + (99 / 100 : ℝ) * x), hh_a_min dl hdl_a.1 hdl_a.2, hh_a_abs]
      dsimp only [X_off] at hlb ⊢; nlinarith only [hlam1, hlam2, hCB0, hCB0_le, hsh, hlb])
    hgerm_n hd_a hd_a_other (fun w => eucCompC (deriv (out_X.u_arm u_sh) w)) hD_sh.1 hD_sh.2.1 hD_sh.2.2
  obtain ⟨L_blk_X, U_deep_X, hUdeep_diff, hUdeep_real, hUdeep_sh, hLX_phi, _, hUdeep_rem⟩ := hsub_X_out
  exact ⟨s_sh, L_blk_X, U_deep_X, hmid_len, hH_sh_ge, hH_sh_le, hmid_sb,
    by simpa only [← hκ_eq] using hUdeep_diff, by simpa only [← hκ_eq] using hUdeep_real,
    fun w hw => by
      have h1 := hUdeep_sh w (by simpa only [← hκ_eq] using hw)
      simpa only [Fin.val_zero, Nat.sub_zero, out_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self,
        show (0 : ℕ) ≠ s_sh.val from hssh_ne0.symm, ↓reduceIte] using h1,
    fun r' w hw => by
      have h1 := hLX_phi ⟨r'.val, by simp only [Fin.val_zero, Nat.sub_zero]; exact r'.isLt⟩ w (by simpa only [← hκ_eq] using hw)
      simpa only [Fin.val_zero, Nat.zero_add, ← hκ_eq] using h1,
    fun z hz => by rw [show R_X + 2 = R_X + 1 + 1 by ring]; simpa only [← hκ_eq] using (hUdeep_rem z hz).1⟩

private lemma build_lambda_X_inner_subchain {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x C_tr_in C_adj_in M_cut_in C_B0 C_B M_sh_in C_cnt_in C_tail_in : ℝ}
    {M_idx : ℕ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J o_this o_other : ℤ} {v_J : ℝ × ℝ} {goNeg_in : Bool}
    (deg : R22Degrees lam)
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2)
    (hCB0 : 1 ≤ C_B0) (hCB0_le : C_B0 ≤ C_B) (hCB1 : 1 ≤ C_B)
    (hx_pos : 0 < x) (hx_Msh : 6 * (M_sh_in + 1) < x)
    (hx_log2_15 : 6 * (Real.log 2 / (15 * deg.κ) + 1) < x)
    (hx_log2_1 : 6 * (Real.log 2 / deg.κ + 1) < x)
    (hd_pos : 0 < det2 (e J) v_J) (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_in : if goNeg_in then 0 < J else J < 0)
    (hox_sub : min o_this o_other ≤ min J 0 ∧ max J 0 ≤ max o_this o_other)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hh_in_nn : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ h t)
    (hsb_x : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B0 * (2 + min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ C_B0)
    (hend_x : ∀ t : ℤ, min o_this o_other ≤ t → t ≤ max o_this o_other →
      (min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤ x + h t)
    (hsh_in_law : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      h t ≤ 2 * h s + x / 12 + C_B0 ∧ x + h t ≤ lam * (x + h s) + C_B0)
    (hd_o : HasScaleTransferDisks F k orb o_this ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hd_o_other : HasScaleTransferDisks F k orb o_other ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hgerm_n : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧ (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1))
    (hsub_in : DeepArmSubchainShearProp F (2 * C_B) C_B 6 C_B lam ((M_idx + 1 : ℕ) : ℝ) C_B C_tr_in C_adj_in deg.q M_sh_in C_cnt_in C_tail_in) :
    ∃ (L_blk_in : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_in : ℂ → ℂ),
      DifferentiableOn ℂ U_in (ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6)))) ∧
      (∀ y : ℝ, |y| < Real.exp (2 * deg.κ * (x / 6)) → (U_in y).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))),
        IsFrameShearC (blockCompCLM (fun r' => L_blk_in r' z) out_in.numBlocks)
          (eucCompC (deriv (out_in.u_arm J) z)) (deriv (out_in.u_arm J) z)
          (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) z)) (deriv (out_in.u_arm 0) z) (U_in z)) ∧
      (∀ r' : Fin out_in.numBlocks, ∀ z ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))),
        let u_r := if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)
        let u_next := if goNeg_in then J - (out_in.idx ⟨r'.val + 1, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val + 1, by omega⟩ : ℤ)
        ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
          let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
          (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
          (∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (Φ i) U_disk) ∧
          (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
            ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
            Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
          ‖(out_in.u_arm u_r z).1‖ ^ 2 + ‖(out_in.u_arm u_r z).2‖ ^ 2 < rad ^ 2 ∧
          (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))), Φ u_next (out_in.u_arm u_r w) = out_in.u_arm u_next w) ∧
          L_blk_in r'.val z = fderiv ℂ (Φ u_next) (out_in.u_arm u_r z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        ‖taylorRemZero U_in deg.q z‖ ≤
          C_tail_in * (2 + x / 6) ^ 2 * 4 ^ (deg.q + 1) * Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * (x / 6))) := by
  have hκ_eq : deg.κ = (2 - lam) / 1000 := deg.hκ_eq
  have hh0 : h 0 = 0 := hcons.1
  have hret_x : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_B) * (2 + min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (2 * C_B) := fun t => by
    refine (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans ?_
    have hs := hsb_x t
    have hmn : (0 : ℝ) ≤ min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + _) (by linarith only [hCB0_le, hCB1] : C_B0 ≤ 2 * C_B)
    calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + _) ^ C_B0 := by
          nlinarith only [hs, hCB0_le, Real.rpow_nonneg (by linarith only [hmn] : (0 : ℝ) ≤ 2 + _) C_B0]
      _ ≤ (2 * C_B) * (2 + _) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hu_in_last : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]; cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
  have hlast_in_ne0 : out_in.numBlocks ≠ 0 := by
    intro h0; have : out_in.idx (Fin.last out_in.numBlocks) = 0 := by
      rw [show Fin.last out_in.numBlocks = 0 from Fin.ext (by simpa using h0), out_in.idx_zero]
    rw [hlast_in] at this; cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in <;> omega
  have hD_in := valleyAltCompC_inner_bounds hcons hlam2
    (by rw [← hκ_eq]; linarith only [hx_log2_15])
    hd_pos.ne' hord_in out_in hlast_in
  have hsub_in_out := hsub_in k orb h (fun t => h t + x / 6) e o_this o_other J goNeg_in
    J.natAbs 0 v_J M_cut_in 1 out_in 0 (Fin.last out_in.numBlocks) (Nat.zero_le _)
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; linarith only [hx_Msh]) zero_le_one
    (by
      dsimp only; rw [hu_in_last, hh0, zero_add]
      have h1 : Real.log 2 ≤ ((2 - lam) / 1000) * (x / 6) := by
        rw [← hκ_eq]
        have hdiv := (div_le_iff₀ deg.hκ_pos).mp (by linarith only [hx_log2_1] : Real.log 2 / deg.κ ≤ x / 6)
        nlinarith only [hdiv]
      calc (1 : ℝ) + 1 = Real.exp (Real.log 2) := by norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ ≤ Real.exp (((2 - lam) / 1000) * (x / 6)) := Real.exp_le_exp.mpr h1)
    hd_pos hcons ⟨x / 6, fun _ => rfl⟩ (fun t _ => hret_x t)
    (fun t ht => by
      have h0_eq : (if goNeg_in then J - (J.natAbs : ℤ) else J + (J.natAbs : ℤ)) = 0 := by
        cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
      simp only [Set.mem_Icc, h0_eq] at ht
      have hend := hend_x t (le_trans hox_sub.1 ht.1) (le_trans ht.2 hox_sub.2)
      have hmn : (0 : ℝ) ≤ min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hdiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hmn (4 / 5 : ℝ)) (by linarith only [hCB0]) hCB0_le
      have hnn : 0 ≤ h t := hh_in_nn t (by omega) (by omega)
      linarith only [hend, hdiv, hCB0_le, hnn])
    (fun j hj l hl => by
      obtain ⟨hdj, hdl, _⟩ := arm_step_mem_aux (a := 0) hord_in (by simpa [sub_zero] using hj) hl
      let dj := if goNeg_in then J - (j : ℤ) else J + (j : ℤ)
      let dl := if goNeg_in then J - (l : ℤ) else J + (l : ℤ)
      have hsh := hsh_in_law dj (by rw [min_comm]; exact hdj.1) (by rw [max_comm]; exact hdj.2) dl hdl.1 hdl.2
      exact (inner_arm_unified_shape_bound (x := x) (m := h dl + x / 6) (H_i := h dj + x / 6) (C := C_B)
        hlam1 hlam2 hx_pos.le (by linarith only [hsh.1, hCB0_le]) (by linarith only [hsh.2, hCB0_le])).1)
    hgerm_n hd_o hd_o_other (fun z => valleyAltCompC (e 0) (deriv (out_in.u_arm 0) z))
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; exact hD_in.1)
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; exact hD_in.2.1)
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; exact hD_in.2.2)
  obtain ⟨L_blk_in, U_in, hUin_diff, hUin_real, hUin_sh, hLin_phi, _, hUin_rem⟩ := hsub_in_out
  exact ⟨L_blk_in, U_in, by simpa only [hu_in_last, hh0, zero_add, ← hκ_eq] using hUin_diff,
    by simpa only [hu_in_last, hh0, zero_add, ← hκ_eq] using hUin_real,
    fun z hz => by
      have h1 := hUin_sh z (by simpa only [hu_in_last, hh0, zero_add, ← hκ_eq] using hz)
      simpa only [Fin.val_zero, Fin.val_last, Nat.sub_zero, out_in.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self,
        hu_in_last, show (0 : ℕ) ≠ out_in.numBlocks from hlast_in_ne0.symm, ↓reduceIte] using h1,
    fun r' z hz => by
      have h1 := hLin_phi ⟨r'.val, by simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]; exact r'.isLt⟩ z
        (by simpa only [hu_in_last, hh0, zero_add, ← hκ_eq] using hz)
      simpa only [Fin.val_zero, Nat.zero_add, hu_in_last, hh0, zero_add, ← hκ_eq] using h1,
    fun z hz => by rw [show (4 : ℝ) = 2 * (1 + 1) by norm_num]; simpa only [hu_in_last, hh0, zero_add, ← hκ_eq] using (hUin_rem z hz).1⟩

/-- Pointwise single-index assembly of `LambdaXAt` from the split-height subchain shear theorems
and `lambda_X_pointwise_assemble`. Factored out of `build_lambda_X_package` with explicit
`goNeg_out goNeg_in : Bool` parameters to keep elaboration lean and fast. -/
private lemma build_lambda_X_pointwise_step {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x C_tr_X C_adj_X M_X C_tr_in C_adj_in M_cut_in C_W C_B0 C_B R_X R_in M_hi B_hi
      M_sh_X M_sh_in C_cnt_X C_cnt_in C_tail_X C_tail_in : ℝ}
    {K_fix K_hi M_idx : ℕ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J a a_other o_this o_other : ℤ} {v_J : ℝ × ℝ} {goNeg_out goNeg_in : Bool}
    (deg : R22Degrees lam)
    (out_X : DeepArmMotionOutput F k orb (fun t => h t + (99 / 100 : ℝ) * x) J goNeg_out
      (J - a).natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_X C_adj_X M_X)
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ} {R_out : ℕ → ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2)
    (hRX : 1 ≤ R_X) (hRin : 0 < R_in) (hRout0 : 0 < R_out 0)
    (hCB0 : 1 ≤ C_B0) (hCB0_le : C_B0 ≤ C_B) (hCB1 : 1 ≤ C_B)
    (hBhi : 1 ≤ B_hi) (hBhi_def : B_hi = C_B * (2 + (K_hi : ℝ)) ^ C_B)
    (hKhi_ge : (C_B * (2 * M_hi + C_B)) ^ (5 / 4 : ℝ) ≤ (K_hi : ℝ))
    (hMX4 : 4 ≤ M_X) (hMhi_MX : M_X ≤ M_hi) (hMhi_sh : M_sh_X ≤ M_hi)
    (hMhi_RX : Real.log (R_X + 3) / deg.κ + 1 ≤ M_hi)
    (hCtailX : 1 ≤ C_tail_X) (hCtailIn : 1 ≤ C_tail_in)
    (hx_3M : 3 * M_hi + 2 < x) (hx_Msh : 6 * (M_sh_in + 1) < x)
    (hx_log2_15 : 6 * (Real.log 2 / (15 * deg.κ) + 1) < x)
    (hx_log2_1 : 6 * (Real.log 2 / deg.κ + 1) < x)
    (hx_RX : 2 * Real.log (R_X + 2) + 4 < x)
    (hx_det : Real.log 4 / ((15 / 6 : ℝ) * deg.κ) + 1 < x)
    (hpoly_in : (2 + x / 6) ^ 2 * Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * (x / 6)) ≤ 1)
    (hhalf_X : ∀ m' : ℝ, M_hi ≤ m' → m' / 2 ≤ m' - 2 - C_adj_X * Real.log (2 + m'))
    (hd_pos : 0 < det2 (e J) v_J) (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_out : if goNeg_out then a < J else J < a)
    (hord_in : if goNeg_in then 0 < J else J < 0)
    (hJ_other : K_hi < (J - a_other).natAbs)
    (hside_other : if goNeg_out then J ≤ a_other else a_other ≤ J)
    (hax_sub : min a a_other ≤ min J a ∧ max J a ≤ max a a_other)
    (hox_sub : min o_this o_other ≤ min J 0 ∧ max J 0 ≤ max o_this o_other)
    (hK_eq : (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix)
    (hu_last_eq : (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
      else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = inwardDate a goNeg_out K_fix)
    (hH_last_ge : M_X / 2 ≤ h (inwardDate a goNeg_out K_fix) + (99 / 100 : ℝ) * x)
    (hH_last_le : h (inwardDate a goNeg_out K_fix) + (99 / 100 : ℝ) * x ≤ M_X)
    (hMX_8 : Real.log 8 / (15 * deg.κ) + 1 ≤ M_X / 2)
    (hMX_RX : Real.log (R_X + 3) / (2 * deg.κ) + 1 ≤ M_X / 2)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hu_in : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm (inwardDate a goNeg_out K_fix) w) < R_in / 2)
    (hh_in_nn : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ h t)
    (hh_a_abs : |h a + (99 / 100 : ℝ) * x| ≤ C_B0)
    (hh_a_min : ∀ t : ℤ, min J a ≤ t → t ≤ max J a → h a ≤ h t)
    (hsb_X : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B0 * (2 + min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ)) ^ C_B0)
    (hsb_x : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B0 * (2 + min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ C_B0)
    (hend_X : ∀ t : ℤ, min a a_other ≤ t → t ≤ max a a_other →
      (min ((t - a).natAbs : ℝ) ((t - a_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤
        (99 / 100 : ℝ) * x + h t)
    (hend_x : ∀ t : ℤ, min o_this o_other ≤ t → t ≤ max o_this o_other →
      (min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤ x + h t)
    (hsh_out_law : ∀ t : ℤ, min J a ≤ t → t ≤ max J a → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      (99 / 100 : ℝ) * x + h t ≤ lam * ((99 / 100 : ℝ) * x + h s) + C_B0)
    (hsh_in_law : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      h t ≤ 2 * h s + x / 12 + C_B0 ∧ x + h t ≤ lam * (x + h s) + C_B0)
    (hd_a : HasScaleTransferDisks F k orb a ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hd_a_other : HasScaleTransferDisks F k orb a_other ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hd_o : HasScaleTransferDisks F k orb o_this ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hd_o_other : HasScaleTransferDisks F k orb o_other ((M_idx + 1 : ℕ) : ℝ) C_B)
    (hgerm_full : ∀ t : ℤ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      0 < Bz ∧ DifferentiableOn ℂ (centeredSectionLiftStep F k (orb t)) U_r ∧
      (∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k (orb t)) ζ = 1) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ (centeredSectionLiftStep F k (orb t)) ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (centeredSectionLiftStep F k (orb t) (u, v)).1.im = 0 ∧
        (centeredSectionLiftStep F k (orb t) (u, v)).2.im = 0))
    (hgerm_n : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧ (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1))
    (hBz_bd : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)),
      let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)
      norm2C ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w - ofReal2 W_z) ≤
        Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
      norm2C ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w) ≤
        C_W * (2 + x) ^ C_W + 1)
    (hΨ_id : Ψ K_fix = id)
    (hΨ_diff : ∀ j ≤ K_fix, DifferentiableOn ℂ (Ψ j) (ball ((0 : ℂ), (0 : ℂ)) R_in))
    (hΨ_0 : ∀ j ≤ K_fix, Ψ j (0, 0) = (0, 0))
    (hΨ_bd : ∀ j ≤ K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ j ζ‖ < R_out j)
    (hΨ_real : ∀ j ≤ K_fix, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
      (Ψ j (u, v)).1.im = 0 ∧ (Ψ j (u, v)).2.im = 0)
    (hΨ_det : ∀ j ≤ K_fix, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ j) ζ = 1)
    (hΨ_step : ∀ j < K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
      if goNeg_out then centeredSectionLiftStep F k (orb (inwardDate a true j)) (Ψ j ζ) = Ψ (j + 1) ζ
      else Ψ j ζ = centeredSectionLiftStep F k (orb (inwardDate a false (j + 1))) (Ψ (j + 1) ζ))
    (hF_term_diff : ∀ j < K_fix, DifferentiableOn ℂ
      (centeredSectionLiftStep F k (orb (if goNeg_out then inwardDate a true j else inwardDate a false (j + 1))))
      (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg_out then j else j + 1) + 1)))
    (hsub_X : DeepArmSubchainShearProp F (2 * C_B) C_B 1 (2 * C_B) lam ((M_idx + 1 : ℕ) : ℝ) C_B C_tr_X C_adj_X deg.q M_sh_X C_cnt_X C_tail_X)
    (hsub_in : DeepArmSubchainShearProp F (2 * C_B) C_B 6 C_B lam ((M_idx + 1 : ℕ) : ℝ) C_B C_tr_in C_adj_in deg.q M_sh_in C_cnt_in C_tail_in) :
    let X_off := (99 / 100 : ℝ) * x
    let s_X := Real.exp (x / 6 - X_off)
    let M_Ψ := max 1 (32 * R_out 0 / R_in)
    let c_min := (32 * M_Ψ * Real.exp M_X)⁻¹
    let M_V := max 1 (32 * R_out 0); let M_V' := max 1 (256 * R_out 0)
    let r_X := min (1 / 4) (c_min ^ 2 / (16 * M_V * M_V'))
    let M_D := 2 * M_V / c_min ^ 2
    let M_mid := 2 * (4 * Real.exp M_X) * (4 * (2 * B_hi) ^ K_hi * (4 * Real.exp (2 * M_hi)))
    let M_term := 2 * M_D * (M_Ψ * (4 * Real.exp M_X))
    let M_lam_rem :=
      C_tail_in * 4 ^ (deg.q + 1) * (2 * (R_X + 1)) ^ (deg.q + 1) +
      C_tail_X * (2 + 2 * M_hi) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) +
      (M_mid + M_term) * (1 + ((deg.q + 1 : ℕ) : ℝ) * (4 / r_X) ^ deg.q * (R_X + 1) ^ deg.q)
    let u_last := inwardDate a goNeg_out K_fix
    let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
    let u_X_a := fun w => Ψ 0 (out_X.u_arm u_last w)
    let X_a_X := deriv u_X_a
    let D_a_X := fun w => eucCompC (X_a_X w)
    let Z_in_X := fun w => out_in.u_arm 0 ((s_X : ℂ) * w)
    let B_z_X := fun w => (Real.exp X_off : ℂ) • deriv Z_in_X w
    let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)
    ∃ (L_aJ_X L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (lam_X : ℂ → ℂ),
      let T_az_X := fun w => (L_Jz_X w).comp (L_aJ_X w)
      (∀ i ∈ Set.Icc (min J a) (max J a),
        DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0) ∧
        ∀ y : ℝ, |y| < R_X + 1 → (γ i y).1.im = 0 ∧ (γ i y).2.im = 0) ∧
      (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
        γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) ∧
      DifferentiableOn ℂ lam_X (openBox R_X r_X) ∧
      (∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0) ∧
      (∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X deg.q w‖ ≤ M_lam_rem) ∧
      (∀ w ∈ closedBall (0 : ℂ) R_X,
        norm2C (B_z_X w - ofReal2 W_z) ≤ Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
        norm2C (B_z_X w) ≤ C_W * (2 + x) ^ C_W + 1) ∧
      (∀ w ∈ openBox R_X r_X,
        norm2C (D_a_X w) ≤ M_D ∧
        Step3.det2C (D_a_X w) (X_a_X w) = 1 ∧
        Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 ∧
        T_az_X w (X_a_X w) = deriv Z_in_X w ∧
        (Real.exp (-X_off) : ℂ) • T_az_X w (D_a_X w) =
          ((Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0)) +
          (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • B_z_X w) ∧
        (if goNeg_out then
          blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
            (γ (a + (s : ℤ)) w)) (J - a).toNat = L_aJ_X w
        else
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (γ (J + (s : ℤ)) w)) (a - J).toNat).comp (L_aJ_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
        (if goNeg_in then
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
            (out_in.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat).comp (L_Jz_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (out_in.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat)) := by
  intro X_off s_X M_Ψ c_min M_V M_V' r_X M_D M_mid M_term M_lam_rem u_last γ u_X_a X_a_X D_a_X Z_in_X B_z_X W_z
  have hx_pos : 0 < x := by linarith only [hx_3M, hMhi_MX, hMX4]
  have hhJ_nn : 0 ≤ h J := hh_in_nn J (min_le_right 0 J) (le_max_right 0 J)
  obtain ⟨s_sh, L_blk_X, U_deep_X, hmid_len, hH_sh_ge, hH_sh_le, hmid_sb,
    hUdeep_diff, hUdeep_real, hUdeep_sh, hLX_phi, hUdeep_rem⟩ :=
    build_lambda_X_outer_subchain (M_idx := M_idx) (B_hi := B_hi) (K_hi := K_hi) (a_other := a_other)
      deg out_X hlam1 hlam2 hRX hCB0 hCB0_le hCB1 hBhi_def hKhi_ge hMX4 hMhi_MX hMhi_sh hMhi_RX
      hx_3M hhalf_X hd_pos hcons hord_out hJ_other hside_other hax_sub hu_last_eq hH_last_le hMX_8
      hhJ_nn hh_a_abs hh_a_min hsb_X hend_X hsh_out_law hd_a hd_a_other hgerm_n hsub_X
  obtain ⟨L_blk_in, U_in, hUin_diff, hUin_real, hUin_sh, hLin_phi, hUin_rem⟩ :=
    build_lambda_X_inner_subchain (M_idx := M_idx) (o_this := o_this) (o_other := o_other)
      deg out_in hlam1 hlam2 hCB0 hCB0_le hCB1 hx_pos hx_Msh hx_log2_15 hx_log2_1
      hd_pos hcons hord_in hox_sub hlast_in hh_in_nn hsb_x hend_x hsh_in_law hd_o hd_o_other hgerm_n hsub_in
  have hlog2_nn : 0 ≤ Real.log (R_X + 2) := Real.log_nonneg (by linarith only [hRX])
  have hsX_R : Real.exp (x / 6 - X_off) * (R_X + 1) ≤ 1 := by
    have hlog : Real.log (R_X + 1) ≤ -(x / 6 - X_off) := by
      have h1 : Real.log (R_X + 1) ≤ Real.log (R_X + 2) := Real.log_le_log (by linarith only [hRX]) (by linarith only)
      dsimp only [X_off]; linarith only [h1, hlog2_nn, hx_RX]
    calc Real.exp (x / 6 - X_off) * (R_X + 1)
        = Real.exp (x / 6 - X_off + Real.log (R_X + 1)) := by rw [Real.exp_add, Real.exp_log (by linarith only [hRX])]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hlog])
      _ = 1 := Real.exp_zero
  have hin_rad2 : 2 ≤ Real.exp (2 * deg.κ * (x / 6)) := by
    have h1 : Real.log 2 ≤ 2 * deg.κ * (x / 6) := by
      have hdiv := (div_le_iff₀ deg.hκ_pos).mp (by linarith only [hx_log2_1] : Real.log 2 / deg.κ ≤ x / 6)
      nlinarith only [hdiv, Real.log_pos one_lt_two]
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr h1
  have hBz_rad : Real.exp (x / 100) * (R_X + 1) ≤ Real.exp ((5 / 6 : ℝ) * x) := by
    have hlog : Real.log (R_X + 1) ≤ (5 / 6 : ℝ) * x - x / 100 := by
      have h1 : Real.log (R_X + 1) ≤ Real.log (R_X + 2) := Real.log_le_log (by linarith only [hRX]) (by linarith only)
      linarith only [h1, hlog2_nn, hx_RX]
    rw [← Real.exp_log (by linarith only [hRX] : (0 : ℝ) < R_X + 1), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hlog])
  have hdet_small : 2 * Real.exp (-(15 / 6 : ℝ) * deg.κ * x) < 1 / 2 := by
    have hκ_pos := deg.hκ_pos
    have h1 : Real.log 4 < (15 / 6 : ℝ) * deg.κ * x := by
      have hdiv := (div_lt_iff₀ (show 0 < (15 / 6 : ℝ) * deg.κ by positivity)).mp (by linarith only [hx_det] : Real.log 4 / ((15 / 6 : ℝ) * deg.κ) < x)
      nlinarith only [hdiv]
    have h2 : (4 : ℝ) < Real.exp ((15 / 6 : ℝ) * deg.κ * x) := by
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_lt_exp.mpr h1
    rw [show -(15 / 6 : ℝ) * deg.κ * x = -((15 / 6 : ℝ) * deg.κ * x) by ring, Real.exp_neg]
    have h3 : (Real.exp ((15 / 6 : ℝ) * deg.κ * x))⁻¹ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
    linarith only [h3]
  have hUin_tail : C_tail_in * (2 + x / 6) ^ 2 * 4 ^ (deg.q + 1) *
      Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * (x / 6)) ≤ C_tail_in * 4 ^ (deg.q + 1) := by
    calc _ = (C_tail_in * 4 ^ (deg.q + 1)) * ((2 + x / 6) ^ 2 * Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * (x / 6))) := by ring
      _ ≤ (C_tail_in * 4 ^ (deg.q + 1)) * 1 := mul_le_mul_of_nonneg_left hpoly_in (by positivity)
      _ = C_tail_in * 4 ^ (deg.q + 1) := mul_one _
  exact lambda_X_pointwise_assemble deg out_X s_sh out_in
    hRX hRin hRout0 hBhi hMX4 hMhi_MX hCtailX hCtailIn hx_pos hd_pos hcons
    hord_out hord_in hK_eq hu_last_eq hmid_len hH_last_ge hH_last_le hH_sh_ge hH_sh_le
    hMX_8 hMX_RX hlast_in hsX_R (lt_of_le_of_lt hsX_R (by linarith only [hin_rad2])) hin_rad2 hUin_tail hBz_bd hBz_rad hdet_small
    hu_in hmid_sb hgerm_full hΨ_id hΨ_diff hΨ_0 hΨ_bd hΨ_real hΨ_det hΨ_step hF_term_diff
    hUdeep_diff hUdeep_real hUdeep_sh hLX_phi hUdeep_rem
    hUin_diff hUin_real hUin_sh hLin_phi hUin_rem

/-- Combines `build_X_arm_subseq`, `inner_arm_B_z_bounds`, `exists_split_boundary_at_height`,
`deepArm_subchain_shear_data`, and `lambda_X_pointwise_assemble` to produce a sub-subsequence
`σ = ψ ∘ φ` along which `LambdaXAt` holds eventually with uniform constants `(r_X, M_D, M_lam_rem)`. -/
theorem build_lambda_X_package {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    {R_X : ℝ} (hRX : 1 ≤ R_X) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (S_a : ConvergingExteriorSeq F)
        (r_X M_D M_lam_rem C_tr_X C_adj_X M_X C_tr_in C_adj_in M_cut_in C_W C_B R_in : ℝ)
        (K_fix : ℕ) (Ψ : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ) (R_out : ℕ → ℝ),
        S_a.D_plus = D_plus ∧ S_a.D_minus = D_minus ∧
        S_a.ks = (fun m => ks (T.sub (ψ (φ m)))) ∧
        S_a.orb = (fun m => T.mainOrb (ψ (φ m)) r c ω) ∧
        S_a.o_ext = (fun m => a_n (ψ (φ m))) ∧
        S_a.inwardFwd = goNeg_out ∧
        0 < r_X ∧ r_X ≤ 1 / 4 ∧ 0 ≤ M_D ∧ 0 ≤ M_lam_rem ∧
        1 ≤ C_tr_X ∧ 1 ≤ C_adj_X ∧ 4 ≤ M_X ∧
        1 ≤ C_tr_in ∧ 1 ≤ C_adj_in ∧ 2 ≤ M_cut_in ∧ 1 ≤ C_W ∧ 1 ≤ C_B ∧
        0 < R_in ∧ 1 ≤ K_fix ∧
        (∀ j ≤ K_fix, 0 < R_out j) ∧ (∀ m, Ψ m K_fix = id) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, DifferentiableOn ℂ (Ψ m j) (ball ((0 : ℂ), (0 : ℂ)) R_in)) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, Ψ m j (0, 0) = (0, 0)) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ m j ζ‖ < R_out j) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
          (Ψ m j (u, v)).1.im = 0 ∧ (Ψ m j (u, v)).2.im = 0) ∧
        (∀ j ≤ K_fix, ∀ᶠ m in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ m j) ζ = 1) ∧
        (∀ j < K_fix, ∀ᶠ m in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
          if goNeg_out then
            centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) true j)) (Ψ m j ζ) = Ψ m (j + 1) ζ
          else
            Ψ m j ζ = centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) false (j + 1))) (Ψ m (j + 1) ζ)) ∧
        ∀ᶠ m in atTop, LambdaXAt T deg ω r c isP R_X r_X M_D M_lam_rem C_tr_X C_adj_X M_X
          C_tr_in C_adj_in M_cut_in C_W R_in K_fix (Ψ m) (ψ (φ m)) := by
  intro a_n goNeg_out
  let J_n : ℕ → ℤ := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
  let v_n : ℕ → ℝ × ℝ := fun n => if isP then T.axisP n ω else T.axisQ n ω
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  have hκ_eq : deg.κ = (2 - T.lam) / 1000 := deg.hκ_eq
  obtain ⟨φ, hφ, S_a, C_tr_X, C_adj_X, M_X, C_B_X, R_in, K_fix, Ψ, R_out,
    hSa_Dp, hSa_Dm, hSa_ks, hSa_orb, hSa_o, hSa_fwd,
    hCtr_X1, hCadj_X1, hMX4, hCBX1, hRin_pos, hK_ge1, hMX_8, hMX_RX,
    hRout_pos, hΨ_id, hΨ_diff, _, hΨ_0, hΨ_bd, hΨ_real, hΨ_det, hΨ_step, houtX_ev⟩ :=
    build_X_arm_subseq hSplit hC T hks_pos hks_lim hDp hDm hω deg hr hc isP hRX hψ
  let σ : ℕ → ℕ := fun m => ψ (φ m)
  have hσ : StrictMono σ := hψ.comp hφ
  obtain ⟨C_W, C_tr_in, C_adj_in, M_cut_in, Z_in_seq, hCW1, hCtr_in1, hCadj_in1, hMcut_in2, hinner_ev⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω hr hc isP
  obtain ⟨C_B0, _, n₀, hCB0, _, hlaw⟩ := hω.array_laws
  let C_B := max C_B_X C_B0
  have hCB1 : 1 ≤ C_B := le_trans hCBX1 (le_max_left _ _)
  have hCB0_le : C_B0 ≤ C_B := le_max_right _ _
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  have hqκ_3 : 3 < ((deg.q + 1 : ℕ) : ℝ) * ((2 - T.lam) / 1000) := by push_cast; rw [← hκ_eq]; linarith [deg.hqκ]
  obtain ⟨M_sh_X, C_cnt_X, C_tail_X, _, _, hCtailX1, hsub_X⟩ :=
    deepArm_subchain_shear_data (C_s := 2 * C_B) (C_e := C_B) (K_end := 1) (C_sh := 2 * C_B)
      (lam := T.lam) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (m_disk_cut := C_B)
      (C_tr := C_tr_X) (C_adj := C_adj_X) (q := deg.q)
      (by linarith) hCB1 le_rfl (by linarith) T.lam_ge_one T.lam_lt_two hW1 hCtr_X1 hCadj_X1 hqκ_3
  obtain ⟨M_sh_in, C_cnt_in, C_tail_in, _, _, hCtailIn1, hsub_in⟩ :=
    deepArm_subchain_shear_data (C_s := 2 * C_B) (C_e := C_B) (K_end := 6) (C_sh := C_B)
      (lam := T.lam) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (m_disk_cut := C_B)
      (C_tr := C_tr_in) (C_adj := C_adj_in) (q := deg.q)
      (by linarith) hCB1 (by norm_num) (by linarith) T.lam_ge_one T.lam_lt_two hW1 hCtr_in1 hCadj_in1 hqκ_3
  obtain ⟨M_half_X, _, hhalf_X⟩ := exists_log_half_threshold hCadj_X1
  let M_hi : ℝ := max M_X (max M_sh_X (max M_half_X (Real.log (R_X + 3) / deg.κ + 1))) + 1
  have hMhi_MX : M_X ≤ M_hi := le_trans (le_max_left _ _) (by dsimp [M_hi]; linarith)
  have hMhi_sh : M_sh_X ≤ M_hi := le_trans (le_max_of_le_right (le_max_left _ _)) (by dsimp [M_hi]; linarith)
  have hMhi_half : M_half_X ≤ M_hi := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (by dsimp [M_hi]; linarith)
  have hMhi_RX : Real.log (R_X + 3) / deg.κ + 1 ≤ M_hi :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) (by dsimp [M_hi]; linarith)
  let K_hi : ℕ := Nat.ceil ((C_B * (2 * M_hi + C_B)) ^ (5 / 4 : ℝ)) + 1
  have hKhi_ge : (C_B * (2 * M_hi + C_B)) ^ (5 / 4 : ℝ) ≤ (K_hi : ℝ) := by
    dsimp [K_hi]; push_cast; linarith [Nat.le_ceil ((C_B * (2 * M_hi + C_B)) ^ (5 / 4 : ℝ))]
  let B_hi : ℝ := C_B * (2 + (K_hi : ℝ)) ^ C_B
  have hBhi1 : 1 ≤ B_hi := by
    dsimp [B_hi]
    have hpow : (1 : ℝ) ≤ (2 + (K_hi : ℝ)) ^ C_B := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_hi]) (by linarith)
    nlinarith [hCB1, hpow]
  let M_Ψ : ℝ := max 1 (32 * R_out 0 / R_in)
  let c_min : ℝ := (32 * M_Ψ * Real.exp M_X)⁻¹
  let M_V : ℝ := max 1 (32 * R_out 0); let M_V' : ℝ := max 1 (256 * R_out 0)
  let r_X : ℝ := min (1 / 4) (c_min ^ 2 / (16 * M_V * M_V'))
  let M_D : ℝ := 2 * M_V / c_min ^ 2
  let M_mid : ℝ := 2 * (4 * Real.exp M_X) * (4 * (2 * B_hi) ^ K_hi * (4 * Real.exp (2 * M_hi)))
  let M_term : ℝ := 2 * M_D * (M_Ψ * (4 * Real.exp M_X))
  let M_lam_rem : ℝ :=
    C_tail_in * 4 ^ (deg.q + 1) * (2 * (R_X + 1)) ^ (deg.q + 1) +
    C_tail_X * (2 + 2 * M_hi) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) +
    (M_mid + M_term) * (1 + ((deg.q + 1 : ℕ) : ℝ) * (4 / r_X) ^ deg.q * (R_X + 1) ^ deg.q)
  have hRout0 : 0 < R_out 0 := hRout_pos 0 (Nat.zero_le _)
  have hcmin_pos : 0 < c_min := by dsimp [c_min, M_Ψ]; positivity
  have hrX_pos : 0 < r_X := lt_min (by norm_num) (by dsimp [M_V, M_V']; positivity)
  have hrX_le : r_X ≤ 1 / 4 := min_le_left _ _
  have hMD_nn : 0 ≤ M_D := by dsimp [M_D, M_V]; positivity
  have hMlam_nn : 0 ≤ M_lam_rem := by dsimp [M_lam_rem, M_mid, M_term]; positivity
  have hF_term_ev : ∀ᶠ m in atTop, ∀ j < K_fix,
      DifferentiableOn ℂ (centeredSectionLiftStep F (S_a.ks m)
        (S_a.orb m (if goNeg_out then inwardDate (S_a.o_ext m) true j else inwardDate (S_a.o_ext m) false (j + 1))))
        (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg_out then j else j + 1) + 1)) := by
    have hfin : ∀ j ∈ Finset.range K_fix, ∀ᶠ m in atTop,
        DifferentiableOn ℂ (centeredSectionLiftStep F (S_a.ks m)
          (S_a.orb m (if goNeg_out then inwardDate (S_a.o_ext m) true j else inwardDate (S_a.o_ext m) false (j + 1))))
          (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg_out then j else j + 1) + 1)) := fun j hj => by
      have hj_lt : j < K_fix := Finset.mem_range.mp hj
      let idx_j : ℕ := if goNeg_out then j else j + 1
      have hidx_le : idx_j ≤ K_fix := by dsimp only [idx_j]; split_ifs <;> omega
      have hfast := inward_fast_state_converges S_a idx_j
      have hgl := (centered_germ_limit_eventually F S_a.hks_pos S_a.hks_lim S_a.hDp S_a.hDm S_a.hs₀ S_a.hs₀_le
        (S_a.horb_good.mono fun m hm => hm _) hfast.1 hfast.2.1 hfast.2.2.1 hfast.2.2.2).2.2
        (R_out idx_j + 1) (by linarith [hRout_pos idx_j hidx_le])
      exact hgl.mono fun m hm => by
        have hdate : inwardDate (S_a.o_ext m) S_a.inwardFwd idx_j =
            if goNeg_out then inwardDate (S_a.o_ext m) true j else inwardDate (S_a.o_ext m) false (j + 1) := by
          rw [hSa_fwd]
          rcases Bool.eq_false_or_eq_true isP with hi | hi <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
            simp [goNeg_out, idx_j, hi, hpl]
        rw [hdate] at hm; exact hm.1
    exact (Filter.eventually_all_finset (Finset.range K_fix)).mpr hfin |>.mono fun m hm j hj => hm j (Finset.mem_range.mpr hj)
  have hΨ_all_ev : ∀ᶠ m in atTop,
      (∀ j ≤ K_fix, DifferentiableOn ℂ (Ψ m j) (ball ((0 : ℂ), (0 : ℂ)) R_in)) ∧
      (∀ j ≤ K_fix, Ψ m j (0, 0) = (0, 0)) ∧
      (∀ j ≤ K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ m j ζ‖ < R_out j) ∧
      (∀ j ≤ K_fix, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
        (Ψ m j (u, v)).1.im = 0 ∧ (Ψ m j (u, v)).2.im = 0) ∧
      (∀ j ≤ K_fix, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ m j) ζ = 1) ∧
      (∀ j < K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
        if goNeg_out then centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) true j)) (Ψ m j ζ) = Ψ m (j + 1) ζ
        else Ψ m j ζ = centeredSectionLiftStep F (S_a.ks m) (S_a.orb m (inwardDate (S_a.o_ext m) false (j + 1))) (Ψ m (j + 1) ζ)) := by
    have h1 := (Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr fun j hj => hΨ_diff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h2 := (Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr fun j hj => hΨ_0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h3 := (Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr fun j hj => hΨ_bd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h4 := (Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr fun j hj => hΨ_real j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h5 := (Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr fun j hj => hΨ_det j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h6 := (Filter.eventually_all_finset (Finset.range K_fix)).mpr fun j hj => hΨ_step j (Finset.mem_range.mp hj)
    filter_upwards [h1, h2, h3, h4, h5, h6] with m hm1 hm2 hm3 hm4 hm5 hm6
    exact ⟨fun j hj => hm1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      fun j hj => hm2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      fun j hj => hm3 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      fun j hj => hm4 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      fun j hj => hm5 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      fun j hj => hm6 j (Finset.mem_range.mpr hj)⟩
  have hks_nhds : Tendsto (fun m => ks (T.sub (σ m))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hks_lim.comp (T.strictMono_sub.comp hσ).tendsto_atTop) (Eventually.of_forall fun m => hks_pos _)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hx_top : Tendsto (fun m => T.x_off (σ m) ω) atTop atTop := (goodOmega_x_off_top hω).1.comp hσ.tendsto_atTop
  have hdist_both := dist_peak_ext_X_tendsto_atTop T hω hr hc
  have hdist_other : Tendsto (fun m =>
      ((if isP then T.dateQ (σ m) r c ω else T.dateP (σ m) r c ω) -
        (if isP then T.extQ_X (σ m) r c ω else T.extP_X (σ m) r c ω)).natAbs) atTop atTop := by
    cases isP; exact hdist_both.1.comp hσ.tendsto_atTop; exact hdist_both.2.comp hσ.tendsto_atTop
  let X_thr : ℝ := max (3 * M_hi + 2) (max (6 * (M_sh_in + 1)) (max (6 * (Real.log 2 / (15 * deg.κ) + 1))
    (max (6 * (Real.log 2 / deg.κ + 1)) (max (2 * Real.log (R_X + 2) + 4)
      (Real.log 4 / ((15 / 6 : ℝ) * deg.κ) + 1)))))
  refine ⟨φ, hφ, S_a, r_X, M_D, M_lam_rem, C_tr_X, C_adj_X, M_X, C_tr_in, C_adj_in, M_cut_in, C_W, C_B, R_in,
    K_fix, Ψ, R_out, hSa_Dp, hSa_Dm, hSa_ks, hSa_orb, hSa_o, hSa_fwd,
    hrX_pos, hrX_le, hMD_nn, hMlam_nn, hCtr_X1, hCadj_X1, hMX4, hCtr_in1, hCadj_in1, hMcut_in2, hCW1, hCB1,
    hRin_pos, hK_ge1, hRout_pos, hΨ_id, hΨ_diff, hΨ_0, hΨ_bd, hΨ_real, hΨ_det, hΨ_step, ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop n₀), houtX_ev,
    hσ.tendsto_atTop.eventually hinner_ev, hks_nhds.eventually hgerms,
    hks_nhds.eventually F.sectionLiftStep_holo_det_one.1, hF_term_ev, hΨ_all_ev,
    hx_top.eventually (eventually_gt_atTop X_thr),
    hx_top.eventually (poly_exp_decay_eventually (κ := deg.κ) deg.q (by push_cast; linarith [deg.hqκ])),
    hdist_other.eventually (eventually_gt_atTop K_hi)] with
    m hn houtX hin hg hdet1 hFterm hΨm hx_big hpoly_in hdist_gt
  let n := σ m; let k := ks (T.sub n); let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let x := T.x_off n ω
  let a_other := if isP then T.extQ_X n r c ω else T.extP_X n r c ω
  let o_this := if isP then T.extP_x n r c ω else T.extQ_x n r c ω
  let o_other := if isP then T.extQ_x n r c ω else T.extP_x n r c ω
  have hSa_ks_m : S_a.ks m = k := congrFun hSa_ks m
  have hSa_orb_m : S_a.orb m = orb := congrFun hSa_orb m
  have hSa_o_m : S_a.o_ext m = a_n n := congrFun hSa_o m
  have hL := hlaw n hn; have hrc := hL.2.2.2.2.2.2.2.2.2 r hr c hc
  have hcons := hrc.1; have hord := hrc.2.2.1
  have hx_3M : 3 * M_hi + 2 < x := lt_of_le_of_lt (le_max_left _ _) hx_big
  have hx_Msh : 6 * (M_sh_in + 1) < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx_big
  have hx_log2_15 : 6 * (Real.log 2 / (15 * deg.κ) + 1) < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx_big
  have hx_log2_1 : 6 * (Real.log 2 / deg.κ + 1) < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx_big
  have hx_RX : 2 * Real.log (R_X + 2) + 4 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hx_big
  have hx_det : Real.log 4 / ((15 / 6 : ℝ) * deg.κ) + 1 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hx_big
  have hord_all : (if goNeg_out then a_n n < J_n n else J_n n < a_n n) ∧
      (if goNeg_in then 0 < J_n n else J_n n < 0) ∧
      K_hi < (J_n n - a_other).natAbs ∧
      (if goNeg_out then J_n n ≤ a_other else a_other ≤ J_n n) ∧
      (min (a_n n) a_other ≤ min (J_n n) (a_n n) ∧ max (J_n n) (a_n n) ≤ max (a_n n) a_other) ∧
      (min o_this o_other ≤ min (J_n n) 0 ∧ max (J_n n) 0 ≤ max o_this o_other) := by
    dsimp only [n, J_n, a_n, a_other, o_this, o_other, goNeg_out, goNeg_in] at hord ⊢
    rcases Bool.eq_false_or_eq_true isP with hi | hi <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hi, hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord hdist_gt ⊢ <;> omega
  have hd_pos : 0 < det2 (e (J_n n)) (v_n n) := by
    have h1 : 1 / Real.sqrt 2 ≤ det2 (e (J_n n)) (v_n n) := by dsimp [J_n, v_n]; cases isP; exact hrc.2.2.2.2.2.2.1; exact hrc.2.2.2.2.2.1
    linarith [div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)]
  obtain ⟨out_X, hK_eq, hu_last_eq, hH_last_ge, hH_last_le, hu_in_m, hdeep_small⟩ := houtX
  obtain ⟨_, _, _, _, _, hBz_raw, _, out_in, hlast_in, hZin_eq⟩ := hin
  have hBz_bd_m : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)),
      let W_z := matApp (transferMat (F.sec k).returnDeriv orb (J_n n) 0) ((Real.exp (-(h (J_n n))) / det2 (e (J_n n)) (v_n n)) • v_n n)
      norm2C ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w - ofReal2 W_z) ≤
        Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
      norm2C ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w) ≤
        C_W * (2 + x) ^ C_W + 1 := fun w hw => by
    have h1 := hBz_raw w hw
    have hfun : Z_in_seq n = fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) := funext hZin_eq
    rw [hfun] at h1; rw [hκ_eq]; exact h1
  have hgerm_full : ∀ t : ℤ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      0 < Bz ∧ DifferentiableOn ℂ (centeredSectionLiftStep F k (orb t)) U_r ∧
      (∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k (orb t)) ζ = 1) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ (centeredSectionLiftStep F k (orb t)) ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (centeredSectionLiftStep F k (orb t) (u, v)).1.im = 0 ∧
        (centeredSectionLiftStep F k (orb t) (u, v)).2.im = 0) := fun t => by
    have hgz := hg.2.2.2.2.2 (orb t) (hcons.2 t).1
    have hBz2 : 2 ≤ (F.sec k).stepBound (orb t) := hgz.2.2.2.2.2.2.1
    obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, hg_real, hg_norm, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hUr_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    refine ⟨by linarith, hg_d.congr fun ζ hζ => (hg_eq ζ hζ).symm, hdet1 (orb t) (hcons.2 t).1,
      fun ζ hζ => ?_, fun u v huv => ?_⟩
    · have hev : centeredSectionLiftStep F k (orb t) =ᶠ[𝓝 ζ] germFwd :=
        Filter.eventually_of_mem (hUr_open.mem_nhds hζ) fun η hη => (hg_eq η hη).symm
      rw [hev.fderiv_eq]; exact (hg_norm ζ hζ).1
    · have hEq := hg_eq ((u : ℂ), (v : ℂ)) huv
      have hreal := hg_real u v huv
      unfold centeredSectionLiftStep; rw [← hEq]; exact ⟨hreal.1, hreal.2.1⟩
  have hgerm_n : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧ (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1) := fun t => by
    have hgz := hg.2.2.2.2.2 (orb t) (hcons.2 t).1
    obtain ⟨germFwd, germInv, hg_d, _, hg_eq, _, _, hg_inv, _, _, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hd_step := hdet1 (orb t) (hcons.2 t).1
    refine ⟨germFwd, germInv, hg_d, hg_eq, fun ζ hζ => (hg_inv ζ hζ).2.1, fun ζ hζ => ?_⟩
    have hUr_open : IsOpen { η : ℂ × ℂ | ‖η.1‖ ^ 2 + ‖η.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hfeq : germFwd =ᶠ[𝓝 ζ] centeredSectionLiftStep F k (orb t) :=
      Filter.eventually_of_mem (hUr_open.mem_nhds hζ) fun η hη => hg_eq η hη
    have h1 := hd_step ζ hζ; dsimp only [cJacDet] at h1 ⊢; rwa [hfeq.fderiv_eq]
  rcases hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
    ⟨hhaP, hhaQ, _, _, hmin_aP, hmin_aQ, _, _, _, _, hsb_all, hsh_xP, hsh_xQ, hsh_XP, hsh_XQ, hin_P, hin_Q,
      hend_x_all, hend_X_all, hd_oP, hd_oQ, hd_aP, hd_aQ, _⟩
  obtain ⟨L_aJ_X, L_Jz_X, lam_X, hass⟩ := build_lambda_X_pointwise_step (M_idx := M_idx) (B_hi := B_hi) (K_hi := K_hi)
    (C_cnt_X := C_cnt_X) (C_cnt_in := C_cnt_in)
    (a_other := a_other) (o_this := o_this) (o_other := o_other)
    deg out_X out_in T.lam_ge_one T.lam_lt_two hRX hRin_pos hRout0 hCB0 hCB0_le hCB1 hBhi1 rfl hKhi_ge
    hMX4 hMhi_MX hMhi_sh hMhi_RX hCtailX1 hCtailIn1 hx_3M hx_Msh hx_log2_15 hx_log2_1 hx_RX hx_det hpoly_in
    (fun m' hm' => hhalf_X m' (le_trans hMhi_half hm')) hd_pos hcons
    hord_all.1 hord_all.2.1 hord_all.2.2.1 hord_all.2.2.2.1 hord_all.2.2.2.2.1 hord_all.2.2.2.2.2
    hK_eq hu_last_eq (hu_last_eq ▸ hH_last_ge) (hu_last_eq ▸ hH_last_le) hMX_8 hMX_RX hlast_in (hu_last_eq ▸ hu_in_m)
    (fun t h1 h2 => by
      cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      · exact (hin_Q t h1 h2).1
      · exact (hin_P t h1 h2).1)
    (by cases isP; exact hhaQ; exact hhaP)
    (fun t h1 h2 => by
      cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      · exact hmin_aQ t h1 h2
      · exact hmin_aP t h1 h2)
    (fun t => by
      have h1 := (hsb_all t).2
      dsimp only [a_n, a_other]; cases isP
      · simpa only [Bool.false_eq_true, ↓reduceIte, min_comm] using h1
      · simpa only [↓reduceIte] using h1)
    (fun t => by
      have h1 := (hsb_all t).1
      dsimp only [o_this, o_other]; cases isP
      · simpa only [Bool.false_eq_true, ↓reduceIte, min_comm] using h1
      · simpa only [↓reduceIte] using h1)
    (fun t h1 h2 => by
      dsimp only [a_n, a_other] at h1 h2 ⊢; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      · rw [min_comm ((t - T.extQ_X n r c ω).natAbs : ℝ)]
        exact hend_X_all t (by rwa [min_comm]) (by rwa [max_comm])
      · exact hend_X_all t h1 h2)
    (fun t h1 h2 => by
      dsimp only [o_this, o_other] at h1 h2 ⊢; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      · rw [min_comm ((t - T.extQ_x n r c ω).natAbs : ℝ)]
        exact hend_x_all t (by rwa [min_comm]) (by rwa [max_comm])
      · exact hend_x_all t h1 h2)
    (fun t h1 h2 s h3 h4 => by
      dsimp only [n, σ] at hsh_XP hsh_XQ
      cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
      · exact (hsh_XQ t (by omega) (by omega)).2 s h3 h4
      · exact (hsh_XP t (by omega) (by omega)).2 s h3 h4)
    (fun t h1 h2 s h3 h4 => by
      dsimp only [n, σ] at hsh_xP hsh_xQ
      cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
      · exact ⟨(hin_Q t h1 h2).2 s h3 h4, (hsh_xQ t (by omega) (by omega)).2 s h3 h4⟩
      · exact ⟨(hin_P t h1 h2).2 s h3 h4, (hsh_xP t (by omega) (by omega)).2 s h3 h4⟩)
    (fun m' hm' => by cases isP; exact hd_aQ m' (le_trans hCB0_le hm'); exact hd_aP m' (le_trans hCB0_le hm'))
    (fun m' hm' => by dsimp only [a_other]; cases isP; exact hd_aP m' (le_trans hCB0_le hm'); exact hd_aQ m' (le_trans hCB0_le hm'))
    (fun m' hm' => by dsimp only [o_this]; cases isP; exact hd_oQ m' (le_trans hCB0_le hm'); exact hd_oP m' (le_trans hCB0_le hm'))
    (fun m' hm' => by dsimp only [o_other]; cases isP; exact hd_oP m' (le_trans hCB0_le hm'); exact hd_oQ m' (le_trans hCB0_le hm'))
    hgerm_full hgerm_n hBz_bd_m (hΨ_id m) hΨm.1 hΨm.2.1 hΨm.2.2.1 hΨm.2.2.2.1 hΨm.2.2.2.2.1
    (by simpa only [hSa_ks_m, hSa_orb_m, hSa_o_m] using hΨm.2.2.2.2.2)
    (by simpa only [hSa_ks_m, hSa_orb_m, hSa_o_m] using hFterm)
    (hsub_X F) (hsub_in F)
  exact ⟨out_X, out_in, L_aJ_X, L_Jz_X, lam_X, hK_eq, hu_last_eq, hlast_in, hu_last_eq ▸ hu_in_m, hdeep_small, hass⟩

end

end SmallParameterStandardMap.R22.Step6
