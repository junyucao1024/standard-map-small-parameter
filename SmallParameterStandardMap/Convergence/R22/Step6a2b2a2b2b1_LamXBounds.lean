module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b1b2c_LambdaXPackage
public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b2a_ProbeOrbitMatch

@[expose] public section

/-!
# R22 Step 6a2b2a2b2b1: `lam_X` Real-Probe Determinant & Vandermonde Bounds

Provides the analytic and algebraic engine converting a `LambdaXAt` witness into quantitative bounds
on `e^{-2 X_off} * lam_X w` (`R21` L131–133, `R22` L57–64):
1. `Bz_X_eq_LJz_apply`: chain-rule identification `B_z_X w = L_Jz_X w (ofReal2 ((exp (-h J) / d_J) • v_J))`.
2. `lam_X_det_bound_at_real`: unified determinant bound at both `w = 0` (`O(e^{-2 X_off})`) and real
   `X`-probes `w = t'_u` (`O(1)`).
3. `lam_X_vandermonde_small_bound`: Vandermonde coefficient bound on `deg.q + 1` converging distinct
   probes + Taylor remainder bound yielding the master smallness bound on `‖e^{-2 X_off} * lam_X w‖`.
4. `exists_inner_poly_exp_threshold` & `eq12_probe_transfers_and_bound`: combines `arm_real_orbit_transfer_match`
   and `inner_deep_small_of_poly_sb` to supply `lam_X_det_bound_at_real` for every consistent real probe.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Elementary Helpers: Chain Rule, Consistent Transfer, Determinant Bound -/

private lemma blockCompCLM_deriv_chain {f : ℕ → ℂ → ℂ × ℂ} {g : ℕ → ℂ × ℂ → ℂ × ℂ} {w : ℂ} :
    ∀ n : ℕ,
      (∀ s < n, DifferentiableAt ℂ (f s) w ∧ DifferentiableAt ℂ (g s) (f s w) ∧
        f (s + 1) =ᶠ[𝓝 w] fun t => g s (f s t)) →
      blockCompCLM (fun s => fderiv ℂ (g s) (f s w)) n (deriv (f 0) w) = deriv (f n) w
  | 0, _ => rfl
  | n + 1, h => by
    rw [blockCompCLM, ContinuousLinearMap.comp_apply,
      blockCompCLM_deriv_chain n (fun s hs => h s (Nat.lt_succ_of_lt hs))]
    obtain ⟨hdf, hdg, hev⟩ := h n (Nat.lt_succ_self n)
    rw [hev.deriv_eq]
    exact ((hdg.hasFDerivAt.comp_hasDerivAt w hdf.hasDerivAt).deriv).symm

private lemma clm2C_comm_inv {A B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hAB : A.comp B = ContinuousLinearMap.id ℂ (ℂ × ℂ)) :
    B.comp A = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  have happly : ∀ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : ℂ × ℂ),
      L v = (v.1 * (L (1, 0)).1 + v.2 * (L (0, 1)).1, v.1 * (L (1, 0)).2 + v.2 * (L (0, 1)).2) := fun L v => by
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; ext <;> simp
  set a := (A (1, 0)).1; set c := (A (1, 0)).2; set b := (A (0, 1)).1; set d := (A (0, 1)).2
  set p := (B (1, 0)).1; set r := (B (1, 0)).2; set q := (B (0, 1)).1; set s := (B (0, 1)).2
  have h10 : A (B (1, 0)) = (1, 0) := congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => L (1, 0)) hAB
  have h01 : A (B (0, 1)) = (0, 1) := congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => L (0, 1)) hAB
  have h10' := happly A (B (1, 0)); rw [h10] at h10'
  have h01' := happly A (B (0, 1)); rw [h01] at h01'
  have e1 : p * a + r * b = 1 := (congrArg Prod.fst h10').symm
  have e2 : p * c + r * d = 0 := (congrArg Prod.snd h10').symm
  have e3 : q * a + s * b = 0 := (congrArg Prod.fst h01').symm
  have e4 : q * c + s * d = 1 := (congrArg Prod.snd h01').symm
  have hdet_ne : a * d - b * c ≠ 0 := by
    intro h0
    have hprod : (a * d - b * c) * (p * s - q * r) = 1 := by
      linear_combination (q * c + s * d) * e1 - (q * a + s * b) * e2 + e4
    rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hba1 : a * p + c * q = 1 := mul_left_cancel₀ hdet_ne (by
    linear_combination (a * d) * e1 - (a * b) * e2 + (c * d) * e3 - (b * c) * e4)
  have hba2 : a * r + c * s = 0 := mul_left_cancel₀ hdet_ne (by
    linear_combination -(a * c) * e1 + (a * a) * e2 - (c * c) * e3 + (a * c) * e4)
  have hba3 : b * p + d * q = 0 := mul_left_cancel₀ hdet_ne (by
    linear_combination (b * d) * e1 - (b * b) * e2 + (d * d) * e3 - (b * d) * e4)
  have hba4 : b * r + d * s = 1 := mul_left_cancel₀ hdet_ne (by
    linear_combination -(b * c) * e1 + (a * b) * e2 - (c * d) * e3 + (a * d) * e4)
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [happly B (A v), happly A v]
  exact Prod.ext (by linear_combination v.1 * hba1 + v.2 * hba3)
    (by linear_combination v.1 * hba2 + v.2 * hba4)

private lemma consistent_transfer_vec {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) (i j : ℤ) :
    matApp (transferMat (F.sec k).returnDeriv orb i j) (e i) = Real.exp (h j - h i) • e j := by
  have hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have hfwd : ∀ (a : ℤ) (n : ℕ),
      matApp (forwardTransfer (F.sec k).returnDeriv orb a n) (e a) =
        Real.exp (h (a + (n : ℤ)) - h a) • e (a + (n : ℤ)) := fun a n => by
    induction n with
    | zero => simp [forwardTransfer, matApp]
    | succ m ih =>
      rw [forwardTransfer, matApp_mul, ih, matApp_smul, (hcons.2 (a + (m : ℤ))).2.2.2.2.2.1,
        smul_smul, ← Real.exp_add]
      have hidx : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by push_cast; ring
      rw [hidx]; congr 2; ring
  unfold transferMat
  split_ifs with hij
  · have h := hfwd i (j - i).toNat
    rwa [show i + ((j - i).toNat : ℤ) = j by omega] at h
  · have hji := hfwd j (i - j).toNat
    rw [show j + ((i - j).toNat : ℤ) = i by omega] at hji
    have hunit : IsUnit (forwardTransfer (F.sec k).returnDeriv orb j (i - j).toNat).det := by
      rw [forwardTransfer_det hdet]; exact isUnit_one
    have hinv := congrArg (matApp (forwardTransfer (F.sec k).returnDeriv orb j (i - j).toNat)⁻¹) hji
    rw [← matApp_mul, Matrix.nonsing_inv_mul _ hunit, matApp_smul] at hinv
    have hone : matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) (e j) = e j := by ext <;> simp [matApp]
    rw [hone] at hinv
    have h2 := congrArg (fun v : ℝ × ℝ => Real.exp (h j - h i) • v) hinv.symm
    rw [smul_smul, ← Real.exp_add, show h j - h i + (h i - h j) = 0 by ring, Real.exp_zero, one_smul] at h2
    exact h2

private lemma Bz_X_eq_LJz_apply {d_plus d_minus h_mult b : ℝ → ℝ} {C lam C_tr_in C_adj_in M_cut_in : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x X_off R_X : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J : ℤ} {v_J : ℝ × ℝ} {goNeg_in : Bool}
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    {L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hlam2 : lam < 2) (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_in : if goNeg_in then 0 < J else J < 0)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hsX_rad : Real.exp (x / 6 - X_off) * (R_X + 1) ≤ Real.exp (8 * ((2 - lam) / 1000) * (x / 6)))
    (hgerm_diff : ∀ t : ℤ, DifferentiableOn ℂ (centeredSectionLiftStep F k (orb t))
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 })
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (R_X + 1))
    (hLJz : if goNeg_in then
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
        (out_in.u_arm (s : ℤ) ((Real.exp (x / 6 - X_off) : ℂ) * w))) J.toNat).comp (L_Jz_X w) =
          ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (out_in.u_arm (J + (s : ℤ)) ((Real.exp (x / 6 - X_off) : ℂ) * w))) (-J).toNat) :
    let s_X := Real.exp (x / 6 - X_off)
    (Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) w =
      L_Jz_X w (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)) := by
  intro s_X
  have hκ_pos : 0 < (2 - lam) / 1000 := by linarith
  have hsX_pos : 0 < s_X := Real.exp_pos _
  have hu_last_0 : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]; cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
  have hin_sub := deepArm_u_arm_holo_and_step_on_subrange (R := s_X * (R_X + 1)) out_in
    0 (Fin.last out_in.numBlocks) (Nat.zero_le _) hκ_pos (by rw [hu_last_0, hcons.1, zero_add]; exact hsX_rad)
  simp only [out_in.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self, hu_last_0] at hin_sub
  have hmap : ∀ t ∈ ball (0 : ℂ) (R_X + 1), (s_X : ℂ) * t ∈ ball (0 : ℂ) (s_X * (R_X + 1)) := fun t ht => by
    rw [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsX_pos.le]
    exact mul_lt_mul_of_pos_left ht hsX_pos
  have hpeak_deriv : deriv (fun t : ℂ => out_in.u_arm J ((s_X : ℂ) * t)) w =
      (Real.exp (-X_off) : ℂ) • ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J) := by
    have hfun : (fun t : ℂ => out_in.u_arm J ((s_X : ℂ) * t)) =
        fun t : ℂ => t • ((s_X : ℂ) • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v_J (det2 (e J) v_J) J)) :=
      funext fun t => by rw [out_in.u_arm_peak, smul_smul, mul_comm]
    rw [hfun]
    have hd : deriv (fun t : ℂ => t • ((s_X : ℂ) • ofReal2 (centralVel (F.sec k).returnDeriv orb
        (fun t => h t + x / 6) J v_J (det2 (e J) v_J) J))) w =
        (s_X : ℂ) • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v_J (det2 (e J) v_J) J) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id w).smul_const ((s_X : ℂ) • ofReal2
        (centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v_J (det2 (e J) v_J) J))).deriv
    rw [hd]
    unfold centralVel ofReal2
    have hexp : s_X * Real.exp (-(h J + x / 6)) = Real.exp (-X_off) * Real.exp (-(h J)) := by
      dsimp [s_X]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hC : (s_X : ℂ) * (Real.exp (-(h J + x / 6)) : ℂ) = (Real.exp (-X_off) : ℂ) * (Real.exp (-(h J)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hexp]
    refine Prod.ext ?_ ?_ <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, matApp,
      transferMat_self, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, zero_add,
      Complex.ofReal_mul, Complex.ofReal_div])
    · linear_combination ((v_J.1 : ℂ) / (det2 (e J) v_J : ℂ)) * hC
    · linear_combination ((v_J.2 : ℂ) / (det2 (e J) v_J : ℂ)) * hC
  have hUr_open : ∀ t : ℤ, IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 } := fun t =>
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hstep_ch : ∀ (t₁ : ℤ) (N : ℕ), min J 0 ≤ t₁ → t₁ + (N : ℤ) ≤ max J 0 →
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))))
        (out_in.u_arm (t₁ + (s : ℤ)) ((s_X : ℂ) * w))) N
        (deriv (fun t => out_in.u_arm t₁ ((s_X : ℂ) * t)) w) =
      deriv (fun t => out_in.u_arm (t₁ + (N : ℤ)) ((s_X : ℂ) * t)) w := fun t₁ N ht1 ht2 => by
    have hch := blockCompCLM_deriv_chain (f := fun s t => out_in.u_arm (t₁ + (s : ℤ)) ((s_X : ℂ) * t))
      (g := fun s => centeredSectionLiftStep F k (orb (t₁ + (s : ℤ)))) (w := w) N fun s hs => by
      have hi_mem : t₁ + (s : ℤ) ∈ Set.Icc (min J 0) (max J 0) := ⟨by omega, by omega⟩
      have hdf : DifferentiableAt ℂ (fun t => out_in.u_arm (t₁ + (s : ℤ)) ((s_X : ℂ) * t)) w :=
        ((hin_sub.1 _ hi_mem).1.comp ((differentiableOn_const _).mul differentiableOn_id) hmap).differentiableAt
          (isOpen_ball.mem_nhds hw)
      have hsub_s := hin_sub.2 (t₁ + (s : ℤ)) (by omega) (by omega) ((s_X : ℂ) * w) (hmap w hw)
      have hdg : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))))
          (out_in.u_arm (t₁ + (s : ℤ)) ((s_X : ℂ) * w)) :=
        (hgerm_diff _).differentiableAt ((hUr_open _).mem_nhds hsub_s.1)
      have hev : (fun t => out_in.u_arm (t₁ + ((s + 1 : ℕ) : ℤ)) ((s_X : ℂ) * t)) =ᶠ[𝓝 w]
          (fun t => centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))) (out_in.u_arm (t₁ + (s : ℤ)) ((s_X : ℂ) * t))) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun t ht => by
          rw [show t₁ + ((s + 1 : ℕ) : ℤ) = (t₁ + (s : ℤ)) + 1 by push_cast; ring]
          exact (hin_sub.2 (t₁ + (s : ℤ)) (by omega) (by omega) ((s_X : ℂ) * t) (hmap t ht)).2
      exact ⟨hdf, hdg, hev⟩
    simpa only [Nat.cast_zero, add_zero] using hch
  have hderiv_rel : deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) w =
      L_Jz_X w (deriv (fun t => out_in.u_arm J ((s_X : ℂ) * t)) w) := by
    cases goNeg_in
    · simp only [Bool.false_eq_true, ↓reduceIte] at hord_in hLJz
      have h := hstep_ch J (-J).toNat (by omega) (by omega)
      rw [show J + ((-J).toNat : ℤ) = 0 by omega] at h; rw [hLJz, h]
    · simp only [↓reduceIte] at hord_in hLJz
      have h := hstep_ch 0 J.toNat (by omega) (by omega)
      simp only [zero_add] at h; rw [show (J.toNat : ℤ) = J by omega] at h
      have h1 := congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => L (deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) w))
        (clm2C_comm_inv hLJz)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      rw [h] at h1; exact h1.symm
  rw [hderiv_rel, hpeak_deriv, map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

private lemma det2C_matAppComplex_eq_of_det_one (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1)
    (u v : ℂ × ℂ) :
    Step3.det2C (matAppComplex M u) (matAppComplex M v) = Step3.det2C u v := by
  unfold Step3.det2C matAppComplex
  have hd : ((M 0 0 : ℝ) : ℂ) * ((M 1 1 : ℝ) : ℂ) - ((M 0 1 : ℝ) : ℂ) * ((M 1 0 : ℝ) : ℂ) = 1 := by
    have h1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    exact_mod_cast h1
  linear_combination (u.1 * v.2 - u.2 * v.1) * hd

private lemma norm2C_ofReal2_eq (u : ℝ × ℝ) : norm2C (ofReal2 u) = norm2 u := by
  unfold norm2C ofReal2 norm2 normSq2; simp [Complex.norm_real]

/-- Unified determinant bound for `e^{-2 X_off} * lam_X w` at any real point `w` matched to a
consistent orbit `(pOrb, pH, pVec)`: gives `O(e^{-2 X_off})` at `w = 0` (`pVec = e`) and `O(1)` at
every real `X`-probe `w = t'_u`. -/
private lemma lam_X_det_bound_at_real {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k X_off C_B M_D : ℝ}
    {pOrb : ℤ → Torus} {h pH : ℤ → ℝ} {e pVec : ℤ → ℝ × ℝ}
    {J a : ℤ} {v_J : ℝ × ℝ} {L_aJ_X L_Jz_X : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {D_a_X B_z_X : ℂ × ℂ} {lam_val : ℂ}
    (hpCons : IsConsistentSectionOrbit F k pOrb pH pVec)
    (hLaJ : ∀ v, L_aJ_X v = matAppComplex (transferMat (F.sec k).returnDeriv pOrb a J) v)
    (hLJz : ∀ v, L_Jz_X v = matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0) v)
    (hBz : B_z_X = L_Jz_X (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)))
    (hMD : norm2C D_a_X ≤ M_D) (hpHa : |pH a + X_off| ≤ C_B)
    (hdet_e0 : (1 / 2 : ℝ) ≤ ‖Step3.det2C (ofReal2 (e 0)) B_z_X‖)
    (hdet_p0 : (1 / 2 : ℝ) ≤ |Real.exp (pH J - h J) * (det2 (pVec J) v_J / det2 (e J) v_J)|)
    (htr : (Real.exp (-X_off) : ℂ) • (L_Jz_X.comp L_aJ_X) D_a_X =
      ((Step3.det2C (ofReal2 (e 0)) B_z_X)⁻¹ • ofReal2 (e 0)) +
      (((Real.exp (-2 * X_off) : ℂ) * lam_val) • B_z_X)) :
    ‖(Real.exp (-2 * X_off) : ℂ) * lam_val‖ ≤
      4 * M_D * Real.exp C_B * Real.exp (-2 * X_off) + 4 * |det2 (pVec 0) (e 0)| := by
  have hpDet : ∀ i : ℤ, ((F.sec k).returnDeriv (pOrb i)).det = 1 := fun i => (hpCons.2 i).2.2.2.1
  have hT_a0_det : (transferMat (F.sec k).returnDeriv pOrb a 0).det = 1 := transferMat_det hpDet a 0
  have hT_J0_det : (transferMat (F.sec k).returnDeriv pOrb J 0).det = 1 := transferMat_det hpDet J 0
  have hpVec_a : matAppComplex (transferMat (F.sec k).returnDeriv pOrb a 0) (ofReal2 (pVec a)) =
      (Real.exp (-pH a) : ℂ) • ofReal2 (pVec 0) := by
    have h1 := consistent_transfer_vec hpCons a 0
    rw [hpCons.1, zero_sub] at h1; rw [matAppComplex_ofReal2, h1]; ext <;> simp [ofReal2]
  have hpVec_J : matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0) (ofReal2 (pVec J)) =
      (Real.exp (-pH J) : ℂ) • ofReal2 (pVec 0) := by
    have h1 := consistent_transfer_vec hpCons J 0
    rw [hpCons.1, zero_sub] at h1; rw [matAppComplex_ofReal2, h1]; ext <;> simp [ofReal2]
  have hdet_smul_l : ∀ (c : ℂ) (u v : ℂ × ℂ), Step3.det2C (c • u) v = c * Step3.det2C u v := fun c u v => by
    unfold Step3.det2C; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hdet_smul_r : ∀ (c : ℂ) (u v : ℂ × ℂ), Step3.det2C u (c • v) = c * Step3.det2C u v := fun c u v => by
    unfold Step3.det2C; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hT_comp : (L_Jz_X.comp L_aJ_X) D_a_X = matAppComplex (transferMat (F.sec k).returnDeriv pOrb a 0) D_a_X := by
    rw [ContinuousLinearMap.comp_apply, hLaJ, hLJz, ← matAppComplex_mul, transferMat_comp hpDet]
  have hlhs_det : Step3.det2C (ofReal2 (pVec 0)) ((Real.exp (-X_off) : ℂ) • (L_Jz_X.comp L_aJ_X) D_a_X) =
      (Real.exp (pH a - X_off) : ℂ) * Step3.det2C (ofReal2 (pVec a)) D_a_X := by
    rw [hT_comp, hdet_smul_r]
    have h1 := det2C_matAppComplex_eq_of_det_one (transferMat (F.sec k).returnDeriv pOrb a 0) hT_a0_det
      (ofReal2 (pVec a)) D_a_X
    rw [hpVec_a, hdet_smul_l] at h1
    have hinv : (Real.exp (pH a) : ℂ) * (Real.exp (-pH a) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have h2 : Step3.det2C (ofReal2 (pVec 0)) (matAppComplex (transferMat (F.sec k).returnDeriv pOrb a 0) D_a_X) =
        (Real.exp (pH a) : ℂ) * Step3.det2C (ofReal2 (pVec a)) D_a_X := by
      linear_combination (Real.exp (pH a) : ℂ) * h1 -
        Step3.det2C (ofReal2 (pVec 0)) (matAppComplex (transferMat (F.sec k).returnDeriv pOrb a 0) D_a_X) * hinv
    rw [h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hBz_det : Step3.det2C (ofReal2 (pVec 0)) B_z_X =
      ((Real.exp (pH J - h J) * (det2 (pVec J) v_J / det2 (e J) v_J) : ℝ) : ℂ) := by
    rw [hBz, hLJz]
    have h1 := det2C_matAppComplex_eq_of_det_one (transferMat (F.sec k).returnDeriv pOrb J 0) hT_J0_det
      (ofReal2 (pVec J)) (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J))
    rw [hpVec_J, hdet_smul_l] at h1
    have hinv : (Real.exp (pH J) : ℂ) * (Real.exp (-pH J) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have h2 : Step3.det2C (ofReal2 (pVec 0)) (matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0)
        (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J))) =
        (Real.exp (pH J) : ℂ) * Step3.det2C (ofReal2 (pVec J)) (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)) := by
      linear_combination (Real.exp (pH J) : ℂ) * h1 -
        Step3.det2C (ofReal2 (pVec 0)) (matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0)
          (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J))) * hinv
    rw [h2]
    have hdet_r : Step3.det2C (ofReal2 (pVec J)) (ofReal2 ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)) =
        ((Real.exp (-(h J)) * (det2 (pVec J) v_J / det2 (e J) v_J) : ℝ) : ℂ) := by
      unfold Step3.det2C ofReal2 det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring
    rw [hdet_r, ← Complex.ofReal_mul]; congr 1
    rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  have hdet_eq := congrArg (fun u => Step3.det2C (ofReal2 (pVec 0)) u) htr
  have hdet_add : ∀ u v : ℂ × ℂ, Step3.det2C (ofReal2 (pVec 0)) (u + v) =
      Step3.det2C (ofReal2 (pVec 0)) u + Step3.det2C (ofReal2 (pVec 0)) v := fun u v => by
    unfold Step3.det2C; simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [hlhs_det, hdet_add, hdet_smul_r, hdet_smul_r] at hdet_eq
  have hterm2_eq : ((Real.exp (-2 * X_off) : ℂ) * lam_val) * Step3.det2C (ofReal2 (pVec 0)) B_z_X =
      (Real.exp (pH a - X_off) : ℂ) * Step3.det2C (ofReal2 (pVec a)) D_a_X -
        (Step3.det2C (ofReal2 (e 0)) B_z_X)⁻¹ * Step3.det2C (ofReal2 (pVec 0)) (ofReal2 (e 0)) := by
    linear_combination -hdet_eq
  have hnorm_lhs : ‖(Real.exp (pH a - X_off) : ℂ) * Step3.det2C (ofReal2 (pVec a)) D_a_X‖ ≤
      2 * M_D * Real.exp C_B * Real.exp (-2 * X_off) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (pH a - X_off) ≤ Real.exp C_B * Real.exp (-2 * X_off) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hpHa).2])
    have hpva1 : norm2C (ofReal2 (pVec a)) = 1 := by
      rw [norm2C_ofReal2_eq]; exact (hpCons.2 a).2.2.2.2.1
    have hdet_bd : ‖Step3.det2C (ofReal2 (pVec a)) D_a_X‖ ≤ 2 * M_D := by
      calc ‖Step3.det2C (ofReal2 (pVec a)) D_a_X‖ ≤ 2 * norm2C (ofReal2 (pVec a)) * norm2C D_a_X := norm_det2C_le _ _
        _ = 2 * norm2C D_a_X := by rw [hpva1, mul_one]
        _ ≤ 2 * M_D := by linarith only [hMD]
    calc Real.exp (pH a - X_off) * ‖Step3.det2C (ofReal2 (pVec a)) D_a_X‖
        ≤ (Real.exp C_B * Real.exp (-2 * X_off)) * (2 * M_D) :=
          mul_le_mul hexp_le hdet_bd (norm_nonneg _) (by positivity)
      _ = 2 * M_D * Real.exp C_B * Real.exp (-2 * X_off) := by ring
  have hnorm_t1 : ‖(Step3.det2C (ofReal2 (e 0)) B_z_X)⁻¹ * Step3.det2C (ofReal2 (pVec 0)) (ofReal2 (e 0))‖ ≤
      2 * |det2 (pVec 0) (e 0)| := by
    rw [norm_mul, norm_inv]
    have hinv_le : ‖Step3.det2C (ofReal2 (e 0)) B_z_X‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hdet_e0]) (by norm_num)]; linarith only [hdet_e0]
    have hdet_eq' : ‖Step3.det2C (ofReal2 (pVec 0)) (ofReal2 (e 0))‖ = |det2 (pVec 0) (e 0)| := by
      have h1 : Step3.det2C (ofReal2 (pVec 0)) (ofReal2 (e 0)) = (det2 (pVec 0) (e 0) : ℂ) := by
        unfold Step3.det2C ofReal2 det2; push_cast; rfl
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    rw [hdet_eq']; exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  have hnorm_Bz : (1 / 2 : ℝ) ≤ ‖Step3.det2C (ofReal2 (pVec 0)) B_z_X‖ := by
    rw [hBz_det, Complex.norm_real, Real.norm_eq_abs]; exact hdet_p0
  have hnorm_prod : ‖(Real.exp (-2 * X_off) : ℂ) * lam_val‖ * (1 / 2 : ℝ) ≤
      2 * M_D * Real.exp C_B * Real.exp (-2 * X_off) + 2 * |det2 (pVec 0) (e 0)| := by
    calc ‖(Real.exp (-2 * X_off) : ℂ) * lam_val‖ * (1 / 2 : ℝ)
        ≤ ‖(Real.exp (-2 * X_off) : ℂ) * lam_val‖ * ‖Step3.det2C (ofReal2 (pVec 0)) B_z_X‖ :=
          mul_le_mul_of_nonneg_left hnorm_Bz (norm_nonneg _)
      _ = ‖((Real.exp (-2 * X_off) : ℂ) * lam_val) * Step3.det2C (ofReal2 (pVec 0)) B_z_X‖ := (norm_mul _ _).symm
      _ ≤ ‖(Real.exp (pH a - X_off) : ℂ) * Step3.det2C (ofReal2 (pVec a)) D_a_X‖ +
            ‖(Step3.det2C (ofReal2 (e 0)) B_z_X)⁻¹ * Step3.det2C (ofReal2 (pVec 0)) (ofReal2 (e 0))‖ := by
          rw [hterm2_eq]; exact norm_sub_le _ _
      _ ≤ 2 * M_D * Real.exp C_B * Real.exp (-2 * X_off) + 2 * |det2 (pVec 0) (e 0)| := add_le_add hnorm_lhs hnorm_t1
  linarith only [hnorm_prod]

/-! ## 2. Vandermonde Master Smallness Bound & Polynomial-vs-Exponential Threshold -/

/-- Master smallness bound on `‖e^{-2 X_off} * lam_X w‖` from Vandermonde inversion on `q + 1`
converging probes + `w = 0` bound + `q`-th Taylor remainder bound. -/
lemma lam_X_vandermonde_small_bound {q : ℕ} {R_X r_X X_off M_lam_rem B₀ C_V : ℝ}
    {lam_X : ℂ → ℂ} {t_nodes : Fin (q + 1) → ℝ}
    (hRX : 1 ≤ R_X) (hrX : 0 < r_X) (hCV_pos : 0 < C_V)
    (hdiff : DifferentiableOn ℂ lam_X (openBox R_X r_X))
    (hreal : ∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0)
    (hrem : ∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X q w‖ ≤ M_lam_rem)
    (h0_bd : ‖(Real.exp (-2 * X_off) : ℂ) * lam_X 0‖ ≤ B₀ * Real.exp (-2 * X_off))
    (hnodes_in : ∀ u : Fin (q + 1), |t_nodes u| < R_X)
    (hnodes_bd : ∀ u : Fin (q + 1), ‖(Real.exp (-2 * X_off) : ℂ) * lam_X (t_nodes u : ℂ)‖ ≤ 9)
    (hrem_small : M_lam_rem * Real.exp (-2 * X_off) ≤ 1)
    (hV : ∀ (c : Fin (q + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ u : Fin (q + 1), |∑ k : Fin (q + 1), c k * (t_nodes u) ^ k.val| ≤ B) →
      ∀ k : Fin (q + 1), |c k| ≤ C_V * B) :
    ∀ w ∈ openBox R_X (r_X / 2), ‖w‖ ≤ 1 →
      ‖(Real.exp (-2 * X_off) : ℂ) * lam_X w‖ ≤
        (B₀ + M_lam_rem) * Real.exp (-2 * X_off) + (q : ℝ) * (10 * C_V) * ‖w‖ := by
  have hcb_sub : closedBall (0 : ℂ) (r_X / 2) ⊆ openBox R_X r_X := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hz
    exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith), (Complex.abs_im_le_norm z).trans_lt (by linarith)⟩
  have hreal_cb : ∀ y : ℝ, |y| ≤ r_X / 2 → (lam_X y).im = 0 := fun y hy => hreal y (by linarith)
  have hcoeff_im : ∀ k : ℕ, (iteratedDslope lam_X k 0).im = 0 := fun k => by
    simpa using iteratedDslope_real_im_zero (isOpen_openBox R_X r_X) (by linarith : 0 < r_X / 2)
      hcb_sub hdiff hreal_cb k 0 (by simp; linarith)
  let c : Fin (q + 1) → ℝ := fun k => Real.exp (-2 * X_off) * (iteratedDslope lam_X k.val 0).re
  have hcoeff_eq : ∀ k : Fin (q + 1), (Real.exp (-2 * X_off) : ℂ) * iteratedDslope lam_X k.val 0 = (c k : ℂ) := fun k => by
    dsimp [c]; rw [Complex.ofReal_mul]; congr 1; exact Complex.ext rfl (hcoeff_im k.val)
  have hdecomp : ∀ w : ℂ, (Real.exp (-2 * X_off) : ℂ) * lam_X w =
      (∑ k : Fin (q + 1), (c k : ℂ) * w ^ k.val) + (Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q w := fun w => by
    have h1 : lam_X w = taylorPolyZero lam_X q w + taylorRemZero lam_X q w := by unfold taylorRemZero; ring
    rw [h1, mul_add]; congr 1
    unfold taylorPolyZero; rw [Finset.mul_sum]
    have hsum_fin : ∑ k ∈ Finset.range (q + 1), (Real.exp (-2 * X_off) : ℂ) * (iteratedDslope lam_X k 0 * w ^ k) =
        ∑ k : Fin (q + 1), (Real.exp (-2 * X_off) : ℂ) * (iteratedDslope lam_X k.val 0 * w ^ k.val) :=
      (Fin.sum_univ_eq_sum_range (fun k => (Real.exp (-2 * X_off) : ℂ) * (iteratedDslope lam_X k 0 * w ^ k)) (q + 1)).symm
    rw [hsum_fin]; refine Finset.sum_congr rfl fun k _ => ?_; rw [← mul_assoc, hcoeff_eq k]
  have hV_bd : ∀ k : Fin (q + 1), |c k| ≤ C_V * 10 := by
    refine hV c 10 (by norm_num) fun u => ?_
    have hu_box : (t_nodes u : ℂ) ∈ openBox R_X (r_X / 2) :=
      ⟨by simpa using lt_trans (hnodes_in u) (by linarith), by simp; linarith⟩
    have hsum_eq : ((∑ k : Fin (q + 1), c k * (t_nodes u) ^ k.val : ℝ) : ℂ) =
        (Real.exp (-2 * X_off) : ℂ) * lam_X (t_nodes u : ℂ) -
          (Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q (t_nodes u : ℂ) := by
      have h1 := hdecomp (t_nodes u : ℂ)
      have h2 : ((∑ k : Fin (q + 1), c k * (t_nodes u) ^ k.val : ℝ) : ℂ) =
          ∑ k : Fin (q + 1), (c k : ℂ) * (t_nodes u : ℂ) ^ k.val := by push_cast; rfl
      rw [h2]; linear_combination -h1
    have hnorm : |∑ k : Fin (q + 1), c k * (t_nodes u) ^ k.val| =
        ‖(Real.exp (-2 * X_off) : ℂ) * lam_X (t_nodes u : ℂ) -
          (Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q (t_nodes u : ℂ)‖ := by
      rw [← hsum_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    calc ‖(Real.exp (-2 * X_off) : ℂ) * lam_X (t_nodes u : ℂ) -
            (Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q (t_nodes u : ℂ)‖
        ≤ ‖(Real.exp (-2 * X_off) : ℂ) * lam_X (t_nodes u : ℂ)‖ +
            ‖(Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q (t_nodes u : ℂ)‖ := norm_sub_le _ _
      _ ≤ 9 + M_lam_rem * Real.exp (-2 * X_off) := by
          refine add_le_add (hnodes_bd u) ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hrem _ hu_box) (Real.exp_pos _).le
      _ ≤ 10 := by linarith only [hrem_small]
  have hc0_bd : |c 0| ≤ B₀ * Real.exp (-2 * X_off) := by
    have h1 := hcoeff_eq 0
    simp only [Fin.val_zero, iteratedDslope] at h1
    have h2 : |c 0| = ‖(Real.exp (-2 * X_off) : ℂ) * lam_X 0‖ := by
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    rw [h2]; exact h0_bd
  intro w hw_box hw1
  rw [hdecomp w]
  have hpoly_bd : ‖∑ k : Fin (q + 1), (c k : ℂ) * w ^ k.val‖ ≤
      B₀ * Real.exp (-2 * X_off) + (q : ℝ) * (10 * C_V) * ‖w‖ := by
    rw [Fin.sum_univ_succ]
    calc ‖(c 0 : ℂ) * w ^ 0 + ∑ j : Fin q, (c j.succ : ℂ) * w ^ (j.val + 1)‖
        ≤ ‖(c 0 : ℂ) * w ^ 0‖ + ‖∑ j : Fin q, (c j.succ : ℂ) * w ^ (j.val + 1)‖ := norm_add_le _ _
      _ ≤ |c 0| + ∑ j : Fin q, ‖(c j.succ : ℂ) * w ^ (j.val + 1)‖ := by
          refine add_le_add ?_ (norm_sum_le _ _)
          rw [pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ B₀ * Real.exp (-2 * X_off) + ∑ _j : Fin q, (10 * C_V) * ‖w‖ := by
          refine add_le_add hc0_bd (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have hpow : ‖w‖ ^ (j.val + 1) ≤ ‖w‖ := by
            rw [pow_succ']
            exact mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg w) hw1)
          calc |c j.succ| * ‖w‖ ^ (j.val + 1)
              ≤ (C_V * 10) * ‖w‖ := mul_le_mul (hV_bd j.succ) hpow (pow_nonneg (norm_nonneg w) _) (by positivity)
            _ = (10 * C_V) * ‖w‖ := by ring
      _ = B₀ * Real.exp (-2 * X_off) + (q : ℝ) * (10 * C_V) * ‖w‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hrem_bd : ‖(Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q w‖ ≤ M_lam_rem * Real.exp (-2 * X_off) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrem w hw_box) (Real.exp_pos _).le
  calc ‖(∑ k : Fin (q + 1), (c k : ℂ) * w ^ k.val) + (Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q w‖
      ≤ ‖∑ k : Fin (q + 1), (c k : ℂ) * w ^ k.val‖ + ‖(Real.exp (-2 * X_off) : ℂ) * taylorRemZero lam_X q w‖ :=
        norm_add_le _ _
    _ ≤ (B₀ * Real.exp (-2 * X_off) + (q : ℝ) * (10 * C_V) * ‖w‖) + M_lam_rem * Real.exp (-2 * X_off) :=
        add_le_add hpoly_bd hrem_bd
    _ = (B₀ + M_lam_rem) * Real.exp (-2 * X_off) + (q : ℝ) * (10 * C_V) * ‖w‖ := by ring

private lemma tendsto_rpow_mul_exp_neg_zero {α c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℝ => m ^ α * Real.exp (-(c * m))) atTop (𝓝 0) := by
  let N : ℕ := Nat.ceil (max 0 α)
  have hα_le : α ≤ (N : ℝ) := le_trans (le_max_right 0 α) (Nat.le_ceil _)
  have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hcomp := hpow.comp (Tendsto.const_mul_atTop hc tendsto_id)
  have hsc := hcomp.const_mul (c ^ N)⁻¹
  rw [mul_zero] at hsc
  refine squeeze_zero' ?_ ?_ hsc
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
    exact mul_nonneg (Real.rpow_nonneg (by linarith) α) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
    simp only [Function.comp_apply, id_eq]
    have h1 : m ^ α ≤ m ^ N := by
      rw [← Real.rpow_natCast m N]; exact Real.rpow_le_rpow_of_exponent_le hm hα_le
    have h2 : (c ^ N)⁻¹ * ((c * m) ^ N * Real.exp (-(c * m))) = m ^ N * Real.exp (-(c * m)) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hc.ne'), one_mul]
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Polynomial-vs-exponential threshold for `inner_deep_small_of_poly_sb`. -/
lemma exists_inner_poly_exp_threshold {C_B C_tr_in C_adj_in lam : ℝ}
    (hCB1 : 1 ≤ C_B) (_hCtr1 : 1 ≤ C_tr_in) (hCadj1 : 1 ≤ C_adj_in) (hlam2 : lam < 2) :
    ∃ M₀ : ℝ, ∀ m : ℝ, M₀ ≤ m →
      16 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2 - lam) / 1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-(m / 2)) ≤ 1 ∧
      2 + C_adj_in * Real.log (2 + m) ≤ m / 2 := by
  have hκ_pos : 0 < 4 * ((2 - lam) / 1000) := by linarith
  have h1_ev : ∀ᶠ m : ℝ in atTop,
      16 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2 - lam) / 1000) * m) := by
    have hlim := tendsto_rpow_mul_exp_neg_zero (α := (5 / 2 : ℝ) * C_B) hκ_pos
    let K : ℝ := 16 * C_B ^ 2 * (1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ (2 * C_B)
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hsc := hlim.const_mul K; rw [mul_zero] at hsc
    filter_upwards [eventually_ge_atTop (max 2 C_B), hsc.eventually (Iio_mem_nhds zero_lt_one)] with m hm hlt
    have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
    have hmCB : C_B ≤ m := le_trans (le_max_right _ _) hm
    have hm_pos : 0 < m := by linarith
    have hbase : C_B * (12 * m + 2 * C_B) ≤ (14 * C_B ^ 2) * m := by
      have h1 : 12 * C_B * m ≤ 12 * C_B ^ 2 * m :=
        mul_le_mul_of_nonneg_right (by nlinarith [hCB1]) hm_pos.le
      have h2 : 2 * C_B ^ 2 ≤ 2 * C_B ^ 2 * m := by nlinarith [sq_nonneg C_B, hm2]
      linarith only [h1, h2]
    have hr1 : (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ) ≤ (14 * C_B ^ 2) ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hm_pos.le]
      exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have hr2 : 2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ) ≤
        (1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) * m ^ (5 / 4 : ℝ) := by
      have hm1 : (2 : ℝ) ≤ m ^ (5 / 4 : ℝ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow zero_le_two hm2 zero_le_one
          _ ≤ m ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith only [hr1, hm1]
    have hpow : (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B ≤
        (1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ C_B * m ^ ((5 / 4 : ℝ) * C_B) := by
      calc (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B
          ≤ ((1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) * m ^ (5 / 4 : ℝ)) ^ C_B :=
            Real.rpow_le_rpow (by positivity) hr2 (by linarith)
        _ = (1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ C_B * (m ^ (5 / 4 : ℝ)) ^ C_B :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hm_pos.le _)
        _ = (1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ C_B * m ^ ((5 / 4 : ℝ) * C_B) := by
            rw [← Real.rpow_mul hm_pos.le]
    have hsq_le : 16 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 ≤
        K * m ^ ((5 / 2 : ℝ) * C_B) := by
      have h1 : (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 ≤
          (C_B * ((1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ C_B * m ^ ((5 / 4 : ℝ) * C_B))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by linarith)) 2
      have h2 : (C_B * ((1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ C_B * m ^ ((5 / 4 : ℝ) * C_B))) ^ 2 =
          C_B ^ 2 * (1 + (14 * C_B ^ 2) ^ (5 / 4 : ℝ)) ^ (2 * C_B) * m ^ ((5 / 2 : ℝ) * C_B) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ C_B), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm_pos.le]
        push_cast; ring_nf
      dsimp [K]; linarith only [h1, h2]
    have hlt' : K * m ^ ((5 / 2 : ℝ) * C_B) * Real.exp (-(4 * ((2 - lam) / 1000) * m)) < 1 := by
      simpa [mul_assoc] using hlt
    have hprod_lt : 16 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 *
        Real.exp (-(4 * ((2 - lam) / 1000) * m)) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le) hlt'
    have hmul := mul_lt_mul_of_pos_right hprod_lt (Real.exp_pos (4 * ((2 - lam) / 1000) * m))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul
  have h2_ev : ∀ᶠ m : ℝ in atTop,
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-(m / 2)) ≤ 1 := by
    let A : ℝ := max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1
    have hlim := tendsto_rpow_mul_exp_neg_zero (α := A) (c := (1 / 2 : ℝ)) (by norm_num)
    have hcomp := hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hsc := hcomp.const_mul (A * Real.exp 1); rw [mul_zero] at hsc
    filter_upwards [hsc.eventually (Iio_mem_nhds zero_lt_one)] with m hm
    have heq : A * Real.exp 1 * ((m + 2) ^ A * Real.exp (-(1 / 2 * (m + 2)))) =
        A * (2 + m) ^ A * Real.exp (-(m / 2)) := by
      calc A * Real.exp 1 * ((m + 2) ^ A * Real.exp (-(1 / 2 * (m + 2))))
          = A * (2 + m) ^ A * (Real.exp 1 * Real.exp (-(1 / 2 * (m + 2)))) := by
            rw [show 2 + m = m + 2 by ring]; ring
        _ = A * (2 + m) ^ A * Real.exp (-(m / 2)) := by
            rw [← Real.exp_add]; congr 2; ring
    dsimp only [Function.comp_apply, id_eq] at hm
    rw [heq] at hm; exact hm.le
  obtain ⟨M_half, _, hhalf⟩ := exists_log_half_threshold hCadj1
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (h1_ev.and h2_ev)
  exact ⟨max M1 M_half, fun m hm =>
    ⟨(hM1 m (le_trans (le_max_left _ _) hm)).1,
     (hM1 m (le_trans (le_max_left _ _) hm)).2,
     by have := hhalf m (le_trans (le_max_right _ _) hm); linarith⟩⟩

/-! ## 3. Probe-Transfer Matching & Unified Determinant Bound for `LambdaXAt` -/

private lemma cover_step_in_blocks {N : ℕ} {idx : Fin (N + 1) → ℕ}
    (hidx0 : idx 0 = 0) (hmono : StrictMono idx) {m : ℕ} (hm : m < idx (Fin.last N)) :
    ∃ r' : Fin N, idx r'.castSucc ≤ m ∧ m < idx r'.succ := by
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun s => idx s ≤ m
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let s := S.max' hSne
  have hs_le : idx s ≤ m := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hs_lt : s.val < N := by
    by_contra hge; push Not at hge
    have hle : idx (Fin.last N) ≤ idx s := hmono.monotone (by show N ≤ s.val; omega)
    omega
  refine ⟨⟨s.val, hs_lt⟩, hs_le, ?_⟩
  by_contra hge; push Not at hge
  have hmem : (⟨s.val, hs_lt⟩ : Fin N).succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  exact Nat.not_succ_le_self s.val (Finset.le_max' S _ hmem)

private lemma mem_block_Icc_aux {J i : ℤ} {a b : ℕ} {goNeg : Bool}
    (hi1 : min J (if goNeg then J - (b : ℤ) else J + (b : ℤ)) ≤ i)
    (hi2 : i < max J (if goNeg then J - (b : ℤ) else J + (b : ℤ)))
    (hab : a ≤ min (J - i).natAbs (J - (i + 1)).natAbs)
    (hba : min (J - i).natAbs (J - (i + 1)).natAbs < b) :
    let u₁ := if goNeg then J - (a : ℤ) else J + (a : ℤ)
    let u₂ := if goNeg then J - (b : ℤ) else J + (b : ℤ)
    i ∈ Finset.Icc (min u₁ u₂) (max u₁ u₂) ∧ i + 1 ∈ Finset.Icc (min u₁ u₂) (max u₁ u₂) := by
  intro u₁ u₂; rw [Finset.mem_Icc, Finset.mem_Icc]
  dsimp only [u₁, u₂]; cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi1 hi2 ⊢ <;> omega

/-- Given a `LambdaXAt` witness at index `n`, matches both inner and outer transfer matrices along
any real probe orbit `(pOrb, pH, pVec)` at `y ∈ (-R_X, R_X)` and outputs the unified determinant
bound on `‖e^{-2 X_off} * lam_X y‖`. -/
lemma eq12_probe_transfers_and_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (ω : T.Ω) (r c : ℕ) (isP : Bool)
    {R_X r_X M_D M_lam_rem C_tr_X C_adj_X M_X C_tr_in C_adj_in M_cut_in C_W C_B R_in M₀ C₁ ε : ℝ}
    {K_fix n : ℕ} {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ} {R_out : ℕ → ℝ}
    (hrX : 0 < r_X) (hCtr_in : 0 ≤ C_tr_in) (hCB1 : 1 ≤ C_B)
    (hC : 0 < C) (hC₁ : 2 ≤ C₁) (hε : 0 < ε)
    (hh_pos : 0 < h_mult (ks (T.sub n))) (hh_lt1 : h_mult (ks (T.sub n)) < 1)
    (hM_lt : (M₀ + 2) * h_mult (ks (T.sub n)) < C / 4)
    (hgc_emb : ∀ z ∈ F.goodCarrier (ks (T.sub n)), |(F.sec (ks (T.sub n))).energy z| < C / h_mult (ks (T.sub n)) + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult (ks (T.sub n)) * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep (ks (T.sub n)) i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep (ks (T.sub n)) i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep (ks (T.sub n)) i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep (ks (T.sub n)) i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep (ks (T.sub n)) i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep (ks (T.sub n)) i ((x : ℂ), (w : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult (ks (T.sub n)) * w₁| < (3 / 2 : ℝ) * C → |h_mult (ks (T.sub n)) * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep (ks (T.sub n)) i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep (ks (T.sub n)) i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier (ks (T.sub n)),
      let s := (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z
      let s' := (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) ((F.sec (ks (T.sub n))).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec (ks (T.sub n))).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hsh_eps : ∀ z ∈ F.goodCarrier (ks (T.sub n)), ε ≤ |(F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z| →
      (F.sec (ks (T.sub n))).sheet ((F.sec (ks (T.sub n))).returnMap z) =
        (if 0 < (F.sec (ks (T.sub n))).energy ((F.sec (ks (T.sub n))).returnMap z) then (F.sec (ks (T.sub n))).sheet z
          else !((F.sec (ks (T.sub n))).sheet z)) ∧
      |(F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) ((F.sec (ks (T.sub n))).returnMap z) -
        (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z| < ε / 2 ∧
      |(F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) (F.returnInv (ks (T.sub n)) z) -
        (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z| < ε / 2)
    (hback_deep : ∀ z₀ ∈ F.goodCarrier (ks (T.sub n)), ∀ z₀' ∈ F.goodCarrier (ks (T.sub n)),
      let k := ks (T.sub n); let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'
      let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ →
      ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' →
        (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧
          (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧
          ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier (ks (T.sub n)),
      let k := ks (T.sub n); let Bz := (F.sec k).stepBound z
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ,
          let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z
          let dv := (F.sec k).energy z' - (F.sec k).energy z
          du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
          (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
          ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
            (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r ∧
      (∀ u0 v0 : ℝ,
        let w := matApp ((F.sec k).returnDeriv z) (u0, v0)
        fderiv ℂ (centeredSectionLiftStep F k z) (0, 0) ((u0 : ℂ), (v0 : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))
    (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainH n r c ω) (T.mainVec n r c ω))
    (hx_pos : 0 < T.x_off n ω)
    (hord_out : if (if isP then T.pOnLeft else !T.pOnLeft) then
      (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) < (if isP then T.dateP n r c ω else T.dateQ n r c ω)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) < (if isP then T.extP_X n r c ω else T.extQ_X n r c ω))
    (hord_in : if (if isP then !T.pOnLeft else T.pOnLeft) then
      0 < (if isP then T.dateP n r c ω else T.dateQ n r c ω)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) < 0)
    (hox_sub : min (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)
        (if isP then T.extQ_x n r c ω else T.extP_x n r c ω) ≤
      min (if isP then T.dateP n r c ω else T.dateQ n r c ω) 0 ∧
      max (if isP then T.dateP n r c ω else T.dateQ n r c ω) 0 ≤
      max (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)
        (if isP then T.extQ_x n r c ω else T.extP_x n r c ω))
    (hsb_x : ∀ t : ℤ, (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t) ≤
      C_B * (2 + min ((t - (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)).natAbs : ℝ)
        ((t - (if isP then T.extQ_x n r c ω else T.extP_x n r c ω)).natAbs : ℝ)) ^ C_B)
    (hend_x : ∀ t : ℤ,
      min (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)
        (if isP then T.extQ_x n r c ω else T.extP_x n r c ω) ≤ t →
      t ≤ max (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)
        (if isP then T.extQ_x n r c ω else T.extP_x n r c ω) →
      (min ((t - (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)).natAbs : ℝ)
        ((t - (if isP then T.extQ_x n r c ω else T.extP_x n r c ω)).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤
        T.x_off n ω + T.mainH n r c ω t)
    (hsh_x : ∀ t : ℤ,
      min 0 (if isP then T.dateP n r c ω else T.dateQ n r c ω) ≤ t →
      t ≤ max 0 (if isP then T.dateP n r c ω else T.dateQ n r c ω) →
      ∀ s : ℤ, min (if isP then T.dateP n r c ω else T.dateQ n r c ω) t ≤ s →
        s ≤ max (if isP then T.dateP n r c ω else T.dateQ n r c ω) t →
        T.x_off n ω + T.mainH n r c ω t ≤ T.lam * (T.x_off n ω + T.mainH n r c ω s) + C_B)
    (hpoly_exp : ∀ m : ℝ, T.x_off n ω / 6 ≤ m →
      16 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2 - T.lam) / 1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-(m / 2)) ≤ 1 ∧
      2 + C_adj_in * Real.log (2 + m) ≤ m / 2)
    (hsX_R : Real.exp (T.x_off n ω / 6 - (99 / 100 : ℝ) * T.x_off n ω) * (R_X + 1) ≤ 1)
    (hdet_small : 2 * Real.exp (-(15 / 6 : ℝ) * deg.κ * T.x_off n ω) ≤ 1 / 2)
    (hΨ_id : Ψ K_fix = id)
    (hΨ_bd : ∀ j ≤ K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ j ζ‖ < R_out j)
    (hR_small : ∀ j ≤ K_fix, h_mult (ks (T.sub n)) * R_out j < min (ε / 2) (C / 4))
    (hact_term : ∀ j ≤ K_fix,
      2 * ε ≤ |(F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n)))
        (T.mainOrb n r c ω (inwardDate (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)
          (if isP then T.pOnLeft else !T.pOnLeft) j))|)
    (hFterm : ∀ j < K_fix,
      DifferentiableOn ℂ (centeredSectionLiftStep F (ks (T.sub n))
        (T.mainOrb n r c ω (if (if isP then T.pOnLeft else !T.pOnLeft) then
          inwardDate (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) true j
          else inwardDate (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) false (j + 1))))
        (ball ((0 : ℂ), (0 : ℂ)) (R_out (if (if isP then T.pOnLeft else !T.pOnLeft) then j else j + 1) + 1)))
    (hlam_at : LambdaXAt T deg ω r c isP R_X r_X M_D M_lam_rem C_tr_X C_adj_X M_X
      C_tr_in C_adj_in M_cut_in C_W R_in K_fix Ψ n) :
    ∃ (out_X : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
        (fun t => T.mainH n r c ω t + (99 / 100 : ℝ) * T.x_off n ω)
        (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then T.pOnLeft else !T.pOnLeft)
        ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
          (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)).natAbs 0
        (if isP then T.axisP n ω else T.axisQ n ω)
        (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
          (if isP then T.axisP n ω else T.axisQ n ω))
        ((2 - T.lam) / 1000) C_tr_X C_adj_X M_X)
      (out_in : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
        (fun t => T.mainH n r c ω t + T.x_off n ω / 6)
        (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then !T.pOnLeft else T.pOnLeft)
        (if isP then T.dateP n r c ω else T.dateQ n r c ω).natAbs 0
        (if isP then T.axisP n ω else T.axisQ n ω)
        (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
          (if isP then T.axisP n ω else T.axisQ n ω))
        ((2 - T.lam) / 1000) C_tr_in C_adj_in M_cut_in)
      (L_aJ_X L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
      (lam_X : ℂ → ℂ),
      let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
      let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
      let v := if isP then T.axisP n ω else T.axisQ n ω
      let d_J := det2 (T.mainVec n r c ω J) v
      let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
      let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
      let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
      let s_X := Real.exp (x / 6 - X_off)
      let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
      let u_last := inwardDate a goNeg_out K_fix
      let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
      let u_X_a := fun w => Ψ 0 (out_X.u_arm u_last w)
      let X_a_X := deriv u_X_a; let D_a_X := fun w => eucCompC (X_a_X w)
      let Z_in_X := fun w => out_in.u_arm 0 ((s_X : ℂ) * w)
      let B_z_X := fun w => (Real.exp X_off : ℂ) • deriv Z_in_X w
      let T_az_X := fun w => (L_Jz_X w).comp (L_aJ_X w)
      (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix ∧
      (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
        else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = u_last ∧
      out_in.idx (Fin.last out_in.numBlocks) = J.natAbs ∧
      (∀ i ∈ Set.Icc (min J a) (max J a), DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0)) ∧
      (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
        γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) ∧
      DifferentiableOn ℂ lam_X (openBox R_X r_X) ∧
      (∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0) ∧
      (∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X deg.q w‖ ≤ M_lam_rem) ∧
      (∀ w ∈ openBox R_X r_X,
        Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 ∧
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
            (out_in.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat)) ∧
      (∀ (pOrb : ℤ → Torus) (pH : ℤ → ℝ) (pVec : ℤ → ℝ × ℝ) (y : ℝ),
        |y| < R_X →
        IsConsistentSectionOrbit F k pOrb pH pVec →
        |pH a + X_off| ≤ C_B →
        (1 / 2 : ℝ) ≤ |Real.exp (pH J - h J) * (det2 (pVec J) v / d_J)| →
        (F.sec k).sheet (pOrb J) = (F.sec k).sheet (orb J) →
        (∃ m_turn : ℤ,
          (F.phaseLift k (pOrb J) + (m_turn : ℝ) - F.phaseLift k (orb J),
            (F.sec k).energy (pOrb J) - (F.sec k).energy (orb J)) =
            (Real.exp (-(h J) - X_off) * y / d_J) • v) →
        ‖(Real.exp (-2 * X_off) : ℂ) * lam_X (y : ℂ)‖ ≤
          4 * M_D * Real.exp C_B * Real.exp (-2 * X_off) + 4 * |det2 (pVec 0) (e 0)|) := by
  obtain ⟨out_X, out_in, L_aJ_X, L_Jz_X, lam_X, hK_eq, hu_last_eq, hlast_in, hu_in, hdeep_small,
    hγ_props, hγ_step, hlam_diff, hlam_real, hlam_rem, hBz_bd, hbox_all⟩ := hlam_at
  let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
  let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
  let v := if isP then T.axisP n ω else T.axisQ n ω
  let d_J := det2 (T.mainVec n r c ω J) v
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
  let s_X := Real.exp (x / 6 - X_off)
  let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let u_last := inwardDate a goNeg_out K_fix
  let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
  refine ⟨out_X, out_in, L_aJ_X, L_Jz_X, lam_X, hK_eq, hu_last_eq, hlast_in,
    fun i hi => ⟨(hγ_props i hi).1, (hγ_props i hi).2.1⟩, hγ_step, hlam_diff, hlam_real, hlam_rem,
    fun w hw => ⟨(hbox_all w hw).2.2.1, (hbox_all w hw).2.2.2.2.1,
      (hbox_all w hw).2.2.2.2.2.1, (hbox_all w hw).2.2.2.2.2.2⟩, ?_⟩
  have hκ_pos : 0 < (2 - T.lam) / 1000 := by linarith [T.lam_lt_two]
  have hsX_rad : s_X * (R_X + 1) ≤ Real.exp (8 * ((2 - T.lam) / 1000) * (x / 6)) :=
    hsX_R.trans (Real.one_le_exp (by positivity))
  have hin_small := inner_deep_small_of_poly_sb out_in T.lam_ge_one T.lam_lt_two hCtr_in hCB1 hx_pos
    (Real.exp_pos _) hsX_R hcons hord_in hlast_in hox_sub hsb_x hend_x hsh_x
    (fun t => (hgerm_gc (orb t) (hcons.2 t).1).2.1) hpoly_exp
  have hu_last_0 : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]
    by_cases hgn : goNeg_in = true
    · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in ⊢; omega
    · have hgf : goNeg_in = false := Bool.eq_false_iff.mpr hgn
      simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega
  have hin_sub := deepArm_u_arm_holo_and_step_on_subrange (R := s_X * (R_X + 1)) out_in
    0 (Fin.last out_in.numBlocks) (Nat.zero_le _) hκ_pos (by rw [hu_last_0, hcons.1, zero_add]; exact hsX_rad)
  simp only [out_in.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self] at hin_sub
  rw [hu_last_0] at hin_sub
  intro pOrb pH pVec y hy hpCons hpHa hdet_p0 hpShJ ⟨m_turn, hpDispJ⟩
  have hy_cb : (y : ℂ) ∈ closedBall (0 : ℂ) R_X := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy.le
  have hy_cb1 : (y : ℂ) ∈ closedBall (0 : ℂ) (R_X + 1) := closedBall_subset_closedBall (by linarith) hy_cb
  have hy_b1 : (y : ℂ) ∈ ball (0 : ℂ) (R_X + 1) := closedBall_subset_ball (by linarith) hy_cb
  have hy_b2 : (y : ℂ) ∈ ball (0 : ℂ) (R_X + 2) := closedBall_subset_ball (by linarith) hy_cb
  have hy_box : (y : ℂ) ∈ openBox R_X r_X := ⟨by simpa using lt_trans hy (by linarith), by simp; exact hrX⟩
  have hbox_y := hbox_all (y : ℂ) hy_box
  -- 1. Inner arm `[min J 0, max J 0]` propagation & transfer match
  have hsy_ball : (s_X : ℂ) * (y : ℂ) ∈ ball (0 : ℂ) (s_X * (R_X + 1)) := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
  have hinit_in_eq : out_in.u_arm J ((s_X : ℂ) * (y : ℂ)) =
      ofReal2 ((Real.exp (-(h J) - X_off) * y / d_J) • v) := by
    rw [out_in.u_arm_peak]; unfold centralVel ofReal2
    have hexp : s_X * Real.exp (-(h J + x / 6)) = Real.exp (-(h J) - X_off) := by
      dsimp [s_X]; rw [← Real.exp_add]; congr 1; ring
    have hC : (s_X : ℂ) * (Real.exp (-(h J + x / 6)) : ℂ) = (Real.exp (-(h J) - X_off) : ℂ) := by
      rw [← Complex.ofReal_mul, hexp]
    refine Prod.ext ?_ ?_ <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, matApp,
      transferMat_self, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, zero_add,
      Complex.ofReal_mul, Complex.ofReal_div])
    · linear_combination ((y : ℂ) * (v.1 : ℂ) / (d_J : ℂ)) * hC
    · linear_combination ((y : ℂ) * (v.2 : ℂ) / (d_J : ℂ)) * hC
  have hmatch_in := arm_real_orbit_transfer_match F (t₁ := min J 0) (t₂ := max J 0)
    (min_le_max) (!goNeg_in) hC hh_pos hh_lt1 hM_lt hC₁ hε hgc_emb hper_cyl hinj_cyl hsb_gc hsh_eps
    hback_deep hgerm_gc (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hpCons.2 i).1, (hpCons.2 i).2.2.1⟩)
    (u := fun i => out_in.u_arm i ((s_X : ℂ) * (y : ℂ)))
    (fun i hi => by
      have hre : (s_X : ℂ) * (y : ℂ) = ((s_X * y : ℝ) : ℂ) := by push_cast; rfl
      rw [hre]; exact (hin_sub.1 i hi).2.2 (s_X * y) (by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)))
    (fun i hi1 hi2 => (hin_sub.2 i hi1 hi2 _ hsy_ball).2)
    (fun i hi1 hi2 => Or.inl <| by
      have hm2 : min (J - i).natAbs (J - (i + 1)).natAbs < out_in.idx (Fin.last out_in.numBlocks) := by
        rw [hlast_in]
        by_cases hgn : goNeg_in = true
        · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in; omega
        · have hgf : goNeg_in = false := Bool.eq_false_iff.mpr hgn
          simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in; omega
      obtain ⟨r', hr1, hr2⟩ := cover_step_in_blocks out_in.idx_zero out_in.idx_strictMono hm2
      have hmem := mem_block_Icc_aux (J := J) (i := i) (a := out_in.idx r'.castSucc) (b := out_in.idx r'.succ)
        (goNeg := goNeg_in)
        (by
          have hle := out_in.idx_le r'.succ
          by_cases hgn : goNeg_in = true
          · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in ⊢; omega
          · have hgf : goNeg_in = false := Bool.eq_false_iff.mpr hgn
            simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega)
        (by
          have hle := out_in.idx_le r'.succ
          by_cases hgn : goNeg_in = true
          · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in ⊢; omega
          · have hgf : goNeg_in = false := Bool.eq_false_iff.mpr hgn
            simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega)
        hr1 hr2
      exact ⟨hin_small r' i hmem.1 i hmem.1 (y : ℂ) hy_cb1, hin_small r' i hmem.1 (i + 1) hmem.2 (y : ℂ) hy_cb1⟩)
    (by
      have ht0 : (if !goNeg_in then min J 0 else max J 0) = J := by
        by_cases hgn : goNeg_in = true
        · simp only [goNeg_in, hgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega
        · have hgf : goNeg_in = false := Bool.eq_false_iff.mpr hgn
          simp only [goNeg_in, hgf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢; omega
      dsimp only; rw [ht0, hinit_in_eq]
      have h1 := congrArg Prod.fst hpDispJ; have h2 := congrArg Prod.snd hpDispJ
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      refine ⟨hpShJ, ?_, m_turn, ?_⟩
      · simp only [ofReal2, Prod.smul_snd, smul_eq_mul, Complex.ofReal_re]; linarith only [h2]
      · simp only [ofReal2, Prod.smul_fst, smul_eq_mul, Complex.ofReal_re]; linarith only [h1])
  have hLJz_eq : ∀ w0, L_Jz_X (y : ℂ) w0 = matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0) w0 := by
    have hch := hbox_y.2.2.2.2.2.2
    have hmt := hmatch_in.2
    by_cases hgn : goNeg_in = true
    · simp only [goNeg_in, hgn, ↓reduceIte] at hord_in hch
      have hmin : min J 0 = 0 := min_eq_right hord_in.le
      have hmax : max J 0 = J := max_eq_left hord_in.le
      rw [hmin, hmax, sub_zero] at hmt; simp only [zero_add] at hmt
      intro w0
      have hL_id : (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((s_X : ℂ) * (y : ℂ)))) J.toNat) (L_Jz_X (y : ℂ) w0) = w0 :=
        congrArg (fun M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => M w0) hch
      rw [hmt] at hL_id
      have hpDet : ∀ i : ℤ, ((F.sec k).returnDeriv (pOrb i)).det = 1 := fun i => (hpCons.2 i).2.2.2.1
      calc L_Jz_X (y : ℂ) w0 = matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) (L_Jz_X (y : ℂ) w0) := by ext <;> simp [matAppComplex]
        _ = matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0 * transferMat (F.sec k).returnDeriv pOrb 0 J)
              (L_Jz_X (y : ℂ) w0) := by rw [transferMat_comp hpDet, transferMat_self]
        _ = matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0)
              (matAppComplex (transferMat (F.sec k).returnDeriv pOrb 0 J) (L_Jz_X (y : ℂ) w0)) := matAppComplex_mul _ _ _
        _ = matAppComplex (transferMat (F.sec k).returnDeriv pOrb J 0) w0 := by rw [hL_id]
    · have hgf : goNeg_in = false := Bool.eq_false_iff.mpr hgn
      simp only [goNeg_in, hgf, Bool.false_eq_true, ↓reduceIte] at hord_in hch
      have hmin : min J 0 = J := min_eq_left hord_in.le
      have hmax : max J 0 = 0 := max_eq_right hord_in.le
      rw [hmin, hmax, zero_sub] at hmt; rw [hch]; exact hmt
  -- 2. Outer arm `[min J a, max J a]` propagation & transfer match
  have hγ_J_eq : γ J (y : ℂ) = out_X.u_arm J (y : ℂ) := by
    dsimp only [γ, xArmCurve]
    have hle_last := out_X.idx_le (Fin.last out_X.numBlocks)
    rw [ite_eq_right_iff]; intro hnot; exfalso
    by_cases hgn : goNeg_out = true
    · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_last_eq hnot; omega
    · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
      simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq hnot; omega
  have hinit_out_eq : γ J (y : ℂ) = ofReal2 ((Real.exp (-(h J) - X_off) * y / d_J) • v) := by
    rw [hγ_J_eq, out_X.u_arm_peak]; unfold centralVel ofReal2
    have hexp : -(h J + X_off) = -(h J) - X_off := by ring
    refine Prod.ext ?_ ?_ <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, matApp,
      transferMat_self, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, zero_add,
      Complex.ofReal_mul, Complex.ofReal_div]; rw [hexp]; ring)
  have hmatch_out := arm_real_orbit_transfer_match F (t₁ := min J a) (t₂ := max J a)
    (min_le_max) (!goNeg_out) hC hh_pos hh_lt1 hM_lt hC₁ hε hgc_emb hper_cyl hinj_cyl hsb_gc hsh_eps
    hback_deep hgerm_gc (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hpCons.2 i).1, (hpCons.2 i).2.2.1⟩)
    (u := fun i => γ i (y : ℂ))
    (fun i hi => (hγ_props i hi).2.2 y (by linarith))
    (fun i hi1 hi2 => hγ_step i hi1 hi2 (y : ℂ) hy_b1)
    (fun i hi1 hi2 => by
      by_cases hdeep : min J u_last ≤ i ∧ i + 1 ≤ max J u_last
      · left
        have hle_last := out_X.idx_le (Fin.last out_X.numBlocks)
        have hγ_deep : ∀ t : ℤ, min J u_last ≤ t → t ≤ max J u_last → γ t (y : ℂ) = out_X.u_arm t (y : ℂ) := fun t ht1 ht2 => by
          dsimp only [γ, xArmCurve]; rw [ite_eq_right_iff]; intro hc; exfalso
          by_cases hgn : goNeg_out = true
          · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_last_eq ht1 ht2 hc; omega
          · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
            simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq ht1 ht2 hc; omega
        rw [hγ_deep i hdeep.1 (by omega), hγ_deep (i + 1) (by omega) hdeep.2]
        have hm2 : min (J - i).natAbs (J - (i + 1)).natAbs < out_X.idx (Fin.last out_X.numBlocks) := by
          by_cases hgn : goNeg_out = true
          · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_last_eq hdeep; omega
          · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
            simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq hdeep; omega
        obtain ⟨r', hr1, hr2⟩ := cover_step_in_blocks out_X.idx_zero out_X.idx_strictMono hm2
        have hmem := mem_block_Icc_aux (J := J) (i := i) (a := out_X.idx r'.castSucc) (b := out_X.idx r'.succ)
          (goNeg := goNeg_out)
          (by
            have hle := out_X.idx_strictMono.monotone (Fin.le_last r'.succ)
            by_cases hgn : goNeg_out = true
            · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_last_eq hdeep ⊢; omega
            · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
              simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq hdeep ⊢; omega)
          (by
            have hle := out_X.idx_strictMono.monotone (Fin.le_last r'.succ)
            by_cases hgn : goNeg_out = true
            · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_last_eq hdeep ⊢; omega
            · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
              simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq hdeep ⊢; omega)
          hr1 hr2
        exact ⟨hdeep_small r' i hmem.1 i hmem.1 (y : ℂ) hy_b2, hdeep_small r' i hmem.1 (i + 1) hmem.2 (y : ℂ) hy_b2⟩
      · right
        have hζ_cb : out_X.u_arm u_last (y : ℂ) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in := by
          have h1 := hu_in (y : ℂ) hy_cb1
          rw [mem_closedBall, dist_eq_norm,
            show out_X.u_arm u_last (y : ℂ) - ((0 : ℂ), (0 : ℂ)) = out_X.u_arm u_last (y : ℂ) by ext <;> simp,
            Prod.norm_def]
          have hc1 : ‖(out_X.u_arm u_last (y : ℂ)).1‖ ≤ norm2C (out_X.u_arm u_last (y : ℂ)) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          have hc2 : ‖(out_X.u_arm u_last (y : ℂ)).2‖ ≤ norm2C (out_X.u_arm u_last (y : ℂ)) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
          have hnn := Real.sqrt_nonneg (‖(out_X.u_arm u_last (y : ℂ)).1‖ ^ 2 + ‖(out_X.u_arm u_last (y : ℂ)).2‖ ^ 2)
          exact max_le (by unfold norm2C at h1 hc1; linarith) (by unfold norm2C at h1 hc2; linarith)
        have hγ_term : ∀ j ≤ K_fix, γ (inwardDate a goNeg_out j) (y : ℂ) = Ψ j (out_X.u_arm u_last (y : ℂ)) := fun j hj => by
          dsimp only [γ, xArmCurve]
          have heq : (inwardDate a goNeg_out j - a).natAbs = j := by
            by_cases hgn : goNeg_out = true
            · simp only [inwardDate, goNeg_out, hgn, ↓reduceIte]; omega
            · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
              simp only [inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte]; omega
          by_cases hlt : j < K_fix
          · have hc : min u_last a ≤ inwardDate a goNeg_out j ∧ inwardDate a goNeg_out j ≤ max u_last a ∧
                (inwardDate a goNeg_out j - a).natAbs < K_fix := by
              rw [heq]; refine ⟨?_, ?_, hlt⟩ <;>
                (by_cases hgn : goNeg_out = true
                 · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte]; omega
                 · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
                   simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte]; omega)
            rw [ite_eq_left_iff.mpr fun h => absurd hc h, heq]
          · have hjK : j = K_fix := by omega
            have hnot : ¬ (min u_last a ≤ inwardDate a goNeg_out j ∧ inwardDate a goNeg_out j ≤ max u_last a ∧
                (inwardDate a goNeg_out j - a).natAbs < K_fix) := by rw [heq]; omega
            rw [ite_eq_right_iff.mpr fun h => absurd h hnot, hjK, hΨ_id]; rfl
        have hnorm_re : ∀ j ≤ K_fix, |h_mult k * (γ (inwardDate a goNeg_out j) (y : ℂ)).2.re| < min (ε / 2) (C / 4) := fun j hj => by
          rw [hγ_term j hj, abs_mul, abs_of_pos hh_pos]
          have h1 : |(Ψ j (out_X.u_arm u_last (y : ℂ))).2.re| ≤ ‖Ψ j (out_X.u_arm u_last (y : ℂ))‖ :=
            (Complex.abs_re_le_norm _).trans (le_max_right _ _)
          exact (mul_lt_mul_of_pos_left (h1.trans_lt (hΨ_bd j hj _ hζ_cb)) hh_pos).trans (hR_small j hj)
        have hle_last := out_X.idx_le (Fin.last out_X.numBlocks)
        by_cases hgn : goNeg_out = true
        · simp only [u_last, inwardDate, goNeg_out, hgn, ↓reduceIte] at hord_out hu_last_eq hi1 hi2 hdeep hFterm ⊢
          set j : ℕ := (i - a).toNat
          have hj_lt : j < K_fix := by dsimp only [j]; omega
          have hi_eq : i = inwardDate a goNeg_out j := by simp only [inwardDate, goNeg_out, hgn, ↓reduceIte, j]; omega
          have hi1_eq : i + 1 = inwardDate a goNeg_out (j + 1) := by simp only [inwardDate, goNeg_out, hgn, ↓reduceIte, j]; omega
          refine ⟨by rw [hi_eq]; exact hact_term j hj_lt.le,
            by rw [hi1_eq]; exact hact_term (j + 1) (by omega),
            by rw [hi_eq]; exact hnorm_re j hj_lt.le,
            by rw [hi1_eq]; exact hnorm_re (j + 1) (by omega), ?_⟩
          have hmem : γ i (y : ℂ) ∈ ball ((0 : ℂ), (0 : ℂ)) (R_out j + 1) := by
            rw [hi_eq, hγ_term j hj_lt.le, mem_ball, dist_eq_norm,
              show Ψ j (out_X.u_arm u_last (y : ℂ)) - ((0 : ℂ), (0 : ℂ)) = Ψ j (out_X.u_arm u_last (y : ℂ)) by ext <;> simp]
            linarith [hΨ_bd j hj_lt.le _ hζ_cb]
          have hFt := hFterm j hj_lt
          have hdate : a + (j : ℤ) = i := by dsimp only [j]; omega
          rw [hdate] at hFt; exact hFt.differentiableAt (isOpen_ball.mem_nhds hmem)
        · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
          simp only [u_last, inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq hi1 hi2 hdeep hFterm ⊢
          set j : ℕ := (a - (i + 1)).toNat
          have hj_lt : j < K_fix := by dsimp only [j]; omega
          have hi1_eq : i + 1 = inwardDate a goNeg_out j := by simp only [inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte, j]; omega
          have hi_eq : i = inwardDate a goNeg_out (j + 1) := by simp only [inwardDate, goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte, j]; omega
          refine ⟨by rw [hi_eq]; exact hact_term (j + 1) (by omega),
            by rw [hi1_eq]; exact hact_term j hj_lt.le,
            by rw [hi_eq]; exact hnorm_re (j + 1) (by omega),
            by rw [hi1_eq]; exact hnorm_re j hj_lt.le, ?_⟩
          have hmem : γ i (y : ℂ) ∈ ball ((0 : ℂ), (0 : ℂ)) (R_out (j + 1) + 1) := by
            rw [hi_eq, hγ_term (j + 1) (by omega), mem_ball, dist_eq_norm,
              show Ψ (j + 1) (out_X.u_arm u_last (y : ℂ)) - ((0 : ℂ), (0 : ℂ)) = Ψ (j + 1) (out_X.u_arm u_last (y : ℂ)) by ext <;> simp]
            linarith [hΨ_bd (j + 1) (by omega) _ hζ_cb]
          have hFt := hFterm j hj_lt
          have hdate : a - ((j + 1 : ℕ) : ℤ) = i := by dsimp only [j]; push_cast; omega
          rw [hdate] at hFt; exact hFt.differentiableAt (isOpen_ball.mem_nhds hmem))
    (by
      have ht0 : (if !goNeg_out then min J a else max J a) = J := by
        by_cases hgn : goNeg_out = true
        · simp only [goNeg_out, hgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hord_out ⊢; omega
        · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
          simp only [goNeg_out, hgf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_out ⊢; omega
      dsimp only; rw [ht0, hinit_out_eq]
      have h1 := congrArg Prod.fst hpDispJ; have h2 := congrArg Prod.snd hpDispJ
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      refine ⟨hpShJ, ?_, m_turn, ?_⟩
      · simp only [ofReal2, Prod.smul_snd, smul_eq_mul, Complex.ofReal_re]; linarith only [h2]
      · simp only [ofReal2, Prod.smul_fst, smul_eq_mul, Complex.ofReal_re]; linarith only [h1])
  have hLaJ_eq : ∀ w0, L_aJ_X (y : ℂ) w0 = matAppComplex (transferMat (F.sec k).returnDeriv pOrb a J) w0 := by
    have hch := hbox_y.2.2.2.2.2.1
    have hmt := hmatch_out.2
    by_cases hgn : goNeg_out = true
    · simp only [goNeg_out, hgn, ↓reduceIte] at hord_out hch
      have hmin : min J a = a := min_eq_right hord_out.le
      have hmax : max J a = J := max_eq_left hord_out.le
      rw [hmin, hmax] at hmt; simp only [γ, u_last, goNeg_out, hgn] at hmt
      rw [← hch]; exact hmt
    · have hgf : goNeg_out = false := Bool.eq_false_iff.mpr hgn
      simp only [goNeg_out, hgf, Bool.false_eq_true, ↓reduceIte] at hord_out hch
      have hmin : min J a = J := min_eq_left hord_out.le
      have hmax : max J a = a := max_eq_right hord_out.le
      rw [hmin, hmax] at hmt; simp only [γ, u_last, goNeg_out, hgf] at hmt
      intro w0
      have hL_id : (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (xArmCurve out_X.u_arm Ψ a (inwardDate a false K_fix) K_fix (J + (s : ℤ)) (y : ℂ))) (a - J).toNat)
          (L_aJ_X (y : ℂ) w0) = w0 :=
        congrArg (fun M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => M w0) hch
      rw [hmt] at hL_id
      have hpDet : ∀ i : ℤ, ((F.sec k).returnDeriv (pOrb i)).det = 1 := fun i => (hpCons.2 i).2.2.2.1
      calc L_aJ_X (y : ℂ) w0 = matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) (L_aJ_X (y : ℂ) w0) := by ext <;> simp [matAppComplex]
        _ = matAppComplex (transferMat (F.sec k).returnDeriv pOrb a J * transferMat (F.sec k).returnDeriv pOrb J a)
              (L_aJ_X (y : ℂ) w0) := by rw [transferMat_comp hpDet, transferMat_self]
        _ = matAppComplex (transferMat (F.sec k).returnDeriv pOrb a J)
              (matAppComplex (transferMat (F.sec k).returnDeriv pOrb J a) (L_aJ_X (y : ℂ) w0)) := matAppComplex_mul _ _ _
        _ = matAppComplex (transferMat (F.sec k).returnDeriv pOrb a J) w0 := by rw [hL_id]
  -- 3. `B_z_X y` identity + lower bound `‖det2C (ofReal2 (e 0)) (B_z_X y)‖ ≥ 1/2`
  have hBz_eq : (Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ) =
      L_Jz_X (y : ℂ) (ofReal2 ((Real.exp (-(h J)) / d_J) • v)) :=
    Bz_X_eq_LJz_apply out_in T.lam_lt_two hcons hord_in hlast_in hsX_rad
      (fun t => (hgerm_gc (orb t) (hcons.2 t).1).2.2.2.2.2.1) hy_b1 hbox_y.2.2.2.2.2.2
  have hdet_e0 : (1 / 2 : ℝ) ≤ ‖Step3.det2C (ofReal2 (e 0))
      ((Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ))‖ := by
    let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / d_J) • v)
    have hdetW : Step3.det2C (ofReal2 (e 0)) (ofReal2 W_z) = 1 := by
      have hDet : ∀ i : ℤ, ((F.sec k).returnDeriv (orb i)).det = 1 := fun i => (hcons.2 i).2.2.2.1
      have hT : matAppComplex (transferMat (F.sec k).returnDeriv orb J 0) (ofReal2 (e J)) =
          (Real.exp (-(h J)) : ℂ) • ofReal2 (e 0) := by
        have h1 := consistent_transfer_vec hcons J 0
        rw [hcons.1, zero_sub] at h1; rw [matAppComplex_ofReal2, h1]; ext <;> simp [ofReal2, h, e]
      have h1 := det2C_matAppComplex_eq_of_det_one (transferMat (F.sec k).returnDeriv orb J 0)
        (transferMat_det hDet J 0) (ofReal2 (e J)) (ofReal2 ((Real.exp (-(h J)) / d_J) • v))
      rw [hT, matAppComplex_ofReal2] at h1
      have hsm : Step3.det2C ((Real.exp (-(h J)) : ℂ) • ofReal2 (e 0)) (ofReal2 W_z) =
          (Real.exp (-(h J)) : ℂ) * Step3.det2C (ofReal2 (e 0)) (ofReal2 W_z) := by
        unfold Step3.det2C; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsm] at h1
      have hd_ne : d_J ≠ 0 := by
        intro h0; dsimp only [d_J] at h0; rw [h0, div_zero, mul_zero, abs_zero] at hdet_p0; linarith
      have hrhs : Step3.det2C (ofReal2 (e J)) (ofReal2 ((Real.exp (-(h J)) / d_J) • v)) = (Real.exp (-(h J)) : ℂ) := by
        unfold Step3.det2C ofReal2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have h2 : (e J).1 * (Real.exp (-(h J)) / d_J * v.2) - (e J).2 * (Real.exp (-(h J)) / d_J * v.1) = Real.exp (-(h J)) := by
          have : (e J).1 * v.2 - (e J).2 * v.1 = d_J := rfl
          field_simp [hd_ne]; linarith [mul_comm (Real.exp (-(h J))) d_J]
        exact_mod_cast h2
      rw [hrhs] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (h1.trans (mul_one _).symm)
    have hdiff_det : Step3.det2C (ofReal2 (e 0))
        ((Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ)) - 1 =
        Step3.det2C (ofReal2 (e 0))
          ((Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ) - ofReal2 W_z) := by
      rw [← hdetW]; unfold Step3.det2C; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have he0_1 : norm2C (ofReal2 (e 0)) = 1 := by rw [norm2C_ofReal2_eq]; exact (hcons.2 0).2.2.2.2.1
    have hbd_sub : ‖Step3.det2C (ofReal2 (e 0))
        ((Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ)) - 1‖ ≤ 1 / 2 := by
      rw [hdiff_det]
      set diffV : ℂ × ℂ := (Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ) - ofReal2 W_z
      have hBz_le : norm2C diffV ≤ Real.exp (-(15 / 6 : ℝ) * deg.κ * x) := (hBz_bd (y : ℂ) hy_cb).1
      calc ‖Step3.det2C (ofReal2 (e 0)) diffV‖ ≤ 2 * norm2C (ofReal2 (e 0)) * norm2C diffV := norm_det2C_le _ _
        _ = 2 * norm2C diffV := by rw [he0_1, mul_one]
        _ ≤ 2 * Real.exp (-(15 / 6 : ℝ) * deg.κ * x) := by linarith only [hBz_le]
        _ ≤ 1 / 2 := hdet_small
    have htri := norm_sub_norm_le (1 : ℂ) (Step3.det2C (ofReal2 (e 0))
      ((Real.exp X_off : ℂ) • deriv (fun t => out_in.u_arm 0 ((s_X : ℂ) * t)) (y : ℂ)))
    rw [norm_one, norm_sub_rev] at htri; linarith only [htri, hbd_sub]
  exact lam_X_det_bound_at_real hpCons hLaJ_eq hLJz_eq hBz_eq hbox_y.1 hpHa hdet_e0 hdet_p0 hbox_y.2.2.2.2.1

end

end SmallParameterStandardMap.R22.Step6
