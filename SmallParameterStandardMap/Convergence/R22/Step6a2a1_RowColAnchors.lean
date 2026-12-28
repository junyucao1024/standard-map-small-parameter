module

public import SmallParameterStandardMap.Convergence.R22.Step6a1b_AnchorExteriorArm
public import SmallParameterStandardMap.Convergence.R22.Step0a_FramesAndSecant

@[expose] public section

/-!
# R22 Step 6a2a1: Row/Column Anchor `ExteriorArmSeq` & Exact Peak Derivative (`R22` L99–107)

Specializes `Step6a1b` to any good sample `ω` satisfying `GoodTwoPeakOmega`:
1. `goodOmega_x_off_top`: divergence of `x_off n ω → ∞` and `ℓ_n = b_edge - x_off → ∞`.
2. `deriv_u_arm_zero_eq_centralVel`: exact derivative at `t = 0` along any `DeepArmMotionOutput`.
3. `rowAnchorExteriorArmSeq` & `colAnchorExteriorArmSeq`: `ExteriorArmSeq F` for every row anchor
   `(i + 1, 0)` (`i < M_idx`) and column anchor `(0, j + 1)` (`j < M_idx`).
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Divergence of `x_off` and `ℓ_n` under `GoodTwoPeakOmega` -/

lemma goodOmega_x_off_top {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω) :
    Tendsto (fun n => T.x_off n ω) atTop atTop ∧
    Tendsto (fun n => T.b_edge n ω - T.x_off n ω) atTop atTop := by
  obtain ⟨_, _, n₀, _, _, hlaw⟩ := hω.array_laws
  have h1 : Tendsto (fun n => (1 / 32 : ℝ) * T.D_band n ω) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 32) hω.D_top
  refine ⟨tendsto_atTop_mono' atTop ?_ h1, tendsto_atTop_mono' atTop ?_ h1⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (hlaw n hn).2.2.2.2.1.trans (min_le_left _ _)
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (hlaw n hn).2.2.2.2.1.trans (min_le_right _ _)

/-! ## 2. Exact Derivative at `t = 0` Along Any `DeepArmMotionOutput` -/

lemma deriv_u_arm_zero_eq_centralVel {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {H : ℤ → ℝ} {J_peak : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ}
    {v_J : ℝ × ℝ} {d_J κ C_tr C_adj M_cut : ℝ}
    (hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1)
    (hgerm : ∀ t : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧
      (∀ ζ ∈ U_r,
        let x₀ : ℂ := (F.phaseLift k (orb t) : ℂ)
        let w₀ : ℂ := ((F.sec k).energy (orb t) : ℂ)
        let sh₀ : Bool := (F.sec k).sheet (orb t)
        let base := F.sectionLiftStep k sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
        germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ u v : ℝ,
        let w := matApp ((F.sec k).returnDeriv (orb t)) (u, v)
        fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr C_adj M_cut) :
    ∀ s : Fin (out.numBlocks + 1),
      let u_s := if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)
      deriv (out.u_arm u_s) 0 =
        ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J u_s) := by
  have hstep : ∀ (r : Fin out.numBlocks) (i : ℤ),
      let u_r := if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)
      let u_next := if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ)
      min u_r u_next ≤ i → i < max u_r u_next →
      ∀ v : ℝ × ℝ,
        deriv (out.u_arm i) 0 = ofReal2 v →
        deriv (out.u_arm (i + 1)) 0 = ofReal2 (matApp ((F.sec k).returnDeriv (orb i)) v) := by
    intro r i u_r u_next hi1 hi2 v hv
    obtain ⟨germFwd, hgd, hgeq, hgfd⟩ := hgerm i
    have hbb := out.block_bounds r
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * H u_r)) := mem_ball_self (Real.exp_pos _)
    have hi_mem : i ∈ Finset.Icc (min u_r u_next) (max u_r u_next) := Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩
    have hui_diff : DifferentiableAt ℂ (out.u_arm i) 0 :=
      (hbb.1 i hi_mem).2.1.differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hui_0 : out.u_arm i 0 = (0, 0) := (hbb.1 i hi_mem).1
    have h0_Ur : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } := by
      have := (hbb.2 i hi1 hi2 0 h0_mem).1; rwa [hui_0] at this
    have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hgd0 : HasFDerivAt germFwd (fderiv ℂ germFwd (0, 0)) (out.u_arm i 0) := by
      rw [hui_0]; exact (hgd.differentiableAt (hU_open.mem_nhds h0_Ur)).hasFDerivAt
    have hcomp := hgd0.comp_hasDerivAt 0 hui_diff.hasDerivAt
    have hev : (fun t => germFwd (out.u_arm i t)) =ᶠ[𝓝 (0 : ℂ)] out.u_arm (i + 1) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun t ht => by
        dsimp only; have hst := hbb.2 i hi1 hi2 t ht
        rw [hgeq (out.u_arm i t) hst.1, hst.2]
    have hder := (hcomp.congr_of_eventuallyEq hev.symm).deriv
    rw [hder, hv]; exact hgfd v.1 v.2
  have hstep_bwd : ∀ (r : Fin out.numBlocks) (i : ℤ),
      let u_r := if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)
      let u_next := if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ)
      min u_r u_next ≤ i → i < max u_r u_next →
      ∀ v : ℝ × ℝ,
        deriv (out.u_arm (i + 1)) 0 = ofReal2 v →
        deriv (out.u_arm i) 0 = ofReal2 (matApp ((F.sec k).returnDeriv (orb i))⁻¹ v) := by
    intro r i u_r u_next hi1 hi2 v hv
    obtain ⟨germFwd, hgd, hgeq, hgfd⟩ := hgerm i
    have hbb := out.block_bounds r
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * H u_r)) := mem_ball_self (Real.exp_pos _)
    have hi_mem : i ∈ Finset.Icc (min u_r u_next) (max u_r u_next) := Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩
    have hui_diff : DifferentiableAt ℂ (out.u_arm i) 0 :=
      (hbb.1 i hi_mem).2.1.differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hui_0 : out.u_arm i 0 = (0, 0) := (hbb.1 i hi_mem).1
    have h0_Ur : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } := by
      have := (hbb.2 i hi1 hi2 0 h0_mem).1; rwa [hui_0] at this
    have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hgd0 : HasFDerivAt germFwd (fderiv ℂ germFwd (0, 0)) (out.u_arm i 0) := by
      rw [hui_0]; exact (hgd.differentiableAt (hU_open.mem_nhds h0_Ur)).hasFDerivAt
    have hcomp := hgd0.comp_hasDerivAt 0 hui_diff.hasDerivAt
    have hev : (fun t => germFwd (out.u_arm i t)) =ᶠ[𝓝 (0 : ℂ)] out.u_arm (i + 1) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun t ht => by
        dsimp only; have hst := hbb.2 i hi1 hi2 t ht
        rw [hgeq (out.u_arm i t) hst.1, hst.2]
    have hder : fderiv ℂ germFwd (0, 0) (deriv (out.u_arm i) 0) = ofReal2 v := by
      rw [← hv]; exact (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm
    set A := (F.sec k).returnDeriv (orb i)
    have hfd_lin : ∀ w : ℂ × ℂ, fderiv ℂ germFwd (0, 0) w = matAppComplex A w := fun w => by
      have hw : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul]
      have h10 := hgfd 1 0; have h01 := hgfd 0 1
      simp only [Complex.ofReal_one, Complex.ofReal_zero] at h10 h01
      rw [h10, h01]; ext <;> simp [matAppComplex, matApp] <;> ring
    rw [hfd_lin] at hder
    have hAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hdet i]; exact isUnit_one)
    calc deriv (out.u_arm i) 0 = matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) (deriv (out.u_arm i) 0) :=
          (matAppComplex_one _).symm
      _ = matAppComplex (A⁻¹ * A) (deriv (out.u_arm i) 0) := by rw [hAinv]
      _ = matAppComplex A⁻¹ (matAppComplex A (deriv (out.u_arm i) 0)) := matAppComplex_mul _ _ _
      _ = matAppComplex A⁻¹ (ofReal2 v) := by rw [hder]
      _ = ofReal2 (matApp A⁻¹ v) := by ext <;> simp [matAppComplex, matApp, ofReal2]
  have hind : ∀ s : ℕ, (hs : s ≤ out.numBlocks) →
      let u_s := if goNeg then J_peak - (out.idx ⟨s, Nat.lt_succ_of_le hs⟩ : ℤ)
                 else J_peak + (out.idx ⟨s, Nat.lt_succ_of_le hs⟩ : ℤ)
      deriv (out.u_arm u_s) 0 =
        ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J u_s) := by
    intro s; induction s with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le out.numBlocks)⟩ : Fin (out.numBlocks + 1)) = 0 := rfl
      dsimp only; rw [h0, out.idx_zero]; simp only [Nat.cast_zero, sub_zero, add_zero, ite_self]
      have hfn : out.u_arm J_peak = fun t : ℂ => t • ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J J_peak) :=
        funext out.u_arm_peak
      rw [hfn]; exact ((hasDerivAt_id (0 : ℂ)).smul_const _).deriv.trans (one_smul _ _)
    | succ s ih =>
      intro hs
      set r : Fin out.numBlocks := ⟨s, hs⟩
      have hr_cast : r.castSucc = ⟨s, Nat.lt_succ_of_le (Nat.le_of_succ_le hs)⟩ := rfl
      have hr_lt : out.idx r.castSucc < out.idx r.succ := out.idx_strictMono (Fin.castSucc_lt_succ (i := r))
      have hih := ih (Nat.le_of_succ_le hs)
      rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn
      · simp only [hgn, ↓reduceIte] at hih ⊢
        have hstep_d : ∀ d : ℕ, (d : ℤ) ≤ (out.idx r.succ : ℤ) - (out.idx r.castSucc : ℤ) →
            deriv (out.u_arm (J_peak - (out.idx r.castSucc : ℤ) - d)) 0 =
              ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
                (J_peak - (out.idx r.castSucc : ℤ) - d)) := fun d => by
          induction d with
          | zero => intro _; simpa [hr_cast] using hih
          | succ d ihd =>
            intro hd
            have h1 := ihd (by omega)
            have h2 := hstep_bwd r (J_peak - (out.idx r.castSucc : ℤ) - d - 1)
              (by simp only [hgn, ↓reduceIte]; omega)
              (by simp only [hgn, ↓reduceIte]; omega) _ (by simpa only [sub_add_cancel] using h1)
            rw [show J_peak - (out.idx r.castSucc : ℤ) - ((d + 1 : ℕ) : ℤ) =
                J_peak - (out.idx r.castSucc : ℤ) - (d : ℤ) - 1 by push_cast; ring, h2]
            congr 1; unfold centralVel
            have htb : transferMat (F.sec k).returnDeriv orb
                (J_peak - (out.idx r.castSucc : ℤ) - d) (J_peak - (out.idx r.castSucc : ℤ) - d - 1) =
                ((F.sec k).returnDeriv (orb (J_peak - (out.idx r.castSucc : ℤ) - d - 1)))⁻¹ := by
              simpa only [sub_add_cancel] using transferMat_step_bwd hdet (J_peak - (out.idx r.castSucc : ℤ) - d - 1)
            rw [← matApp_mul, ← htb, transferMat_comp hdet]
        have h := hstep_d (out.idx r.succ - out.idx r.castSucc) (by omega)
        have heq : J_peak - (out.idx r.castSucc : ℤ) - ((out.idx r.succ - out.idx r.castSucc : ℕ) : ℤ) =
            J_peak - (out.idx ⟨s + 1, Nat.lt_succ_of_le hs⟩ : ℤ) := by
          have : r.succ = ⟨s + 1, Nat.lt_succ_of_le hs⟩ := rfl
          rw [← this]; omega
        rwa [heq] at h
      · simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hih ⊢
        have hstep_d : ∀ d : ℕ, (d : ℤ) ≤ (out.idx r.succ : ℤ) - (out.idx r.castSucc : ℤ) →
            deriv (out.u_arm (J_peak + (out.idx r.castSucc : ℤ) + d)) 0 =
              ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
                (J_peak + (out.idx r.castSucc : ℤ) + d)) := fun d => by
          induction d with
          | zero => intro _; simpa [hr_cast] using hih
          | succ d ihd =>
            intro hd
            have h1 := ihd (by omega)
            have h2 := hstep r (J_peak + (out.idx r.castSucc : ℤ) + d)
              (by simp only [hgn, Bool.false_eq_true, ↓reduceIte]; omega)
              (by simp only [hgn, Bool.false_eq_true, ↓reduceIte]; omega) _ h1
            rw [show J_peak + (out.idx r.castSucc : ℤ) + ((d + 1 : ℕ) : ℤ) =
                (J_peak + (out.idx r.castSucc : ℤ) + (d : ℤ)) + 1 by push_cast; ring, h2]
            congr 1; unfold centralVel
            rw [← matApp_mul, ← transferMat_step_fwd (F.sec k).returnDeriv orb
              (J_peak + (out.idx r.castSucc : ℤ) + d), transferMat_comp hdet]
        have h := hstep_d (out.idx r.succ - out.idx r.castSucc) (by omega)
        have heq : J_peak + (out.idx r.castSucc : ℤ) + ((out.idx r.succ - out.idx r.castSucc : ℕ) : ℤ) =
            J_peak + (out.idx ⟨s + 1, Nat.lt_succ_of_le hs⟩ : ℤ) := by
          have : r.succ = ⟨s + 1, Nat.lt_succ_of_le hs⟩ := rfl
          rw [← this]; omega
        rwa [heq] at h
  exact fun s => hind s.val (Nat.le_of_lt_succ s.isLt)

/-! ## 3. Row and Column Anchor `ExteriorArmSeq F` Specializations -/

theorem rowAnchorExteriorArmSeq {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hR23 : RegularProfilesProp) (hDp_pos : 0 < D_plus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {i : ℕ} (hi : i < M_idx) :
    ∃ EA : ExteriorArmSeq F,
      EA.S.D_plus = D_plus ∧ EA.S.D_minus = D_minus ∧ EA.S.ks = (fun n => ks (T.sub n)) ∧
      EA.S.orb = (fun n => T.mainOrb n (i + 1) 0 ω) ∧
      EA.S.o_ext = (fun n => T.extP_x n (i + 1) 0 ω) ∧
      EA.S.inwardFwd = T.pOnLeft ∧ EA.S.s₀ = T.sP i ω ∧
      EA.A = (T.P_mark i ω).label.scale ∧ EA.d = (T.P_mark i ω).label.schedule ∧
      EA.i_sched.val = (T.P_mark i ω).point.1.val ∧
      EA.E_ang = (T.P_mark i ω).E ∧ EA.Y_ang = (T.P_mark i ω).Y ∧
      (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)) =
        canonicalRadianLift (T.P_mark i ω).point.2 ∧
      EA.H = (fun n t => T.mainH n (i + 1) 0 ω t + T.x_off n ω) ∧
      EA.armLen = (fun n => (T.dateP n (i + 1) 0 ω - T.extP_x n (i + 1) 0 ω).natAbs) ∧
      EA.v_J = (fun n => T.axisP n ω) ∧
      EA.d_J = (fun n => det2 (T.mainVec n (i + 1) 0 ω (T.dateP n (i + 1) 0 ω)) (T.axisP n ω)) ∧
      EA.κ = (2 - T.lam) / 1000 := by
  obtain ⟨sh₀, hsh, hscale, hidx, hs_lim, hpt_lim, hE_lim⟩ := hω.anchor_P i hi
  obtain ⟨χ, hreg⟩ := (hω.reg_marks.1 i).2.2
  have hlab := hω.labels.2.2.1 i
  obtain ⟨C_B, _, n₀, hCB, _, hlaw⟩ := hω.array_laws
  have hW_mul : (T.P_mark i ω).label.multiplier = (inwardFrame (T.sP i ω) T.pOnLeft).det := by
    rw [hlab.2.2.1]; cases T.pOnLeft <;>
      simp [inwardFrame, actionFrame, reversalFrame, Matrix.det_fin_two] <;> ring
  have hE_lim' : Tendsto (fun n =>
      let z := T.mainOrb n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω)
      let s := (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z
      Real.exp (T.mainH n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω) + T.x_off n ω) •
        matApp (inwardFrame s T.pOnLeft)⁻¹ (T.mainVec n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω)))
      atTop (𝓝 (T.P_mark i ω).E) := by
    refine hE_lim.congr fun n => ?_; cases T.pOnLeft <;> rfl
  have hcons_ev : ∀ᶠ n in atTop,
      IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n (i + 1) 0 ω)
        (T.mainH n (i + 1) 0 ω) (T.mainVec n (i + 1) 0 ω) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact ((hlaw n hn).2.2.2.2.2.2.2.2.2 (i + 1) hi 0 (Nat.zero_le _)).1
  have hord_ev : ∀ᶠ n in atTop,
      (if T.pOnLeft then T.extP_x n (i + 1) 0 ω < T.dateP n (i + 1) 0 ω ∧ T.dateP n (i + 1) 0 ω < T.extQ_x n (i + 1) 0 ω
        else T.extQ_x n (i + 1) 0 ω < T.dateP n (i + 1) 0 ω ∧ T.dateP n (i + 1) 0 ω < T.extP_x n (i + 1) 0 ω) ∧
      T.x_off n ω ≤ T.mainH n (i + 1) 0 ω (T.dateP n (i + 1) 0 ω) + T.x_off n ω ∧
      |T.mainH n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω) + T.x_off n ω| ≤ C_B ∧
      |T.mainH n (i + 1) 0 ω (T.extQ_x n (i + 1) 0 ω) + T.x_off n ω| ≤ C_B ∧
      norm2 (T.axisP n ω) = 1 ∧
      1 / Real.sqrt 2 ≤ det2 (T.mainVec n (i + 1) 0 ω (T.dateP n (i + 1) 0 ω)) (T.axisP n ω) ∧
      (∀ s : ℤ, min (T.dateP n (i + 1) 0 ω) (T.extP_x n (i + 1) 0 ω) ≤ s →
        s ≤ max (T.dateP n (i + 1) 0 ω) (T.extP_x n (i + 1) 0 ω) →
        T.mainH n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω) ≤ T.mainH n (i + 1) 0 ω s) ∧
      (∀ t : ℤ, (F.sec (ks (T.sub n))).stepBound (T.mainOrb n (i + 1) 0 ω t) ≤
        C_B * (2 + (min (t - T.extP_x n (i + 1) 0 ω).natAbs (t - T.extQ_x n (i + 1) 0 ω).natAbs : ℝ)) ^ C_B) ∧
      (∀ t : ℤ, min (T.dateP n (i + 1) 0 ω) (T.extP_x n (i + 1) 0 ω) ≤ t →
        t ≤ max (T.dateP n (i + 1) 0 ω) (T.extP_x n (i + 1) 0 ω) →
        ∀ s : ℤ, min (T.dateP n (i + 1) 0 ω) t ≤ s → s ≤ max (T.dateP n (i + 1) 0 ω) t →
          T.x_off n ω + T.mainH n (i + 1) 0 ω t ≤ T.lam * (T.x_off n ω + T.mainH n (i + 1) 0 ω s) + C_B) ∧
      (∀ t : ℤ, min (T.extP_x n (i + 1) 0 ω) (T.extQ_x n (i + 1) 0 ω) ≤ t →
        t ≤ max (T.extP_x n (i + 1) 0 ω) (T.extQ_x n (i + 1) 0 ω) →
        ((min (t - T.extP_x n (i + 1) 0 ω).natAbs (t - T.extQ_x n (i + 1) 0 ω).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
          T.x_off n ω + T.mainH n (i + 1) 0 ω t) ∧
      HasScaleTransferDisks F (ks (T.sub n)) (T.mainOrb n (i + 1) 0 ω) (T.extP_x n (i + 1) 0 ω) ((M_idx + 1 : ℕ) : ℝ) C_B ∧
      HasScaleTransferDisks F (ks (T.sub n)) (T.mainOrb n (i + 1) 0 ω) (T.extQ_x n (i + 1) 0 ω) ((M_idx + 1 : ℕ) : ℝ) C_B := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hL := hlaw n hn
    have hrc := hL.2.2.2.2.2.2.2.2.2 (i + 1) hi 0 (Nat.zero_le _)
    have hord := hrc.2.2.1
    have hD1 : 1 ≤ T.D_band n ω := hL.2.1
    have hDb : T.D_band n ω ≤ T.b_edge n ω := hL.2.2.1
    have hhtQ : |T.mainH n (i + 1) 0 ω (T.dateQ n (i + 1) 0 ω) - T.b_edge n ω| ≤ (T.D_band n ω)⁻¹ := hrc.2.2.2.1
    have hhtP : T.mainH n (i + 1) 0 ω (T.dateQ n (i + 1) 0 ω) ≤ T.mainH n (i + 1) 0 ω (T.dateP n (i + 1) 0 ω) := hrc.2.2.2.2.1
    have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
    have hhtP_nn : 0 ≤ T.mainH n (i + 1) 0 ω (T.dateP n (i + 1) 0 ω) := by
      have := neg_abs_le (T.mainH n (i + 1) 0 ω (T.dateQ n (i + 1) 0 ω) - T.b_edge n ω); linarith
    refine ⟨?_, by linarith,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.1, hrc.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun t => (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).1,
      fun t ht1 ht2 s hs1 hs2 =>
        (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
          (by omega) (by omega)).2 s hs1 hs2,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  exact mkAnchorExteriorArmSeq hR23 hDp_pos (fun n => hks_pos (T.sub n))
    (hks_lim.comp T.strictMono_sub.tendsto_atTop) (hh_lim.comp T.strictMono_sub.tendsto_atTop)
    (hDp.comp T.strictMono_sub.tendsto_atTop) (hDm.comp T.strictMono_sub.tendsto_atTop)
    T.lam_ge_one T.lam_lt_two hCB (by exact_mod_cast Nat.succ_pos M_idx)
    hlab.1 hlab.2.1.le hlab.2.2.2.1 hscale hidx hW_mul hreg
    (goodOmega_x_off_top hω).1 hsh hs_lim hpt_lim hE_lim' hcons_ev hord_ev

theorem colAnchorExteriorArmSeq {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hR23 : RegularProfilesProp) (hDp_pos : 0 < D_plus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {j : ℕ} (hj : j < M_idx) :
    ∃ EA : ExteriorArmSeq F,
      EA.S.D_plus = D_plus ∧ EA.S.D_minus = D_minus ∧ EA.S.ks = (fun n => ks (T.sub n)) ∧
      EA.S.orb = (fun n => T.mainOrb n 0 (j + 1) ω) ∧
      EA.S.o_ext = (fun n => T.extQ_x n 0 (j + 1) ω) ∧
      EA.S.inwardFwd = !T.pOnLeft ∧ EA.S.s₀ = T.sQ j ω ∧
      EA.A = (T.Q_mark j ω).label.scale ∧ EA.d = (T.Q_mark j ω).label.schedule ∧
      EA.i_sched.val = (T.Q_mark j ω).point.1.val ∧
      EA.E_ang = (T.Q_mark j ω).E ∧ EA.Y_ang = (T.Q_mark j ω).Y ∧
      (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)) =
        canonicalRadianLift (T.Q_mark j ω).point.2 ∧
      EA.H = (fun n t => T.mainH n 0 (j + 1) ω t + T.x_off n ω) ∧
      EA.armLen = (fun n => (T.dateQ n 0 (j + 1) ω - T.extQ_x n 0 (j + 1) ω).natAbs) ∧
      EA.v_J = (fun n => T.axisQ n ω) ∧
      EA.d_J = (fun n => det2 (T.mainVec n 0 (j + 1) ω (T.dateQ n 0 (j + 1) ω)) (T.axisQ n ω)) ∧
      EA.κ = (2 - T.lam) / 1000 := by
  obtain ⟨sh₀, hsh, hscale, hidx, hs_lim, hpt_lim, hE_lim⟩ := hω.anchor_Q j hj
  obtain ⟨χ, hreg⟩ := (hω.reg_marks.2 j).2.2
  have hlab := hω.labels.2.2.2 j
  obtain ⟨C_B, _, n₀, hCB, _, hlaw⟩ := hω.array_laws
  have hW_mul : (T.Q_mark j ω).label.multiplier = (inwardFrame (T.sQ j ω) (!T.pOnLeft)).det := by
    rw [hlab.2.2.1]; cases T.pOnLeft <;>
      simp [inwardFrame, actionFrame, reversalFrame, Matrix.det_fin_two] <;> ring
  have hscale' : (T.Q_mark j ω).label.scale =
      2 * Real.pi * (if 0 < T.sQ j ω then sheetD D_plus D_minus (if !T.pOnLeft then sh₀ else if 0 < T.sQ j ω then sh₀ else !sh₀) else D_plus) /
        |T.sQ j ω| := by
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hscale ⊢ <;> exact hscale
  have hidx' : (T.Q_mark j ω).point.1.val =
      (if 0 < T.sQ j ω then 0 else if (if !T.pOnLeft then sh₀ else if 0 < T.sQ j ω then sh₀ else !sh₀) then 0 else 1) := by
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hidx ⊢ <;> exact hidx
  have hpt_lim' : Tendsto (fun n =>
      let k := ks (T.sub n); let z := T.mainOrb n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω)
      let s := (F.sec k).action (h_mult k) z
      let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
      let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
      if !T.pOnLeft then ((qr : RadianCircle), (pr : RadianCircle))
      else (-(pr : RadianCircle), -(qr : RadianCircle))) atTop (𝓝 (T.Q_mark j ω).point.2) := by
    refine hpt_lim.congr fun n => ?_; cases T.pOnLeft <;> rfl
  have hE_lim' : Tendsto (fun n =>
      let z := T.mainOrb n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω)
      let s := (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n))) z
      Real.exp (T.mainH n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω) + T.x_off n ω) •
        matApp (inwardFrame s (!T.pOnLeft))⁻¹ (T.mainVec n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω)))
      atTop (𝓝 (T.Q_mark j ω).E) := by
    refine hE_lim.congr fun n => ?_; cases T.pOnLeft <;> rfl
  have hcons_ev : ∀ᶠ n in atTop,
      IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n 0 (j + 1) ω)
        (T.mainH n 0 (j + 1) ω) (T.mainVec n 0 (j + 1) ω) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact ((hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) (j + 1) hj).1
  have hord_ev : ∀ᶠ n in atTop,
      (if !T.pOnLeft then T.extQ_x n 0 (j + 1) ω < T.dateQ n 0 (j + 1) ω ∧ T.dateQ n 0 (j + 1) ω < T.extP_x n 0 (j + 1) ω
        else T.extP_x n 0 (j + 1) ω < T.dateQ n 0 (j + 1) ω ∧ T.dateQ n 0 (j + 1) ω < T.extQ_x n 0 (j + 1) ω) ∧
      T.x_off n ω ≤ T.mainH n 0 (j + 1) ω (T.dateQ n 0 (j + 1) ω) + T.x_off n ω ∧
      |T.mainH n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω) + T.x_off n ω| ≤ C_B ∧
      |T.mainH n 0 (j + 1) ω (T.extP_x n 0 (j + 1) ω) + T.x_off n ω| ≤ C_B ∧
      norm2 (T.axisQ n ω) = 1 ∧
      1 / Real.sqrt 2 ≤ det2 (T.mainVec n 0 (j + 1) ω (T.dateQ n 0 (j + 1) ω)) (T.axisQ n ω) ∧
      (∀ s : ℤ, min (T.dateQ n 0 (j + 1) ω) (T.extQ_x n 0 (j + 1) ω) ≤ s →
        s ≤ max (T.dateQ n 0 (j + 1) ω) (T.extQ_x n 0 (j + 1) ω) →
        T.mainH n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω) ≤ T.mainH n 0 (j + 1) ω s) ∧
      (∀ t : ℤ, (F.sec (ks (T.sub n))).stepBound (T.mainOrb n 0 (j + 1) ω t) ≤
        C_B * (2 + (min (t - T.extQ_x n 0 (j + 1) ω).natAbs (t - T.extP_x n 0 (j + 1) ω).natAbs : ℝ)) ^ C_B) ∧
      (∀ t : ℤ, min (T.dateQ n 0 (j + 1) ω) (T.extQ_x n 0 (j + 1) ω) ≤ t →
        t ≤ max (T.dateQ n 0 (j + 1) ω) (T.extQ_x n 0 (j + 1) ω) →
        ∀ s : ℤ, min (T.dateQ n 0 (j + 1) ω) t ≤ s → s ≤ max (T.dateQ n 0 (j + 1) ω) t →
          T.x_off n ω + T.mainH n 0 (j + 1) ω t ≤ T.lam * (T.x_off n ω + T.mainH n 0 (j + 1) ω s) + C_B) ∧
      (∀ t : ℤ, min (T.extQ_x n 0 (j + 1) ω) (T.extP_x n 0 (j + 1) ω) ≤ t →
        t ≤ max (T.extQ_x n 0 (j + 1) ω) (T.extP_x n 0 (j + 1) ω) →
        ((min (t - T.extQ_x n 0 (j + 1) ω).natAbs (t - T.extP_x n 0 (j + 1) ω).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
          T.x_off n ω + T.mainH n 0 (j + 1) ω t) ∧
      HasScaleTransferDisks F (ks (T.sub n)) (T.mainOrb n 0 (j + 1) ω) (T.extQ_x n 0 (j + 1) ω) ((M_idx + 1 : ℕ) : ℝ) C_B ∧
      HasScaleTransferDisks F (ks (T.sub n)) (T.mainOrb n 0 (j + 1) ω) (T.extP_x n 0 (j + 1) ω) ((M_idx + 1 : ℕ) : ℝ) C_B := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hL := hlaw n hn
    have hrc := hL.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) (j + 1) hj
    have hord := hrc.2.2.1
    have hD1 : 1 ≤ T.D_band n ω := hL.2.1
    have hDb : T.D_band n ω ≤ T.b_edge n ω := hL.2.2.1
    have hhtQ : |T.mainH n 0 (j + 1) ω (T.dateQ n 0 (j + 1) ω) - T.b_edge n ω| ≤ (T.D_band n ω)⁻¹ := hrc.2.2.2.1
    have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
    have hhtQ_nn : 0 ≤ T.mainH n 0 (j + 1) ω (T.dateQ n 0 (j + 1) ω) := by
      have := neg_abs_le (T.mainH n 0 (j + 1) ω (T.dateQ n 0 (j + 1) ω) - T.b_edge n ω); linarith
    refine ⟨?_, by linarith,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.1, hrc.2.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun t => by rw [min_comm ((t - T.extQ_x n 0 (j + 1) ω).natAbs : ℝ)]; exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).1,
      fun t ht1 ht2 s hs1 hs2 =>
        (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
          (by omega) (by omega)).2 s hs1 hs2,
      fun t ht1 ht2 => by
        rw [min_comm ((t - T.extQ_x n 0 (j + 1) ω).natAbs : ℝ)]
        exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
          (by omega) (by omega),
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  exact mkAnchorExteriorArmSeq hR23 hDp_pos (fun n => hks_pos (T.sub n))
    (hks_lim.comp T.strictMono_sub.tendsto_atTop) (hh_lim.comp T.strictMono_sub.tendsto_atTop)
    (hDp.comp T.strictMono_sub.tendsto_atTop) (hDm.comp T.strictMono_sub.tendsto_atTop)
    T.lam_ge_one T.lam_lt_two hCB (by exact_mod_cast Nat.succ_pos M_idx)
    hlab.1 hlab.2.1.le hlab.2.2.2.1 hscale' hidx' hW_mul hreg
    (goodOmega_x_off_top hω).1 hsh hs_lim hpt_lim' hE_lim' hcons_ev hord_ev

end

end SmallParameterStandardMap.R22.Step6
