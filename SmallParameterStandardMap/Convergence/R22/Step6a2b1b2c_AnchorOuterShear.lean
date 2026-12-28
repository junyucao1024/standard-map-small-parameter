module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1b2b_AnchorDeepSplit
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# R22 Step 6a2b1b2c: Anchor Outer Shear `U_o` & Convergence `[U_o]_q → [G]_q` (`R22` L111–115)

Combines `anchor_deep_split_data` (`Step6a2b1b2b`), `terminal_inward_shear_convergence`
(`Step3a2a3`), and `exterior_shear_full_convergence` (`Step3a2b2`) to export
`anchor_outer_shear_convergence`:
- `U_o n` and exact outward chain differential `L_ao n` from `a_n` (`ext*_X`) to `o_n` (`ext*_x`),
- holomorphicity, real-symmetry, uniform remainder bound `‖[U_o n]_q‖ ≤ M_bd`, and low-coefficient
  bound `‖iteratedDslope (U_o n) k 0‖ ≤ exp (4 * (x_n / 100))` (`k ≤ q`),
- exact `IsFrameShearC (L_ao n w) ... (-U_o n w)` and `forwardChainCLM` dynamical identity,
- full-sequence uniform convergence of `[U_o n]_q` and `[U_o n]_q'` to `[G]_q` and `[G]_q'` on
  `Icc (-R) R`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma iteratedDslope_eqOn {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g : ℂ → ℂ} (heq : EqOn f g Ω) :
    ∀ k : ℕ, EqOn (iteratedDslope f k) (iteratedDslope g k) Ω
  | 0 => heq
  | k + 1 => fun z hz => by
    have hih := iteratedDslope_eqOn hΩ h0 heq k
    change dslope (iteratedDslope f k) 0 z = dslope (iteratedDslope g k) 0 z
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same]
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hΩ.mem_nhds h0) fun w hw => hih hw)
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, hih hz, hih h0]

private lemma taylorRemZero_eqOn {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f g : ℂ → ℂ} (heq : EqOn f g Ω) (q : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    taylorRemZero f q z = taylorRemZero g q z := by
  unfold taylorRemZero taylorPolyZero
  rw [heq hz]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDslope_eqOn hΩ h0 heq k h0]

/-- **Anchor outer-arm shear `U_o` & full-sequence convergence (`R22` L111–115):**
builds `U_o n` and exact outward chain differential `L_ao n` from `a_n` (`ext*_X`) to `o_n`
(`ext*_x`) on a fixed `DeepArmMotionOutput` split at `a_n`, proving holomorphicity, real-symmetry,
uniform remainder bound, exact `IsFrameShearC` + `forwardChainCLM` dynamical identity,
low-coefficient bound `≤ exp (4 * (x_n / 100))`, and full-sequence uniform convergence of
`[U_o n]_q` and `[U_o n]_q'` to `[G]_q` and `[G]_q'` on `Icc (-R) R`. -/
theorem anchor_outer_shear_convergence {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hC : 0 < C) {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hR23 : RegularProfilesProp) {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    (EA : ExteriorArmSeq F) (hA_pos : 0 < EA.A)
    (hEA_ks : EA.S.ks = fun n => ks (T.sub n))
    (hEA_orb : EA.S.orb = fun n => T.mainOrb n r c ω)
    (hEA_o : EA.S.o_ext = fun n => if isP then T.extP_x n r c ω else T.extQ_x n r c ω)
    (hEA_fwd : EA.S.inwardFwd = if isP then T.pOnLeft else !T.pOnLeft)
    (hEA_H : EA.H = fun n t => T.mainH n r c ω t + T.x_off n ω)
    (hEA_arm : EA.armLen = fun n =>
      ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
        (if isP then T.extP_x n r c ω else T.extQ_x n r c ω)).natAbs)
    (hEA_v : EA.v_J = fun n => if isP then T.axisP n ω else T.axisQ n ω)
    (hEA_d : EA.d_J = fun n =>
      det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
        (if isP then T.axisP n ω else T.axisQ n ω))
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ} {u_canon : ℕ → ℂ → ℂ × ℂ}
    (hcanon_diff : ∀ j, Differentiable ℂ (u_canon j))
    (hcanon_real : ∀ j (t : ℝ),
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      u_canon j (t : ℂ) =
        ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)))
    (hunif : ∀ (j : ℕ) (R' : ℝ), 0 < R' →
      TendstoUniformlyOn (fun n => u_ext n j) (u_canon j) atTop (closedBall (0 : ℂ) R') ∧
      TendstoUniformlyOn (fun n => deriv (u_ext n j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R') ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u_ext n j))) (deriv (deriv (u_canon j))) atTop (closedBall (0 : ℂ) R'))
    (harm_full : ∀ R' : ℝ, 0 < R' → ∀ᶠ n in atTop,
      (∀ t ∈ ball (0 : ℂ) R',
        let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
        u_ext n (EA.armLen n) t =
          t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
            J_peak (EA.v_J n) (EA.d_J n) J_peak)) ∧
      (∀ j ≤ EA.armLen n, DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R') ∧ u_ext n j 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R' → (u_ext n j x).1.im = 0 ∧ (u_ext n j x).2.im = 0)) ∧
      (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R',
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (u_ext n j w) =
            u_ext n (j + 1) w
        else
          u_ext n j w = centeredSectionLiftStep F (EA.S.ks n)
            (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) (u_ext n (j + 1) w)))
    {q : ℕ} (hq4 : 4 ≤ q) (hqκ : 3 < ((q + 1 : ℕ) : ℝ) * ((2 - T.lam) / 1000))
    {R : ℝ} (hR : 0 < R) :
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let o_n : ℕ → ℤ := fun n => if isP then T.extP_x n r c ω else T.extQ_x n r c ω
    let k_a : ℕ → ℕ := fun n => (a_n n - o_n n).natAbs
    let G := curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon
    ∃ (r₀ M_bd : ℝ) (U_o : ℕ → ℂ → ℂ) (L_ao : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 ≤ M_bd ∧
      (∀ᶠ n in atTop,
        DifferentiableOn ℂ (U_o n) (openBox R r₀) ∧
        (∀ x : ℝ, |x| < R + r₀ → (U_o n x).im = 0) ∧
        (∀ w ∈ openBox R r₀, ‖taylorRemZero (U_o n) q w‖ ≤ M_bd) ∧
        (∀ w ∈ openBox R r₀,
          IsFrameShearC (L_ao n w)
            (eucCompC (deriv (u_ext n (k_a n)) w)) (deriv (u_ext n (k_a n)) w)
            (eucCompC (deriv (u_ext n 0) w)) (deriv (u_ext n 0) w) (-U_o n w) ∧
          (if EA.S.inwardFwd then
            (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) 0 (k_a n) w).comp (L_ao n w) =
              ContinuousLinearMap.id ℂ (ℂ × ℂ)
          else
            L_ao n w = forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) false (u_ext n) 0 (k_a n) w)) ∧
        (∀ k_deg ≤ q, ‖iteratedDslope (U_o n) k_deg 0‖ ≤ Real.exp (4 * (T.x_off n ω / 100)))) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (taylorRemZero (U_o n) q (t : ℂ)).re)
        (fun t => G t - tayQ G q t) atTop (Icc (-R) R) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (deriv (taylorRemZero (U_o n) q) (t : ℂ)).re)
        (fun t => deriv (fun s => G s - tayQ G q s) t) atTop (Icc (-R) R) := by
  intro a_n o_n k_a G
  set κ : ℝ := (2 - T.lam) / 1000
  have harm : ∀ R' : ℝ, 0 < R' → ∀ᶠ n in atTop,
      (∀ j ≤ EA.armLen n, DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R') ∧ u_ext n j 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R' → (u_ext n j x).1.im = 0 ∧ (u_ext n j x).2.im = 0)) ∧
      (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R',
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (u_ext n j w) =
            u_ext n (j + 1) w
        else
          u_ext n j w = centeredSectionLiftStep F (EA.S.ks n)
            (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) (u_ext n (j + 1) w)) :=
    fun R' hR' => (harm_full R' hR').mono fun _ h => ⟨h.2.1, h.2.2⟩
  -- Step 1: deep split data, terminal window `K_max0`, and nonvanishing exterior velocity strip
  obtain ⟨M_cut_0, C_cnt, C_tail, C_all, K_max0, hMcut0_2, hCcnt1, hCtail1, hCall1, hex_base⟩ :=
    anchor_deep_split_data T hω hr hc isP EA hEA_ks hEA_orb hEA_o hEA_fwd hEA_H hEA_arm hEA_v hEA_d
      harm_full hqκ hR
  obtain ⟨r_0, outStep_0, U_step_0, U_lim_0, hr0_pos, hr0_le2, hUlim0, hUstep0_ev, hUunif0⟩ :=
    terminal_inward_shear_convergence hC EA hcanon_diff hcanon_real hunif harm K_max0 R hR
  obtain ⟨r_vel, hrvel_pos, _, hV0_ne_ev⟩ :=
    deriv_u_ext_zero_ne_zero_eventually EA hcanon_diff hcanon_real hR (hunif 0 (R + 1) (by linarith)).2.1
  -- Helper: for any fixed `K`, `centeredSectionLiftStep` is eventually differentiable at `u_ext n j w`
  have hF_da_term : ∀ (K : ℕ) (r_K : ℝ), 0 < r_K → r_K ≤ 1 / 2 →
      ∀ᶠ n in atTop, ∀ j < K, ∀ w ∈ openBox R r_K, EA.S.inwardFwd = true →
        DifferentiableAt ℂ (centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)))
          (u_ext n j w) := fun K r_K _ hrK2 => by
    have hper : ∀ j ∈ Finset.range K, ∀ᶠ n in atTop, ∀ w ∈ openBox R r_K, EA.S.inwardFwd = true →
        DifferentiableAt ℂ (centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)))
          (u_ext n j w) := fun j _ => by
      obtain ⟨B_j, hBj⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
        (hcanon_diff j).continuous.continuousOn
      set M_j := max B_j 0 + 2
      have hMj_pos : 0 < M_j := by dsimp [M_j]; linarith [le_max_right B_j 0]
      obtain ⟨hsh_j, hs_j, hq_j, hp_j⟩ := inward_fast_state_converges EA.S j
      obtain ⟨_, _, hdet_j⟩ := centered_germ_limit_eventually F EA.S.hks_pos EA.S.hks_lim EA.S.hDp EA.S.hDm
        EA.S.hs₀ EA.S.hs₀_le (EA.S.horb_good.mono fun _ h => h _) hsh_j hs_j hq_j hp_j
      filter_upwards [hdet_j M_j hMj_pos,
        (Metric.tendstoUniformlyOn_iff.mp (hunif j (R + 1) (by linarith)).1) 1 zero_lt_one] with n hdn hun w hw hf
      have hw_cb : w ∈ closedBall (0 : ℂ) (R + 1) := ball_subset_closedBall (openBox_subset_ball hrK2 hw)
      have hd := hun w hw_cb; rw [dist_comm, dist_eq_norm] at hd
      have htri := norm_add_le (u_ext n j w - u_canon j w) (u_canon j w)
      simp only [sub_add_cancel] at htri
      have hmem : u_ext n j w ∈ ball ((0 : ℂ), (0 : ℂ)) M_j := by
        show dist (u_ext n j w) (0 : ℂ × ℂ) < M_j
        rw [dist_zero_right]; dsimp [M_j]; linarith [hBj w hw_cb, le_max_left B_j 0]
      have hd_on := hdn.1; rw [hf] at hd_on
      exact hd_on.differentiableAt (isOpen_ball.mem_nhds hmem)
    exact ((Filter.eventually_all_finset (Finset.range K)).mpr hper).mono fun n hn j hj =>
      hn j (Finset.mem_range.mpr hj)
  -- Step 2: define concrete `(K_0 n, U_deep_0 n, L_deep_0 n)` and `(U_o n, L_ao n)`
  let P_base (n : ℕ) : Prop :=
    ∃ (K_0 : ℕ) (U_deep_0 : ℂ → ℂ) (L_deep_0 : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      K_0 ≤ K_max0 ∧ K_0 ≤ k_a n ∧
      DifferentiableOn ℂ U_deep_0 (ball (0 : ℂ) (R + 1)) ∧
      (∀ x : ℝ, |x| < R + 1 → (U_deep_0 x).im = 0) ∧
      (∀ w ∈ ball (0 : ℂ) (R + 1),
        IsFrameShearC (L_deep_0 w)
          (eucCompC (deriv (u_ext n (k_a n)) w)) (deriv (u_ext n (k_a n)) w)
          (eucCompC (deriv (u_ext n K_0) w)) (deriv (u_ext n K_0) w) (U_deep_0 w) ∧
        (if EA.S.inwardFwd then
          (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) K_0 (k_a n) w).comp (L_deep_0 w) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_deep_0 w = forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) false (u_ext n) K_0 (k_a n) w)) ∧
      (∀ k_deg : ℕ, ‖iteratedDslope U_deep_0 k_deg 0‖ ≤
        C_cnt * (2 + (T.x_off n ω / 100 + C_all)) ^ 2 * 2 ^ k_deg *
          Real.exp (3 * (T.x_off n ω / 100 + C_all))) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R + 1),
        ‖taylorRemZero U_deep_0 q z‖ ≤
          C_tail * (2 + M_cut_0) ^ 2 * (2 * (R + 2)) ^ (q + 1)) ∧
      (∀ M_L : ℝ, M_cut_0 ≤ M_L → M_L ≤ T.x_off n ω / 100 - C_all →
        ∃ (K_L : ℕ) (U_deep_L : ℂ → ℂ) (L_deep_L : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
          K_L ≤ k_a n ∧ K_L ≤ EA.armLen n ∧
          M_L ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd K_L) ∧
          EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd K_L) ≤ max M_cut_0 (2 * M_L) ∧
          DifferentiableOn ℂ U_deep_L (ball (0 : ℂ) (R + 1)) ∧
          (∀ w ∈ ball (0 : ℂ) (R + 1),
            IsFrameShearC (L_deep_L w)
              (eucCompC (deriv (u_ext n (k_a n)) w)) (deriv (u_ext n (k_a n)) w)
              (eucCompC (deriv (u_ext n K_L) w)) (deriv (u_ext n K_L) w) (U_deep_L w) ∧
            (if EA.S.inwardFwd then
              (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) K_L (k_a n) w).comp (L_deep_L w) =
                ContinuousLinearMap.id ℂ (ℂ × ℂ)
            else
              L_deep_L w = forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) false (u_ext n) K_L (k_a n) w)) ∧
          (∀ z ∈ closedBall (0 : ℂ) (R + 1),
            ‖taylorRemZero U_deep_L q z‖ ≤
              4 * C_tail * (2 + M_L) ^ 2 * (2 * (R + 2)) ^ (q + 1) *
                Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_L)))
  let K_0_n : ℕ → ℕ := fun n => if h : P_base n then h.choose else 0
  let U_deep_0_n : ℕ → ℂ → ℂ := fun n => if h : P_base n then h.choose_spec.choose else fun _ => 0
  let L_deep_0_n : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun n =>
    if h : P_base n then h.choose_spec.choose_spec.choose else fun _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)
  let U_o : ℕ → ℂ → ℂ := fun n w => (∑ j ∈ Finset.range (K_0_n n), U_step_0 n j w) - U_deep_0_n n w
  let L_ao : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun n w =>
    (blockCompCLM (fun s => fderiv ℂ (outStep_0 (K_0_n n - 1 - s) n) (u_ext n (K_0_n n - s) w)) (K_0_n n)).comp
      (L_deep_0_n n w)
  -- Uniform bounds on `U_step_0 n j` for `j < K_max0`
  have hterm_bd : ∃ B_step B_rem : ℝ, 0 ≤ B_step ∧ 0 ≤ B_rem ∧
      ∀ᶠ n in atTop, ∀ j < K_max0,
        (∀ w ∈ complexBox R (r_0 / 2), ‖U_step_0 n j w‖ ≤ B_step) ∧
        (∀ w ∈ openBox R (r_0 / 4), ‖taylorRemZero (U_step_0 n j) q w‖ ≤ B_rem) := by
    have hper : ∀ j ∈ Finset.range K_max0, ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
        ∀ᶠ n in atTop,
          (∀ w ∈ complexBox R (r_0 / 2), ‖U_step_0 n j w‖ ≤ B₁) ∧
          (∀ w ∈ openBox R (r_0 / 4), ‖taylorRemZero (U_step_0 n j) q w‖ ≤ B₂) := fun j hj => by
      have hj' : j < K_max0 := Finset.mem_range.mp hj
      have hcb_sub : complexBox R (r_0 / 2) ⊆ openBox R r_0 := complexBox_subset_openBox (by linarith)
      obtain ⟨M₁, hM₁⟩ := (isCompact_complexBox R (r_0 / 2)).exists_bound_of_continuousOn
        ((hUlim0 j hj').1.continuousOn.mono hcb_sub)
      have hrem_unif := (tendstoUniformlyOn_taylorRemZero_of_openBox hR hr0_pos (hUlim0 j hj').1
        (hUstep0_ev.mono fun n hn => (hn j hj').1) (hUunif0 j hj').1 q).1
      obtain ⟨M₂, hM₂⟩ := (isCompact_complexBox R (r_0 / 2)).exists_bound_of_continuousOn
        ((differentiableOn_taylorRemZero (isOpen_openBox R r_0) (zero_mem_openBox hR hr0_pos)
          (hUlim0 j hj').1 q).continuousOn.mono hcb_sub)
      refine ⟨max M₁ 0 + 1, max M₂ 0 + 1, by positivity, by positivity, ?_⟩
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hUunif0 j hj').1) 1 zero_lt_one,
        (Metric.tendstoUniformlyOn_iff.mp hrem_unif) 1 zero_lt_one] with n hn1 hn2
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have hd := hn1 w hw; rw [dist_comm, dist_eq_norm] at hd
        have htri := norm_add_le (U_step_0 n j w - U_lim_0 j w) (U_lim_0 j w)
        simp only [sub_add_cancel] at htri
        linarith [hM₁ w hw, le_max_left M₁ 0]
      · have hw_cb : w ∈ complexBox R (r_0 / 2) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hd := hn2 w hw_cb; rw [dist_comm, dist_eq_norm] at hd
        have htri := norm_add_le (taylorRemZero (U_step_0 n j) q w - taylorRemZero (U_lim_0 j) q w)
          (taylorRemZero (U_lim_0 j) q w)
        simp only [sub_add_cancel] at htri
        linarith [hM₂ w hw_cb, le_max_left M₂ 0]
    let B₁_of : ℕ → ℝ := fun j => if hj : j ∈ Finset.range K_max0 then (hper j hj).choose else 0
    let B₂_of : ℕ → ℝ := fun j => if hj : j ∈ Finset.range K_max0 then (hper j hj).choose_spec.choose else 0
    refine ⟨∑ j ∈ Finset.range K_max0, B₁_of j, ∑ j ∈ Finset.range K_max0, B₂_of j,
      Finset.sum_nonneg fun j hj => by simp only [B₁_of, hj, ↓reduceDIte]; exact (hper j hj).choose_spec.choose_spec.1,
      Finset.sum_nonneg fun j hj => by simp only [B₂_of, hj, ↓reduceDIte]; exact (hper j hj).choose_spec.choose_spec.2.1, ?_⟩
    have hall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range K_max0,
        (∀ w ∈ complexBox R (r_0 / 2), ‖U_step_0 n j w‖ ≤ B₁_of j) ∧
        (∀ w ∈ openBox R (r_0 / 4), ‖taylorRemZero (U_step_0 n j) q w‖ ≤ B₂_of j) :=
      (Filter.eventually_all_finset (Finset.range K_max0)).mpr fun j hj => by
        simp only [B₁_of, B₂_of, hj, ↓reduceDIte]
        exact (hper j hj).choose_spec.choose_spec.2.2
    refine hall.mono fun n hn j hj => ?_
    have hj_mem : j ∈ Finset.range K_max0 := Finset.mem_range.mpr hj
    refine ⟨fun w hw => ((hn j hj_mem).1 w hw).trans ?_, fun w hw => ((hn j hj_mem).2 w hw).trans ?_⟩
    · have hle := Finset.single_le_sum (f := B₁_of) (fun i hi => by
        simp only [B₁_of, hi, ↓reduceDIte]; exact (hper i hi).choose_spec.choose_spec.1) hj_mem
      simpa only [B₁_of, hj_mem, ↓reduceDIte] using hle
    · have hle := Finset.single_le_sum (f := B₂_of) (fun i hi => by
        simp only [B₂_of, hi, ↓reduceDIte]; exact (hper i hi).choose_spec.choose_spec.2.1) hj_mem
      simpa only [B₂_of, hj_mem, ↓reduceDIte] using hle
  obtain ⟨B_step, B_rem, hBstep_nn, hBrem_nn, hterm_ev⟩ := hterm_bd
  set r₀ : ℝ := r_0 / 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_le2 : r₀ ≤ 1 / 2 := by dsimp [r₀]; linarith
  set M_bd : ℝ := (K_max0 : ℝ) * B_rem + C_tail * (2 + M_cut_0) ^ 2 * (2 * (R + 2)) ^ (q + 1)
  have hMbd_nn : 0 ≤ M_bd := by positivity
  -- Step 3: verify properties of `(U_o, L_ao)` on `openBox R r₀`
  have hUo_props : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (U_o n) (openBox R r₀) ∧
      (∀ x : ℝ, |x| < R + r₀ → (U_o n x).im = 0) ∧
      (∀ w ∈ openBox R r₀, ‖taylorRemZero (U_o n) q w‖ ≤ M_bd) ∧
      (∀ w ∈ openBox R r₀,
        IsFrameShearC (L_ao n w)
          (eucCompC (deriv (u_ext n (k_a n)) w)) (deriv (u_ext n (k_a n)) w)
          (eucCompC (deriv (u_ext n 0) w)) (deriv (u_ext n 0) w) (-U_o n w) ∧
        (if EA.S.inwardFwd then
          (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) 0 (k_a n) w).comp (L_ao n w) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_ao n w = forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) false (u_ext n) 0 (k_a n) w)) ∧
      (∀ k_deg ≤ q, ‖iteratedDslope (U_o n) k_deg 0‖ ≤ Real.exp (4 * (T.x_off n ω / 100))) := by
    have hcoeff_ev := (goodOmega_x_off_top hω).1.eventually
      (exp_four_d_eventually ((K_max0 : ℝ) * (2 / (r_0 / 2)) ^ q * B_step) (C_cnt * 2 ^ q) C_all)
    filter_upwards [hex_base, hUstep0_ev, hterm_ev, hF_da_term K_max0 r_0 hr0_pos hr0_le2, hcoeff_ev] with
      n hbase hU0 htbd hFda hcexp
    have hPb : P_base n := hbase
    have hK0_le_max : K_0_n n ≤ K_max0 := by simp only [K_0_n, hPb, ↓reduceDIte]; exact hPb.choose_spec.choose_spec.choose_spec.1
    have hK0_le_ka : K_0_n n ≤ k_a n := by simp only [K_0_n, hPb, ↓reduceDIte]; exact hPb.choose_spec.choose_spec.choose_spec.2.1
    have hUd0 : DifferentiableOn ℂ (U_deep_0_n n) (ball (0 : ℂ) (R + 1)) := by
      simp only [U_deep_0_n, hPb, ↓reduceDIte]; exact hPb.choose_spec.choose_spec.choose_spec.2.2.1
    have hUr0 : ∀ x : ℝ, |x| < R + 1 → (U_deep_0_n n x).im = 0 := by
      simp only [U_deep_0_n, hPb, ↓reduceDIte]; exact hPb.choose_spec.choose_spec.choose_spec.2.2.2.1
    have hUsh0 := hPb.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    have hUlow0 := hPb.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    have hUrem0 := hPb.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
    have hbox_sub_r0 : openBox R r₀ ⊆ openBox R r_0 := fun w hw => by
      dsimp only [r₀] at hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hbox_sub_ball : openBox R r_0 ⊆ ball (0 : ℂ) (R + 1) := openBox_subset_ball hr0_le2
    have hsum_diff : DifferentiableOn ℂ (fun w => ∑ j ∈ Finset.range (K_0_n n), U_step_0 n j w) (openBox R r_0) :=
      DifferentiableOn.fun_sum fun j hj => (hU0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hK0_le_max)).1
    have hUo_diff_r0 : DifferentiableOn ℂ (U_o n) (openBox R r_0) := hsum_diff.sub (hUd0.mono hbox_sub_ball)
    refine ⟨hUo_diff_r0.mono hbox_sub_r0, fun x hx => ?_, fun w hw => ?_, fun w hw => ?_, fun k_deg hk => ?_⟩
    · dsimp only [U_o]; dsimp only [r₀] at hx
      rw [Complex.sub_im, Complex.im_sum, hUr0 x (by linarith), sub_zero]
      exact Finset.sum_eq_zero fun j hj =>
        (hU0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hK0_le_max)).2.1 x (by linarith)
    · have hlin := taylorRemZero_sub_finset_sum (isOpen_openBox R r_0) (zero_mem_openBox hR hr0_pos)
        (s := Finset.range (K_0_n n)) (f := fun j => U_step_0 n j) (g := U_deep_0_n n)
        (fun j hj => (hU0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hK0_le_max)).1)
        (hUd0.mono hbox_sub_ball) q w
      change ‖taylorRemZero (fun z => (∑ j ∈ Finset.range (K_0_n n), U_step_0 n j z) - U_deep_0_n n z) q w‖ ≤ M_bd
      rw [hlin]
      have h1 : ‖∑ j ∈ Finset.range (K_0_n n), taylorRemZero (U_step_0 n j) q w‖ ≤ (K_max0 : ℝ) * B_rem := by
        calc ‖∑ j ∈ Finset.range (K_0_n n), taylorRemZero (U_step_0 n j) q w‖
            ≤ ∑ j ∈ Finset.range (K_0_n n), ‖taylorRemZero (U_step_0 n j) q w‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (K_0_n n), B_rem :=
              Finset.sum_le_sum fun j hj => (htbd j (lt_of_lt_of_le (Finset.mem_range.mp hj) hK0_le_max)).2 w hw
          _ = (K_0_n n : ℝ) * B_rem := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (K_max0 : ℝ) * B_rem := mul_le_mul_of_nonneg_right (by exact_mod_cast hK0_le_max) hBrem_nn
      have h2 : ‖taylorRemZero (U_deep_0_n n) q w‖ ≤ C_tail * (2 + M_cut_0) ^ 2 * (2 * (R + 2)) ^ (q + 1) := by
        simp only [U_deep_0_n, hPb, ↓reduceDIte]
        exact hUrem0 w (ball_subset_closedBall (hbox_sub_ball (hbox_sub_r0 hw)))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    · have hw_r0 : w ∈ openBox R r_0 := hbox_sub_r0 hw
      have hw_ball : w ∈ ball (0 : ℂ) (R + 1) := hbox_sub_ball hw_r0
      have hdeep_w := hUsh0 w hw_ball
      have hdeep_sh : IsFrameShearC (L_deep_0_n n w)
          (eucCompC (deriv (u_ext n (k_a n)) w)) (deriv (u_ext n (k_a n)) w)
          (eucCompC (deriv (u_ext n (K_0_n n)) w)) (deriv (u_ext n (K_0_n n)) w) (U_deep_0_n n w) := by
        simp only [L_deep_0_n, K_0_n, U_deep_0_n, hPb, ↓reduceDIte]; exact hdeep_w.1
      have hterm_sh := terminal_outStep_isFrameShearC (K := K_0_n n)
        (outStep := fun j => outStep_0 j n) (u_ext := u_ext n) (U_step := U_step_0 n) (w := w)
        fun j hj => ((hU0 j (lt_of_lt_of_le hj hK0_le_max)).2.2 w hw_r0).2.2.2
      refine ⟨by
        have hc := hdeep_sh.comp hterm_sh
        have heq : U_deep_0_n n w + -∑ j ∈ Finset.range (K_0_n n), U_step_0 n j w = -U_o n w := by
          dsimp only [U_o]; ring
        rwa [heq] at hc, ?_⟩
      have hterm_fc := terminal_forwardChain_rel (F := F) (k := EA.S.ks n) (orb := EA.S.orb n)
        (o_ext := EA.S.o_ext n) (inwardFwd := EA.S.inwardFwd) (K := K_0_n n)
        (outStep := fun j => outStep_0 j n) (u_ext := u_ext n) (w := w)
        (fun j hj hf => hFda j (lt_of_lt_of_le hj hK0_le_max) w hw_r0 hf)
        (fun j hj => let h := (hU0 j (lt_of_lt_of_le hj hK0_le_max)).2.2 w hw_r0; ⟨h.1, h.2.1, h.2.2.1⟩)
      have hdeep_fc : if EA.S.inwardFwd then
          (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) (K_0_n n) (k_a n) w).comp
            (L_deep_0_n n w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_deep_0_n n w =
            forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) false (u_ext n) (K_0_n n) (k_a n) w := by
        simp only [L_deep_0_n, K_0_n, hPb, ↓reduceDIte]; exact hdeep_w.2
      have hsp := forwardChainCLM_split F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) EA.S.inwardFwd
        (u_ext n) (Nat.zero_le (K_0_n n)) hK0_le_ka w
      cases hf : EA.S.inwardFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hterm_fc hdeep_fc hsp ⊢
      · dsimp only [L_ao]; rw [hterm_fc, hdeep_fc, hsp]
      · dsimp only [L_ao]; rw [hsp, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) 0 (K_0_n n) w),
          hterm_fc, ContinuousLinearMap.id_comp, hdeep_fc]
    · have hlin : iteratedDslope (U_o n) k_deg 0 =
          (∑ j ∈ Finset.range (K_0_n n), iteratedDslope (U_step_0 n j) k_deg 0) -
            iteratedDslope (U_deep_0_n n) k_deg 0 := by
        dsimp only [U_o]
        rw [iteratedDslope_sub (isOpen_openBox R r_0) (zero_mem_openBox hR hr0_pos) hsum_diff (hUd0.mono hbox_sub_ball),
          iteratedDslope_finset_sum (isOpen_openBox R r_0) (zero_mem_openBox hR hr0_pos) (Finset.range (K_0_n n))
            (fun j => U_step_0 n j) (fun j hj => (hU0 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hK0_le_max)).1)]
      rw [hlin]
      have hball_cb : closedBall (0 : ℂ) (r_0 / 2) ⊆ complexBox R (r_0 / 2) := fun z hz => by
        have hle : ‖z‖ ≤ r_0 / 2 := by simpa [mem_closedBall, dist_zero_right] using hz
        exact ⟨(Complex.abs_re_le_norm z).trans (by linarith), (Complex.abs_im_le_norm z).trans hle⟩
      have h1_ge : 1 ≤ 2 / (r_0 / 2) := by rw [one_le_div (half_pos hr0_pos)]; linarith
      have hterm_c : ‖∑ j ∈ Finset.range (K_0_n n), iteratedDslope (U_step_0 n j) k_deg 0‖ ≤
          (K_max0 : ℝ) * (2 / (r_0 / 2)) ^ q * B_step := by
        calc ‖∑ j ∈ Finset.range (K_0_n n), iteratedDslope (U_step_0 n j) k_deg 0‖
            ≤ ∑ j ∈ Finset.range (K_0_n n), ‖iteratedDslope (U_step_0 n j) k_deg 0‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (K_0_n n), (2 / (r_0 / 2)) ^ q * B_step := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' := lt_of_lt_of_le (Finset.mem_range.mp hj) hK0_le_max
              have hbd := norm_iteratedDslope_le_of_closedBall (isOpen_openBox R r_0) (half_pos hr0_pos)
                (hball_cb.trans (complexBox_subset_openBox (by linarith))) (hU0 j hj').1
                (fun z hz => (htbd j hj').1 z (hball_cb hz)) k_deg 0 (mem_closedBall_self (half_pos hr0_pos).le)
              exact hbd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_ge hk) hBstep_nn)
          _ = (K_0_n n : ℝ) * ((2 / (r_0 / 2)) ^ q * B_step) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (K_max0 : ℝ) * (2 / (r_0 / 2)) ^ q * B_step := by
              have hle : (K_0_n n : ℝ) ≤ (K_max0 : ℝ) := by exact_mod_cast hK0_le_max
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hdeep_c : ‖iteratedDslope (U_deep_0_n n) k_deg 0‖ ≤
          (C_cnt * 2 ^ q) * (2 + (T.x_off n ω / 100 + C_all)) ^ 2 * Real.exp (3 * (T.x_off n ω / 100 + C_all)) := by
        have h2pow : (2 : ℝ) ^ k_deg ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hk
        have h_rew : ‖iteratedDslope (U_deep_0_n n) k_deg 0‖ ≤
            C_cnt * (2 + (T.x_off n ω / 100 + C_all)) ^ 2 * 2 ^ k_deg *
              Real.exp (3 * (T.x_off n ω / 100 + C_all)) := by
          simp only [U_deep_0_n, hPb, ↓reduceDIte]; exact hUlow0 k_deg
        calc ‖iteratedDslope (U_deep_0_n n) k_deg 0‖
            ≤ C_cnt * (2 + (T.x_off n ω / 100 + C_all)) ^ 2 * 2 ^ q *
                Real.exp (3 * (T.x_off n ω / 100 + C_all)) := h_rew.trans (by gcongr)
          _ = (C_cnt * 2 ^ q) * (2 + (T.x_off n ω / 100 + C_all)) ^ 2 *
                Real.exp (3 * (T.x_off n ω / 100 + C_all)) := by ring
      exact (norm_sub_le _ _).trans ((add_le_add hterm_c hdeep_c).trans (by simpa only [add_assoc] using hcexp))
  -- Step 4: apply `exterior_shear_full_convergence` to `f n w := taylorRemZero (U_o n) q w`
  obtain ⟨hG_sum, hG_an⟩ := anchor_curveShearSeries_analytic_summable hR23 EA hA_pos
  let M_seq : ℕ → ℝ := fun L => M_cut_0 + (L : ℝ) + 2 * (∑ j ∈ Finset.range L, (|EA.h_lim j| + 1))
  have hMseq_ge : ∀ L, M_cut_0 ≤ M_seq L := fun L => by
    dsimp only [M_seq]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range L, (|EA.h_lim j| + 1) := Finset.sum_nonneg fun j _ => by positivity
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hMseq_top : Tendsto M_seq atTop atTop :=
    tendsto_atTop_mono (fun L => by
      dsimp only [M_seq]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range L, (|EA.h_lim j| + 1) := Finset.sum_nonneg fun j _ => by positivity
      linarith) (tendsto_atTop_add_const_left atTop M_cut_0 tendsto_natCast_atTop_atTop)
  have hMseq_gt : ∀ L, ∀ j < L, EA.h_lim j + 1 < M_seq L := fun L j hj => by
    have hsingle := Finset.single_le_sum (f := fun i => |EA.h_lim i| + 1)
      (fun i _ => by positivity) (Finset.mem_range.mpr hj)
    have hj_le : EA.h_lim j + 1 ≤ |EA.h_lim j| + 1 := by linarith [le_abs_self (EA.h_lim j)]
    dsimp only [M_seq]; linarith [Nat.cast_nonneg (α := ℝ) L, hsingle, hj_le, hMcut0_2, abs_nonneg (EA.h_lim j)]
  let K_max_L : ℕ → ℕ := fun L => (EA.hend (max M_cut_0 (2 * M_seq L))).choose
  let tailErr : ℕ → ℝ := fun L =>
    4 * C_tail * (2 + M_seq L) ^ 2 * (2 * (R + 2)) ^ (q + 1) *
      Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_seq L)
  have htail_zero : Tendsto tailErr atTop (𝓝 0) :=
    (tailErr_tendsto_zero (C_tail := C_tail) (α := ((q + 1 : ℕ) : ℝ) * κ - 3)
      (R_fac := (2 * (R + 2)) ^ (q + 1)) (by linarith [hqκ]) hMseq_top).congr fun L => by
        dsimp only [tailErr]; congr 2; ring
  have hfull := exterior_shear_full_convergence hC EA hcanon_diff hcanon_real hunif harm hq4 hR hr₀_pos hMbd_nn
    hG_sum hG_an (f := fun n => taylorRemZero (U_o n) q)
    (hUo_props.mono fun n hn => (taylorRemZero_real_and_vanish hR hr₀_pos hn.1 hn.2.1 q).1)
    (hUo_props.mono fun n hn => (taylorRemZero_real_and_vanish hR hr₀_pos hn.1 hn.2.1 q).2.1)
    (hUo_props.mono fun n hn => (taylorRemZero_real_and_vanish hR hr₀_pos hn.1 hn.2.1 q).2.2)
    (hUo_props.mono fun n hn => hn.2.2.1)
    (K_min := id) (K_max := K_max_L) (tailErr := tailErr) tendsto_id htail_zero
    (fun L => by
      obtain ⟨r_L, outStep_L, U_step_L, U_lim_L, hrL_pos, hrL_le2, hUlimL, hUstepL_ev, hUunifL⟩ :=
        terminal_inward_shear_convergence hC EA hcanon_diff hcanon_real hunif harm (K_max_L L) R hR
      have hH_lt_L : ∀ᶠ n in atTop, ∀ j < L,
          EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) < M_seq L := by
        have hper : ∀ j ∈ Finset.range L, ∀ᶠ n in atTop,
            EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) < M_seq L := fun j hj =>
          (EA.hH_lim j).eventually (Iio_mem_nhds (by linarith [hMseq_gt L j (Finset.mem_range.mp hj)]))
        exact ((Filter.eventually_all_finset (Finset.range L)).mpr hper).mono fun n hn j hj =>
          hn j (Finset.mem_range.mpr hj)
      have hKL_ex : ∀ᶠ n in atTop, ∃ K_L : ℕ, L ≤ K_L ∧ K_L ≤ K_max_L L ∧
          ∀ t ∈ Icc (-R) R,
            ‖taylorRemZero (U_o n) q (t : ℂ) -
              ∑ j ∈ Finset.range K_L, taylorRemZero (U_step_L n j) q (t : ℂ)‖ ≤ tailErr L := by
        filter_upwards [hex_base, hUo_props, hUstepL_ev, hF_da_term (K_max_L L) r_L hrL_pos hrL_le2,
          (EA.hend (max M_cut_0 (2 * M_seq L))).choose_spec, hH_lt_L, hV0_ne_ev,
          (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop (100 * (M_seq L + C_all)))] with
          n hbase hUo hUL hFdaL hKendL hHlt hV0ne hxL
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hsplit_L⟩ := hbase
        obtain ⟨K_L, U_deep_L, L_deep_L, hKL_ka, hKL_arm, hHL_ge, hHL_le, hUL_d, hUL_sh, hUL_rem⟩ :=
          hsplit_L (M_seq L) (hMseq_ge L) (by linarith)
        have hL_le_KL : L ≤ K_L := by by_contra hlt; push Not at hlt; linarith [hHlt K_L hlt]
        have hKL_le_max : K_L ≤ K_max_L L := hKendL K_L hKL_arm hHL_le
        refine ⟨K_L, hL_le_KL, hKL_le_max, fun t ht => ?_⟩
        set r_m := min r₀ (min r_L r_vel)
        have hrm_pos : 0 < r_m := lt_min hr₀_pos (lt_min hrL_pos hrvel_pos)
        have hrm_sub0 : openBox R r_m ⊆ openBox R r₀ := fun w hw =>
          ⟨by linarith [hw.1, min_le_left r₀ (min r_L r_vel)], by linarith [hw.2, min_le_left r₀ (min r_L r_vel)]⟩
        have hrm_subL : openBox R r_m ⊆ openBox R r_L := fun w hw =>
          ⟨by linarith [hw.1, (min_le_right r₀ (min r_L r_vel)).trans (min_le_left r_L r_vel)],
           by linarith [hw.2, (min_le_right r₀ (min r_L r_vel)).trans (min_le_left r_L r_vel)]⟩
        have hrm_subv : openBox R r_m ⊆ openBox R r_vel := fun w hw =>
          ⟨by linarith [hw.1, (min_le_right r₀ (min r_L r_vel)).trans (min_le_right r_L r_vel)],
           by linarith [hw.2, (min_le_right r₀ (min r_L r_vel)).trans (min_le_right r_L r_vel)]⟩
        have hrm_ball : openBox R r_m ⊆ ball (0 : ℂ) (R + 1) := hrm_sub0.trans (openBox_subset_ball hr₀_le2)
        have hUo_eq_on : EqOn (U_o n) (fun w => (∑ j ∈ Finset.range K_L, U_step_L n j w) - U_deep_L w) (openBox R r_m) := by
          intro w hw
          have hw0 := hrm_sub0 hw; have hwL := hrm_subL hw; have hwb := hrm_ball hw
          set L_term_L := blockCompCLM (fun s => fderiv ℂ (outStep_L (K_L - 1 - s) n) (u_ext n (K_L - s) w)) K_L
          set L_ao_L := L_term_L.comp (L_deep_L w)
          have hterm_fcL := terminal_forwardChain_rel (F := F) (k := EA.S.ks n) (orb := EA.S.orb n)
            (o_ext := EA.S.o_ext n) (inwardFwd := EA.S.inwardFwd) (K := K_L)
            (outStep := fun j => outStep_L j n) (u_ext := u_ext n) (w := w)
            (fun j hj hf => hFdaL j (lt_of_lt_of_le hj hKL_le_max) w hwL hf)
            (fun j hj => let h := (hUL j (lt_of_lt_of_le hj hKL_le_max)).2.2 w hwL; ⟨h.1, h.2.1, h.2.2.1⟩)
          have hdeep_fcL := (hUL_sh w hwb).2
          have hspL := forwardChainCLM_split F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) EA.S.inwardFwd
            (u_ext n) (Nat.zero_le K_L) hKL_ka w
          have hL_eq : L_ao n w = L_ao_L := by
            have hfc0 := (hUo.2.2.2.1 w hw0).2
            cases hf : EA.S.inwardFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hterm_fcL hdeep_fcL hspL hfc0
            · rw [hfc0, hspL]; dsimp only [L_ao_L, L_term_L]; rw [hterm_fcL, hdeep_fcL]
            · refine clm2C_eq_of_left_inv hfc0 ?_
              dsimp only [L_ao_L, L_term_L]
              rw [hspL, ContinuousLinearMap.comp_assoc,
                ← ContinuousLinearMap.comp_assoc (forwardChainCLM F (EA.S.ks n) (EA.S.orb n) (EA.S.o_ext n) true (u_ext n) 0 K_L w),
                hterm_fcL, ContinuousLinearMap.id_comp, hdeep_fcL]
          have hsh_0 := (hUo.2.2.2.1 w hw0).1
          have hterm_shL := terminal_outStep_isFrameShearC (K := K_L)
            (outStep := fun j => outStep_L j n) (u_ext := u_ext n) (U_step := U_step_L n) (w := w)
            fun j hj => ((hUL j (lt_of_lt_of_le hj hKL_le_max)).2.2 w hwL).2.2.2
          have hsh_L : IsFrameShearC L_ao_L
              (eucCompC (deriv (u_ext n (k_a n)) w)) (deriv (u_ext n (k_a n)) w)
              (eucCompC (deriv (u_ext n 0) w)) (deriv (u_ext n 0) w)
              (U_deep_L w + -∑ j ∈ Finset.range K_L, U_step_L n j w) :=
            (hUL_sh w hwb).1.comp hterm_shL
          rw [← hL_eq] at hsh_L
          have hvec_eq := hsh_0.2.symm.trans hsh_L.2
          have hsmul_eq : (-U_o n w) • deriv (u_ext n 0) w =
              (U_deep_L w + -∑ j ∈ Finset.range K_L, U_step_L n j w) • deriv (u_ext n 0) w :=
            add_left_cancel hvec_eq
          have hsub_zero : (-U_o n w - (U_deep_L w + -∑ j ∈ Finset.range K_L, U_step_L n j w)) • deriv (u_ext n 0) w = (0, 0) := by
            rw [sub_smul, hsmul_eq, sub_self]; rfl
          have hscalar : -U_o n w - (U_deep_L w + -∑ j ∈ Finset.range K_L, U_step_L n j w) = 0 :=
            (smul_eq_zero.mp hsub_zero).resolve_right (hV0ne w (hrm_subv hw))
          linear_combination -hscalar
        have ht_box : (t : ℂ) ∈ openBox R r_m :=
          ⟨by simp; linarith [abs_le.mpr ht], by simp [hrm_pos]⟩
        have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) (R + 1) := ball_subset_closedBall (hrm_ball ht_box)
        rw [taylorRemZero_eqOn (isOpen_openBox R r_m) (zero_mem_openBox hR hrm_pos) hUo_eq_on q ht_box,
          taylorRemZero_sub_finset_sum (isOpen_openBox R r_m) (zero_mem_openBox hR hrm_pos)
            (s := Finset.range K_L) (f := fun j => U_step_L n j) (g := U_deep_L)
            (fun j hj => ((hUL j (lt_of_lt_of_le (Finset.mem_range.mp hj) hKL_le_max)).1).mono hrm_subL)
            (hUL_d.mono hrm_ball) q (t : ℂ),
          sub_sub_cancel_left, norm_neg]
        exact hUL_rem (t : ℂ) ht_cb
      let K_n : ℕ → ℕ := fun n => if h : ∃ K_L : ℕ, L ≤ K_L ∧ K_L ≤ K_max_L L ∧
          ∀ t ∈ Icc (-R) R, ‖taylorRemZero (U_o n) q (t : ℂ) -
            ∑ j ∈ Finset.range K_L, taylorRemZero (U_step_L n j) q (t : ℂ)‖ ≤ tailErr L
        then h.choose else L
      refine ⟨r_L, U_step_L, U_lim_L, K_n, hrL_pos, hUlimL,
        hUstepL_ev.mono fun n hn j hj => ⟨(hn j hj).1, (hn j hj).2.1⟩,
        fun j hj => (hUunifL j hj).1,
        hKL_ex.mono fun n hn => by simp only [K_n, hn, ↓reduceDIte]; exact hn.choose_spec⟩)
  exact ⟨r₀, M_bd, U_o, L_ao, hr₀_pos, hr₀_le2, hMbd_nn, hUo_props, hfull.1, hfull.2⟩

end

end SmallParameterStandardMap.R22.Step6
