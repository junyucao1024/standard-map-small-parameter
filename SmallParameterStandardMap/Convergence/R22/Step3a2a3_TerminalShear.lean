module

public import SmallParameterStandardMap.Convergence.R22.Step3a2a2_LimitingShearAndTaylor

@[expose] public section

/-!
# R22 Step 3a2a3: Finite-Window Terminal Inward Shear Convergence (`R22` L111, L115)
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 4. Finite-Window Terminal Inward Shear Convergence (`R22` L111, L115) -/

/-- **Finite-window terminal inward shear convergence (`R22` L111 & L115):**
given `u_ext`, `u_canon` from `exterior_curve_full_convergence`, any fixed depth `K : ℕ`,
and `R > 0`, produces a strip width `r_K ∈ (0, 1 / 2]` and one-step outward maps `outStep`
and inward shears `U_step n j → U_lim j` (`j < K`) such that:
- `U_lim j` is holomorphic on `openBox R r_K` and matches `curveShearStep B_in C_canon j t` on `[-R, R]`,
- eventually `U_step n j` is holomorphic on `openBox R r_K`, real on `(-R - r_K, R + r_K)`,
  and realizes the exact negated outward moving-frame shear of `outStep j n`,
- `U_step n j → U_lim j` and `deriv (U_step n j) → deriv (U_lim j)` uniformly on `complexBox R (r_K / 4)`
  (and for any `q : ℕ`, `[U_step n j]_q → [U_lim j]_q` and its derivative converge uniformly too). -/
theorem terminal_inward_shear_convergence {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ} {u_canon : ℕ → ℂ → ℂ × ℂ}
    (hcanon_diff : ∀ j, Differentiable ℂ (u_canon j))
    (hcanon_real : ∀ j (t : ℝ),
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      u_canon j (t : ℂ) =
        ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)))
    (hunif : ∀ (j : ℕ) (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun n => u_ext n j) (u_canon j) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (u_ext n j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u_ext n j))) (deriv (deriv (u_canon j))) atTop (closedBall (0 : ℂ) R))
    (harm : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      (∀ j ≤ EA.armLen n, DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R) ∧ u_ext n j 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R → (u_ext n j x).1.im = 0 ∧ (u_ext n j x).2.im = 0)) ∧
      (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R,
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (u_ext n j w) =
            u_ext n (j + 1) w
        else
          u_ext n j w = centeredSectionLiftStep F (EA.S.ks n)
            (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) (u_ext n (j + 1) w)))
    (K : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ (r_K : ℝ) (outStep : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ) (U_step : ℕ → ℕ → ℂ → ℂ) (U_lim : ℕ → ℂ → ℂ),
      0 < r_K ∧ r_K ≤ 1 / 2 ∧
      (∀ j < K, DifferentiableOn ℂ (U_lim j) (openBox R r_K) ∧
        (∀ t ∈ Icc (-R) R,
          U_lim j (t : ℂ) = (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t : ℂ))) ∧
      (∀ᶠ n in atTop, ∀ j < K,
        DifferentiableOn ℂ (U_step n j) (openBox R r_K) ∧
        (∀ x : ℝ, |x| < R + r_K → (U_step n j x).im = 0) ∧
        (∀ w ∈ openBox R r_K,
          outStep j n (u_ext n (j + 1) w) = u_ext n j w ∧
          DifferentiableAt ℂ (outStep j n) (u_ext n (j + 1) w) ∧
          (∀ᶠ ζ in 𝓝 (u_ext n (j + 1) w),
            if EA.S.inwardFwd then
              centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (outStep j n ζ) = ζ
            else
              outStep j n ζ = centeredSectionLiftStep F (EA.S.ks n)
                (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) ζ) ∧
          IsFrameShearC (fderiv ℂ (outStep j n) (u_ext n (j + 1) w))
            (eucCompC (deriv (u_ext n (j + 1)) w)) (deriv (u_ext n (j + 1)) w)
            (eucCompC (deriv (u_ext n j) w)) (deriv (u_ext n j) w) (-U_step n j w))) ∧
      (∀ j < K,
        TendstoUniformlyOn (fun n => U_step n j) (U_lim j) atTop (complexBox R (r_K / 2)) ∧
        TendstoUniformlyOn (fun n => deriv (U_step n j)) (deriv (U_lim j)) atTop (complexBox R (r_K / 4))) := by
  -- Step 1: get `eucCompC_box_convergence` for each `j ≤ K`
  have hreal_der_n : ∀ j : ℕ, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (deriv (u_ext n j)) (ball (0 : ℂ) (R + 1)) ∧
      (∀ x : ℝ, |x| < R + 1 → (deriv (u_ext n j) x).1.im = 0 ∧ (deriv (u_ext n j) x).2.im = 0) := fun j => by
    filter_upwards [harm (R + 2) (by linarith), EA.harmLen_top.eventually (eventually_ge_atTop j)] with n ha hj
    have hd := (ha.1 j hj).1
    refine ⟨(hd.deriv isOpen_ball).mono (ball_subset_ball (by linarith)), fun x hx => ?_⟩
    have hx_in : (x : ℂ) ∈ ball (0 : ℂ) (R + 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hdC := (hd.differentiableAt (isOpen_ball.mem_nhds hx_in)).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => u_ext n j (s : ℂ)) (deriv (u_ext n j) (x : ℂ)) x := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
      refine hcomp.congr' (Eventually.of_forall fun h => by simp [Complex.coe_smul])
        (Eventually.of_forall fun _ => rfl) |>.trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    have him1 : HasDerivAt (fun s : ℝ => (u_ext n j (s : ℂ)).1.im) (deriv (u_ext n j) (x : ℂ)).1.im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hdR)
    have him2 : HasDerivAt (fun s : ℝ => (u_ext n j (s : ℂ)).2.im) (deriv (u_ext n j) (x : ℂ)).2.im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hdR)
    have hev_x : ∀ᶠ s in 𝓝 x, |s| < R + 2 :=
      (continuous_abs.continuousAt.eventually (Iio_mem_nhds (by linarith : |x| < R + 2)))
    have h01 : (fun s : ℝ => (u_ext n j (s : ℂ)).1.im) =ᶠ[𝓝 x] 0 := hev_x.mono fun s hs => (ha.1 j hj).2.2 s hs |>.1
    have h02 : (fun s : ℝ => (u_ext n j (s : ℂ)).2.im) =ᶠ[𝓝 x] 0 := hev_x.mono fun s hs => (ha.1 j hj).2.2 s hs |>.2
    exact ⟨(((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h01).unique him1).symm,
      (((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h02).unique him2).symm⟩
  have heuc_j : ∀ j : ℕ, _ := fun j =>
    eucCompC_box_convergence hR
      (((hcanon_diff j).differentiableOn.deriv isOpen_univ).mono (subset_univ _))
      (fun t _ => by rw [(deriv_u_canon_ne_zero EA hcanon_diff hcanon_real j t).1]; simp [ofReal2])
      (fun t _ => (deriv_u_canon_ne_zero EA hcanon_diff hcanon_real j t).2)
      ((hreal_der_n j).mono fun _ h => h.1) ((hreal_der_n j).mono fun _ h => h.2)
      (hunif j (R + 1) (by linarith)).2.1
  let r_of : ℕ → ℝ := fun j => (heuc_j j).choose
  let r_K : ℝ := (Finset.range (K + 1)).inf' ⟨0, mem_range.mpr (Nat.succ_pos K)⟩ r_of
  have hrK_pos : 0 < r_K := (Finset.lt_inf'_iff _).mpr fun j _ => (heuc_j j).choose_spec.choose_spec.1
  have hrK_le : ∀ j ≤ K, r_K ≤ r_of j := fun j hj =>
    Finset.inf'_le r_of (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hrK_le2 : r_K ≤ 1 / 2 := (hrK_le 0 (Nat.zero_le K)).trans (heuc_j 0).choose_spec.choose_spec.2.1
  -- Step 2: uniform radius `M_u j` for `u_canon (j + 1)` on `closedBall 0 (R + 1)`, build `outStep j`
  have hMu_ex : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ w ∈ closedBall (0 : ℂ) (R + 1), ‖u_canon (j + 1) w‖ + 2 ≤ M := fun j => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
      (hcanon_diff (j + 1)).continuous.continuousOn
    exact ⟨max B 0 + 2, by linarith [le_max_right B 0], fun w hw => by linarith [hB w hw, le_max_left B 0]⟩
  let M_u : ℕ → ℝ := fun j => (hMu_ex j).choose
  have hMu_pos : ∀ j, 0 < M_u j := fun j => (hMu_ex j).choose_spec.1
  have hMu_bd : ∀ j, ∀ w ∈ closedBall (0 : ℂ) (R + 1), ‖u_canon (j + 1) w‖ + 2 ≤ M_u j :=
    fun j => (hMu_ex j).choose_spec.2
  have hout_ex : ∀ j : ℕ, _ := fun j =>
    exists_outward_step_seq hC EA.S j (M_u j + 1 + 1) 1 (by linarith [hMu_pos j]) zero_lt_one
  let outStep : ℕ → ℕ → ℂ × ℂ → ℂ × ℂ := fun j => (hout_ex j).choose
  let outLim : ℕ → ℂ × ℂ → ℂ × ℂ := fun j =>
    outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j
  let U_step : ℕ → ℕ → ℂ → ℂ := fun n j w =>
    -det2C (eucCompC (deriv (u_ext n j) w))
      (fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (eucCompC (deriv (u_ext n (j + 1)) w)))
  let U_lim : ℕ → ℂ → ℂ := fun j w =>
    -det2C (eucCompC (deriv (u_canon j) w))
      (fderiv ℂ (outLim j) (u_canon (j + 1) w) (eucCompC (deriv (u_canon (j + 1)) w)))
  have hks_nhds : Tendsto EA.S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ EA.S.hks_lim (Eventually.of_forall EA.S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  -- Helper: expand `fderiv ℂ g ζ v` via basis `(1, 0), (0, 1)`
  have hlin_exp : ∀ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : ℂ × ℂ),
      L v = v.1 • L (1, 0) + v.2 • L (0, 1) := fun L v => by
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  -- Helper: holomorphicity and convergence of `w ↦ fderiv ℂ (outStep j n) (u_ext n (j + 1) w) e`
  have hfd_comp : ∀ j < K, ∀ e : ℂ × ℂ,
      DifferentiableOn ℂ (fun w => fderiv ℂ (outLim j) (u_canon (j + 1) w) e) (openBox R r_K) ∧
      (∀ᶠ n in atTop, DifferentiableOn ℂ (fun w => fderiv ℂ (outStep j n) (u_ext n (j + 1) w) e) (openBox R r_K)) ∧
      TendstoUniformlyOn (fun n w => fderiv ℂ (outStep j n) (u_ext n (j + 1) w) e)
        (fun w => fderiv ℂ (outLim j) (u_canon (j + 1) w) e) atTop (complexBox R (r_K / 2)) := by
    intro j _ e
    have hout_sp := (hout_ex j).choose_spec
    have hfd_p := fderiv_unif_of_holo_unif_prod (R := M_u j + 1) (by linarith [hMu_pos j])
      (differentiable_outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j)
      hout_sp.1 hout_sp.2.1 e
    have hcanon_in : ∀ w ∈ openBox R r_K, u_canon (j + 1) w ∈ ball ((0 : ℂ), (0 : ℂ)) (M_u j) := fun w hw => by
      show dist (u_canon (j + 1) w) (0 : ℂ × ℂ) < M_u j
      rw [dist_zero_right]
      linarith [hMu_bd j w (ball_subset_closedBall (openBox_subset_ball hrK_le2 hw))]
    have hu_in_ev : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) (R + 1),
        u_ext n (j + 1) w ∈ ball ((0 : ℂ), (0 : ℂ)) (M_u j) := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hunif (j + 1) (R + 1) (by linarith)).1) 1 zero_lt_one] with n hn w hw
      have hd := hn w hw; rw [dist_comm, dist_eq_norm] at hd
      have htri := norm_add_le (u_ext n (j + 1) w - u_canon (j + 1) w) (u_canon (j + 1) w)
      simp only [sub_add_cancel] at htri
      show dist (u_ext n (j + 1) w) (0 : ℂ × ℂ) < M_u j
      rw [dist_zero_right]; linarith [hMu_bd j w hw]
    refine ⟨hfd_p.1.comp (hcanon_diff (j + 1)).differentiableOn
        (fun w hw => ball_subset_ball (by linarith) (hcanon_in w hw)), ?_, ?_⟩
    · filter_upwards [hfd_p.2.1, hu_in_ev, harm (R + 1) (by linarith),
        EA.harmLen_top.eventually (eventually_ge_atTop (j + 1))] with n hfdn hun ha hjarm
      exact hfdn.comp ((ha.1 (j + 1) hjarm).1.mono (openBox_subset_ball hrK_le2))
        fun w hw => ball_subset_ball (by linarith) (hun w (ball_subset_closedBall (openBox_subset_ball hrK_le2 hw)))
    · have huc : UniformContinuousOn (fun ζ => fderiv ℂ (outLim j) ζ e) (closedBall ((0 : ℂ), (0 : ℂ)) (M_u j)) :=
        (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
          (hfd_p.1.continuousOn.mono (closedBall_subset_ball (by linarith)))
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hfd_p.2.2) (ε / 2) (half_pos hε),
        (Metric.tendstoUniformlyOn_iff.mp (hunif (j + 1) (R + 1) (by linarith)).1) δ hδ_pos,
        hu_in_ev] with n hn1 hn2 hun w hw
      have hw_cl : w ∈ closedBall (0 : ℂ) (R + 1) :=
        ball_subset_closedBall (openBox_subset_ball hrK_le2 (complexBox_subset_openBox (by linarith) hw))
      have h1 : u_canon (j + 1) w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (M_u j) :=
        ball_subset_closedBall (hcanon_in w (complexBox_subset_openBox (by linarith) hw))
      have h2 : u_ext n (j + 1) w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (M_u j) := ball_subset_closedBall (hun w hw_cl)
      have h2_big : u_ext n (j + 1) w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (M_u j + 1) :=
        closedBall_subset_closedBall (by linarith) h2
      exact (dist_triangle _ (fderiv ℂ (outLim j) (u_ext n (j + 1) w) e) _).trans_lt
        (by linarith [hn1 (u_ext n (j + 1) w) h2_big, hδ _ h1 _ h2 (hn2 w hw_cl)])
  -- Helper: pointwise holomorphicity and convergence of `U_step n j → U_lim j`
  have hU_diff_lim : ∀ j < K, DifferentiableOn ℂ (U_lim j) (openBox R r_K) := fun j hj => by
    have hsub_j : openBox R r_K ⊆ openBox R (r_of j) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le j (le_of_lt hj)], by linarith [hw.2, hrK_le j (le_of_lt hj)]⟩
    have hsub_j1 : openBox R r_K ⊆ openBox R (r_of (j + 1)) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le (j + 1) hj], by linarith [hw.2, hrK_le (j + 1) hj]⟩
    have hDj := ((heuc_j j).choose_spec.choose_spec.2.2.2.1).mono hsub_j
    have hDj1 := ((heuc_j (j + 1)).choose_spec.choose_spec.2.2.2.1).mono hsub_j1
    have hL1 := (hfd_comp j hj (1, 0)).1
    have hL2 := (hfd_comp j hj (0, 1)).1
    have hrew : U_lim j = fun w =>
        -det2C (eucCompC (deriv (u_canon j) w))
          ((eucCompC (deriv (u_canon (j + 1)) w)).1 • fderiv ℂ (outLim j) (u_canon (j + 1) w) (1, 0) +
           (eucCompC (deriv (u_canon (j + 1)) w)).2 • fderiv ℂ (outLim j) (u_canon (j + 1) w) (0, 1)) :=
      funext fun w => by dsimp only [U_lim]; rw [hlin_exp]
    rw [hrew]
    have hvec : DifferentiableOn ℂ (fun w =>
        (eucCompC (deriv (u_canon (j + 1)) w)).1 • fderiv ℂ (outLim j) (u_canon (j + 1) w) (1, 0) +
        (eucCompC (deriv (u_canon (j + 1)) w)).2 • fderiv ℂ (outLim j) (u_canon (j + 1) w) (0, 1)) (openBox R r_K) :=
      ((differentiable_fst.comp_differentiableOn hDj1).smul hL1).add
        ((differentiable_snd.comp_differentiableOn hDj1).smul hL2)
    exact (((differentiable_fst.comp_differentiableOn hDj).mul (differentiable_snd.comp_differentiableOn hvec)).sub
      ((differentiable_snd.comp_differentiableOn hDj).mul (differentiable_fst.comp_differentiableOn hvec))).neg
  have hU_ev_j : ∀ j < K, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (U_step n j) (openBox R r_K) ∧
      (∀ x : ℝ, |x| < R + r_K → (U_step n j x).im = 0) ∧
      (∀ w ∈ openBox R r_K,
        outStep j n (u_ext n (j + 1) w) = u_ext n j w ∧
        DifferentiableAt ℂ (outStep j n) (u_ext n (j + 1) w) ∧
        (∀ᶠ ζ in 𝓝 (u_ext n (j + 1) w),
          if EA.S.inwardFwd then
            centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (outStep j n ζ) = ζ
          else
            outStep j n ζ = centeredSectionLiftStep F (EA.S.ks n)
              (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) ζ) ∧
        IsFrameShearC (fderiv ℂ (outStep j n) (u_ext n (j + 1) w))
          (eucCompC (deriv (u_ext n (j + 1)) w)) (deriv (u_ext n (j + 1)) w)
          (eucCompC (deriv (u_ext n j) w)) (deriv (u_ext n j) w) (-U_step n j w)) := by
    intro j hj
    have hout_sp := (hout_ex j).choose_spec
    have hsub_j : openBox R r_K ⊆ openBox R (r_of j) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le j (le_of_lt hj)], by linarith [hw.2, hrK_le j (le_of_lt hj)]⟩
    have hsub_j1 : openBox R r_K ⊆ openBox R (r_of (j + 1)) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le (j + 1) hj], by linarith [hw.2, hrK_le (j + 1) hj]⟩
    have hu_in_ev : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) (R + 1),
        u_ext n (j + 1) w ∈ ball ((0 : ℂ), (0 : ℂ)) (M_u j) := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hunif (j + 1) (R + 1) (by linarith)).1) 1 zero_lt_one] with n hn w hw
      have hd := hn w hw; rw [dist_comm, dist_eq_norm] at hd
      have htri := norm_add_le (u_ext n (j + 1) w - u_canon (j + 1) w) (u_canon (j + 1) w)
      simp only [sub_add_cancel] at htri
      show dist (u_ext n (j + 1) w) (0 : ℂ × ℂ) < M_u j
      rw [dist_zero_right]; linarith [hMu_bd j w hw]
    filter_upwards [(heuc_j j).choose_spec.choose_spec.2.2.2.2.2.1,
      (heuc_j (j + 1)).choose_spec.choose_spec.2.2.2.2.2.1,
      (hfd_comp j hj (1, 0)).2.1, (hfd_comp j hj (0, 1)).2.1,
      hout_sp.1, hout_sp.2.2.1, hout_sp.2.2.2.1, hout_sp.2.2.2.2.1, hout_sp.2.2.2.2.2.1,
      hu_in_ev, harm (R + 1) (by linarith), EA.harmLen_top.eventually (eventually_ge_atTop (j + 1)),
      hks_nhds.eventually hgerms, EA.S.horb_good] with
      n hej hej1 hL1 hL2 houd hou0 hou_eq hou_re hou_det hu_in ha hjarm hg hgd
    have hU_diff : DifferentiableOn ℂ (U_step n j) (openBox R r_K) := by
      have hrew : U_step n j = fun w =>
          -det2C (eucCompC (deriv (u_ext n j) w))
            ((eucCompC (deriv (u_ext n (j + 1)) w)).1 • fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (1, 0) +
             (eucCompC (deriv (u_ext n (j + 1)) w)).2 • fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (0, 1)) :=
        funext fun w => by dsimp only [U_step]; rw [hlin_exp]
      rw [hrew]
      have hDj := hej.1.mono hsub_j
      have hDj1 := hej1.1.mono hsub_j1
      have hvec := ((differentiable_fst.comp_differentiableOn hDj1).smul hL1).add
        ((differentiable_snd.comp_differentiableOn hDj1).smul hL2)
      exact (((differentiable_fst.comp_differentiableOn hDj).mul (differentiable_snd.comp_differentiableOn hvec)).sub
        ((differentiable_snd.comp_differentiableOn hDj).mul (differentiable_fst.comp_differentiableOn hvec))).neg
    -- Step: `outStep j n (u_ext n (j + 1) w) = u_ext n j w` on `ball 0 (R + 1)` via identity theorem
    have hcomp_eq : ∀ w ∈ ball (0 : ℂ) (R + 1), outStep j n (u_ext n (j + 1) w) = u_ext n j w := by
      cases hf : EA.S.inwardFwd
      · intro w hw
        have h1 := ha.2 j (by omega) w hw; simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := hou_eq (u_ext n (j + 1) w) (ball_subset_closedBall (ball_subset_ball (by linarith) (hu_in w (ball_subset_closedBall hw))))
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2
        exact h2.trans h1.symm
      · have hgz := hg.2.2.2.2.2 (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (hgd _)
        obtain ⟨germFwd, germInv, _, _, hg_eq, _, _, hg_inv, _, _, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
        obtain ⟨r2, hBpos, hinj⟩ := centeredSectionLiftStep_inj_of_good F hgz.2.2.2.2.2.2.1
          ⟨germFwd, germInv, hg_eq, fun ζ hζ => (hg_inv ζ hζ).2.1⟩
        have hdiff_lhs : DifferentiableOn ℂ (fun w => outStep j n (u_ext n (j + 1) w)) (ball (0 : ℂ) (R + 1)) :=
          houd.comp (ha.1 (j + 1) hjarm).1 fun w hw =>
            ball_subset_ball (by linarith) (hu_in w (ball_subset_closedBall hw))
        have hlhs0 : outStep j n (u_ext n (j + 1) 0) = (0, 0) := by rw [(ha.1 (j + 1) hjarm).2.1]; exact hou0
        have hev_eq : (fun w => outStep j n (u_ext n (j + 1) w)) =ᶠ[𝓝 (0 : ℂ)] u_ext n j := by
          have hc1 := (hdiff_lhs.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).eventually
            (Metric.ball_mem_nhds _ (half_pos hBpos))
          have hc2 := ((ha.1 j (by omega)).1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).eventually
            (Metric.ball_mem_nhds _ (half_pos hBpos))
          have hball_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) (R + 1) :=
            isOpen_ball.mem_nhds (mem_ball_self (by linarith))
          filter_upwards [hc1, hc2, hball_nhds] with w hw1 hw2 hwb
          have hw1' : ‖outStep j n (u_ext n (j + 1) w)‖ < r2 / 2 := by
            have h1 : dist (outStep j n (u_ext n (j + 1) w)) (0 : ℂ × ℂ) < r2 / 2 := by
              change dist (outStep j n (u_ext n (j + 1) w)) (outStep j n (u_ext n (j + 1) 0)) < r2 / 2 at hw1
              rwa [hlhs0] at hw1
            rwa [dist_zero_right] at h1
          have hw2' : ‖u_ext n j w‖ < r2 / 2 := by
            have h2 : dist (u_ext n j w) (0 : ℂ × ℂ) < r2 / 2 := by
              change dist (u_ext n j w) (u_ext n j 0) < r2 / 2 at hw2
              rwa [(ha.1 j (by omega)).2.1] at hw2
            rwa [dist_zero_right] at h2
          have hsq : ∀ v : ℂ × ℂ, ‖v‖ < r2 / 2 → ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 < r2 ^ 2 := fun v hv => by
            have h1 : ‖v.1‖ < r2 / 2 := lt_of_le_of_lt (le_max_left _ _) (by rwa [← Prod.norm_def])
            have h2 : ‖v.2‖ < r2 / 2 := lt_of_le_of_lt (le_max_right _ _) (by rwa [← Prod.norm_def])
            nlinarith [norm_nonneg v.1, norm_nonneg v.2, hBpos]
          have hrec := ha.2 j (by omega) w hwb; simp only [hf, ↓reduceIte] at hrec
          have hinv := hou_eq (u_ext n (j + 1) w) (ball_subset_closedBall (ball_subset_ball (by linarith) (hu_in w (ball_subset_closedBall hwb))))
          simp only [hf, ↓reduceIte] at hinv
          exact hinj _ _ (hsq _ hw1') (hsq _ hw2') (hinv.trans hrec.symm)
        exact fun w hw => (hdiff_lhs.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          ((ha.1 j (by omega)).1.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
          (mem_ball_self (by linarith)) hev_eq hw
    refine ⟨hU_diff, fun x hx => ?_, fun w hw => ?_⟩
    · -- Real-valued on `(-R - r_K, R + r_K)`
      have hx_in : (x : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
      have hx_open : (x : ℂ) ∈ openBox R r_K := by
        simp only [openBox, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]; exact ⟨hx, hrK_pos⟩
      have hre_j := hej.2.1 x (by linarith [hrK_le j (le_of_lt hj)])
      have hre_j1 := hej1.2.1 x (by linarith [hrK_le (j + 1) hj])
      have hre_u := (ha.1 (j + 1) hjarm).2.2 x (by linarith)
      have hfd_re : ∀ v : ℝ × ℝ, (fderiv ℂ (outStep j n) (u_ext n (j + 1) (x : ℂ)) (ofReal2 v)).1.im = 0 ∧
          (fderiv ℂ (outStep j n) (u_ext n (j + 1) (x : ℂ)) (ofReal2 v)).2.im = 0 := fun v => by
        set ζ₀ := u_ext n (j + 1) (x : ℂ)
        have hζ₀_in : ζ₀ ∈ ball ((0 : ℂ), (0 : ℂ)) (M_u j + 1 + 1) :=
          ball_subset_ball (by linarith) (hu_in (x : ℂ) (ball_subset_closedBall hx_in))
        have hda_l : HasDerivAt (fun s : ℝ => ζ₀ + (s : ℂ) • ofReal2 v) (ofReal2 v) 0 := by
          have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          have h1 : HasDerivAt (fun s : ℝ => ζ₀.1 + (s : ℂ) * (v.1 : ℂ)) (v.1 : ℂ) 0 := by
            simpa using (hs.mul_const (v.1 : ℂ)).const_add ζ₀.1
          have h2 : HasDerivAt (fun s : ℝ => ζ₀.2 + (s : ℂ) * (v.2 : ℂ)) (v.2 : ℂ) 0 := by
            simpa using (hs.mul_const (v.2 : ℂ)).const_add ζ₀.2
          exact h1.prodMk h2
        have hfd := (houd.differentiableAt (isOpen_ball.mem_nhds hζ₀_in)).hasFDerivAt.restrictScalars ℝ
        have h0 : ζ₀ + ((0 : ℝ) : ℂ) • ofReal2 v = ζ₀ := by simp
        have hda_c := (h0 ▸ hfd).comp_hasDerivAt 0 hda_l
        have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hda_c)
        have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hda_c)
        have hev_s : ∀ᶠ s : ℝ in 𝓝 0, ζ₀ + (s : ℂ) • ofReal2 v ∈ closedBall ((0 : ℂ), (0 : ℂ)) (M_u j + 1 + 1) :=
          (hda_l.continuousAt.eventually (isOpen_ball.mem_nhds (by simpa [h0] using hζ₀_in))).mono
            fun _ hs => ball_subset_closedBall hs
        have h0im : ∀ᶠ s : ℝ in 𝓝 0, (outStep j n (ζ₀ + (s : ℂ) • ofReal2 v)).1.im = 0 ∧
            (outStep j n (ζ₀ + (s : ℂ) • ofReal2 v)).2.im = 0 := hev_s.mono fun s hs => by
          have hζ_eq : ζ₀ + (s : ℂ) • ofReal2 v = (((ζ₀.1.re + s * v.1 : ℝ) : ℂ), ((ζ₀.2.re + s * v.2 : ℝ) : ℂ)) := by
            ext
            · simp [Complex.ext_iff, ofReal2, hre_u.1]
            · simp [Complex.ext_iff, ofReal2, hre_u.2]
          rw [hζ_eq]; exact hou_re _ _ (hζ_eq ▸ hs)
        have h1 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h0im.mono fun _ h => h.1)).unique him1
        have h2 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h0im.mono fun _ h => h.2)).unique him2
        exact ⟨by simpa [h0] using h1.symm, by simpa [h0] using h2.symm⟩
      set Dj1_r := ((eucCompC (deriv (u_ext n (j + 1)) (x : ℂ))).1.re, (eucCompC (deriv (u_ext n (j + 1)) (x : ℂ))).2.re)
      have hDj1_eq : eucCompC (deriv (u_ext n (j + 1)) (x : ℂ)) = ofReal2 Dj1_r :=
        Prod.ext (Complex.ext rfl hre_j1.1) (Complex.ext rfl hre_j1.2)
      have hw_im := hfd_re Dj1_r
      set a1 := (eucCompC (deriv (u_ext n j) (x : ℂ))).1.re; set a2 := (eucCompC (deriv (u_ext n j) (x : ℂ))).2.re
      set b1 := (fderiv ℂ (outStep j n) (u_ext n (j + 1) (x : ℂ)) (ofReal2 Dj1_r)).1.re
      set b2 := (fderiv ℂ (outStep j n) (u_ext n (j + 1) (x : ℂ)) (ofReal2 Dj1_r)).2.re
      dsimp only [U_step]; rw [hDj1_eq]
      have ha1 : (eucCompC (deriv (u_ext n j) (x : ℂ))).1 = (a1 : ℂ) := Complex.ext rfl hre_j.1
      have ha2 : (eucCompC (deriv (u_ext n j) (x : ℂ))).2 = (a2 : ℂ) := Complex.ext rfl hre_j.2
      have hb1 : (fderiv ℂ (outStep j n) (u_ext n (j + 1) (x : ℂ)) (ofReal2 Dj1_r)).1 = (b1 : ℂ) := Complex.ext rfl hw_im.1
      have hb2 : (fderiv ℂ (outStep j n) (u_ext n (j + 1) (x : ℂ)) (ofReal2 Dj1_r)).2 = (b2 : ℂ) := Complex.ext rfl hw_im.2
      unfold det2C; rw [ha1, ha2, hb1, hb2]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
      exact Complex.ofReal_im _
    · have hw_ball : w ∈ ball (0 : ℂ) (R + 1) := openBox_subset_ball hrK_le2 hw
      have hu_mem : u_ext n (j + 1) w ∈ ball ((0 : ℂ), (0 : ℂ)) (M_u j + 1 + 1) :=
        ball_subset_ball (by linarith) (hu_in w (ball_subset_closedBall hw_ball))
      refine ⟨hcomp_eq w hw_ball, houd.differentiableAt (isOpen_ball.mem_nhds hu_mem),
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_mem) fun ζ hζ => hou_eq ζ (ball_subset_closedBall hζ), ?_⟩
      have hV_eq : fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (deriv (u_ext n (j + 1)) w) = deriv (u_ext n j) w := by
        have hda1 := ((ha.1 (j + 1) hjarm).1.differentiableAt (isOpen_ball.mem_nhds hw_ball)).hasDerivAt
        have hfd2 := (houd.differentiableAt (isOpen_ball.mem_nhds hu_mem)).hasFDerivAt
        have hc := hfd2.comp_hasDerivAt w hda1
        have hev_w : (fun z => outStep j n (u_ext n (j + 1) z)) =ᶠ[𝓝 w] u_ext n j :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_ball) fun z hz => hcomp_eq z hz
        exact (hc.congr_of_eventuallyEq hev_w.symm).deriv.symm
      have hsh := isFrameShearC_of_det_one (hou_det _ hu_mem) (hej1.2.2 w (hsub_j1 hw)).2.1
        (hej.2.2 w (hsub_j hw)).2.1 hV_eq
      simpa only [U_step, neg_neg] using hsh
  -- Step 3: uniform convergence `U_step n j → U_lim j` on `complexBox R (r_K / 2)` & `deriv` on `r_K / 4`
  have hU_unif : ∀ j < K,
      TendstoUniformlyOn (fun n => U_step n j) (U_lim j) atTop (complexBox R (r_K / 2)) ∧
      TendstoUniformlyOn (fun n => deriv (U_step n j)) (deriv (U_lim j)) atTop (complexBox R (r_K / 4)) := by
    intro j hj
    have hsub_cb_j : complexBox R (r_K / 2) ⊆ complexBox R (r_of j / 2) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le j (le_of_lt hj)], by linarith [hw.2, hrK_le j (le_of_lt hj)]⟩
    have hsub_cb_j1 : complexBox R (r_K / 2) ⊆ complexBox R (r_of (j + 1) / 2) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le (j + 1) hj], by linarith [hw.2, hrK_le (j + 1) hj]⟩
    have hDj_u := (heuc_j j).choose_spec.choose_spec.2.2.2.2.2.2.1.mono hsub_cb_j
    have hDj1_u := (heuc_j (j + 1)).choose_spec.choose_spec.2.2.2.2.2.2.1.mono hsub_cb_j1
    have hL1_u := (hfd_comp j hj (1, 0)).2.2
    have hL2_u := (hfd_comp j hj (0, 1)).2.2
    -- Product of uniformly convergent sequences bounded on a compact set converges uniformly
    have hmul_u : ∀ {f g : ℕ → ℂ → ℂ} {fl gl : ℂ → ℂ} {S : Set ℂ},
        IsCompact S → ContinuousOn fl S → ContinuousOn gl S →
        TendstoUniformlyOn f fl atTop S → TendstoUniformlyOn g gl atTop S →
        TendstoUniformlyOn (fun n w => f n w * g n w) (fun w => fl w * gl w) atTop S := by
      intro f g fl gl S hS hcf hcg hf hg
      obtain ⟨Bf, hBf⟩ := hS.exists_bound_of_continuousOn hcf
      obtain ⟨Bg, hBg⟩ := hS.exists_bound_of_continuousOn hcg
      set M := max (max Bf Bg) 0 + 1
      have hM : 0 < M := by dsimp [M]; linarith [le_max_right (max Bf Bg) 0]
      rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
      intro ε hε
      filter_upwards [hf (min 1 (ε / (3 * M))) (by positivity), hg (min 1 (ε / (3 * M))) (by positivity)] with n hfn hgn w hw
      have hdf : ‖f n w - fl w‖ < min 1 (ε / (3 * M)) := by
        have := hfn w hw; rwa [dist_comm, dist_eq_norm] at this
      have hdg : ‖g n w - gl w‖ < min 1 (ε / (3 * M)) := by
        have := hgn w hw; rwa [dist_comm, dist_eq_norm] at this
      have hfl_b : ‖fl w‖ ≤ M - 1 := by
        dsimp [M]; linarith [hBf w hw, le_max_left Bf Bg, le_max_left (max Bf Bg) 0]
      have hgn_b : ‖g n w‖ ≤ M := by
        have hgl_b : ‖gl w‖ ≤ M - 1 := by
          dsimp [M]; linarith [hBg w hw, le_max_right Bf Bg, le_max_left (max Bf Bg) 0]
        have htri := norm_add_le (g n w - gl w) (gl w); simp only [sub_add_cancel] at htri
        linarith [min_le_left (1 : ℝ) (ε / (3 * M))]
      rw [dist_comm, dist_eq_norm]
      have hrew : f n w * g n w - fl w * gl w = (f n w - fl w) * g n w + fl w * (g n w - gl w) := by ring
      rw [hrew]
      calc ‖(f n w - fl w) * g n w + fl w * (g n w - gl w)‖
          ≤ ‖f n w - fl w‖ * ‖g n w‖ + ‖fl w‖ * ‖g n w - gl w‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) :=
            add_le_add (mul_le_mul (hdf.le.trans (min_le_right _ _)) hgn_b (norm_nonneg _) (by positivity))
              (mul_le_mul (by linarith) (hdg.le.trans (min_le_right _ _)) (norm_nonneg _) hM.le)
        _ = 2 * ε / 3 := by field_simp [hM.ne']; ring
        _ < ε := by linarith
    have hbox_cp : IsCompact (complexBox R (r_K / 2)) := isCompact_complexBox R (r_K / 2)
    have hbox_sub : complexBox R (r_K / 2) ⊆ openBox R r_K := complexBox_subset_openBox (by linarith)
    have hsub_oj : openBox R r_K ⊆ openBox R (r_of j) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le j (le_of_lt hj)], by linarith [hw.2, hrK_le j (le_of_lt hj)]⟩
    have hsub_oj1 : openBox R r_K ⊆ openBox R (r_of (j + 1)) :=
      fun w hw => ⟨by linarith [hw.1, hrK_le (j + 1) hj], by linarith [hw.2, hrK_le (j + 1) hj]⟩
    have hDj_c := ((heuc_j j).choose_spec.choose_spec.2.2.2.1.mono hsub_oj).continuousOn.mono hbox_sub
    have hDj1_c := ((heuc_j (j + 1)).choose_spec.choose_spec.2.2.2.1.mono hsub_oj1).continuousOn.mono hbox_sub
    have hL1_c := (hfd_comp j hj (1, 0)).1.continuousOn.mono hbox_sub
    have hL2_c := (hfd_comp j hj (0, 1)).1.continuousOn.mono hbox_sub
    have hcomp1 : ∀ {f : ℕ → ℂ → ℂ × ℂ} {fl : ℂ → ℂ × ℂ},
        TendstoUniformlyOn f fl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn (fun n w => (f n w).1) (fun w => (fl w).1) atTop (complexBox R (r_K / 2)) :=
      fun {f fl} hf => (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        (Metric.tendstoUniformlyOn_iff.mp hf ε hε).mono fun n hn w hw => by
          have h := hn w hw; rw [dist_eq_norm, Prod.norm_def] at h
          rw [dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) h)
    have hcomp2 : ∀ {f : ℕ → ℂ → ℂ × ℂ} {fl : ℂ → ℂ × ℂ},
        TendstoUniformlyOn f fl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn (fun n w => (f n w).2) (fun w => (fl w).2) atTop (complexBox R (r_K / 2)) :=
      fun {f fl} hf => (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        (Metric.tendstoUniformlyOn_iff.mp hf ε hε).mono fun n hn w hw => by
          have h := hn w hw; rw [dist_eq_norm, Prod.norm_def] at h
          rw [dist_eq_norm]; exact lt_of_le_of_lt (le_max_right _ _) h)
    have hadd_u : ∀ {f g : ℕ → ℂ → ℂ} {fl gl : ℂ → ℂ},
        TendstoUniformlyOn f fl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn g gl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn (fun n w => f n w + g n w) (fun w => fl w + gl w) atTop (complexBox R (r_K / 2)) :=
      fun {f g fl gl} hf hg => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        ((Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε)).and
          (Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε))).mono fun n ⟨h1, h2⟩ w hw => by
          rw [dist_eq_norm]; have heq := norm_add_le (fl w - f n w) (gl w - g n w)
          have hsub : fl w + gl w - (f n w + g n w) = (fl w - f n w) + (gl w - g n w) := by ring
          rw [hsub]; linarith [h1 w hw, h2 w hw, dist_eq_norm (fl w) (f n w), dist_eq_norm (gl w) (g n w)]
    have hsub_u : ∀ {f g : ℕ → ℂ → ℂ} {fl gl : ℂ → ℂ},
        TendstoUniformlyOn f fl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn g gl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn (fun n w => f n w - g n w) (fun w => fl w - gl w) atTop (complexBox R (r_K / 2)) :=
      fun {f g fl gl} hf hg => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        ((Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε)).and
          (Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε))).mono fun n ⟨h1, h2⟩ w hw => by
          rw [dist_eq_norm]; have heq := norm_sub_le (fl w - f n w) (gl w - g n w)
          have hsub : fl w - gl w - (f n w - g n w) = (fl w - f n w) - (gl w - g n w) := by ring
          rw [hsub]; linarith [h1 w hw, h2 w hw, dist_eq_norm (fl w) (f n w), dist_eq_norm (gl w) (g n w)]
    have hneg_u : ∀ {f : ℕ → ℂ → ℂ} {fl : ℂ → ℂ},
        TendstoUniformlyOn f fl atTop (complexBox R (r_K / 2)) →
        TendstoUniformlyOn (fun n w => -f n w) (fun w => -fl w) atTop (complexBox R (r_K / 2)) :=
      fun hf => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        (Metric.tendstoUniformlyOn_iff.mp hf ε hε).mono fun n hn w hw => by
          simpa only [dist_eq_norm, neg_sub_neg, norm_sub_rev] using hn w hw
    have hw1_u := hadd_u
      (hmul_u hbox_cp (continuous_fst.comp_continuousOn hDj1_c) (continuous_fst.comp_continuousOn hL1_c) (hcomp1 hDj1_u) (hcomp1 hL1_u))
      (hmul_u hbox_cp (continuous_snd.comp_continuousOn hDj1_c) (continuous_fst.comp_continuousOn hL2_c) (hcomp2 hDj1_u) (hcomp1 hL2_u))
    have hw2_u := hadd_u
      (hmul_u hbox_cp (continuous_fst.comp_continuousOn hDj1_c) (continuous_snd.comp_continuousOn hL1_c) (hcomp1 hDj1_u) (hcomp2 hL1_u))
      (hmul_u hbox_cp (continuous_snd.comp_continuousOn hDj1_c) (continuous_snd.comp_continuousOn hL2_c) (hcomp2 hDj1_u) (hcomp2 hL2_u))
    have hw1_c := ((continuous_fst.comp_continuousOn hDj1_c).mul (continuous_fst.comp_continuousOn hL1_c)).add
      ((continuous_snd.comp_continuousOn hDj1_c).mul (continuous_fst.comp_continuousOn hL2_c))
    have hw2_c := ((continuous_fst.comp_continuousOn hDj1_c).mul (continuous_snd.comp_continuousOn hL1_c)).add
      ((continuous_snd.comp_continuousOn hDj1_c).mul (continuous_snd.comp_continuousOn hL2_c))
    have hdet_u := hneg_u (hsub_u
      (hmul_u hbox_cp (continuous_fst.comp_continuousOn hDj_c) hw2_c (hcomp1 hDj_u) hw2_u)
      (hmul_u hbox_cp (continuous_snd.comp_continuousOn hDj_c) hw1_c (hcomp2 hDj_u) hw1_u))
    have hU_eq_u : TendstoUniformlyOn (fun n => U_step n j) (U_lim j) atTop (complexBox R (r_K / 2)) := by
      rw [Metric.tendstoUniformlyOn_iff] at hdet_u ⊢
      intro ε hε
      refine (hdet_u ε hε).mono fun n hn w hw => ?_
      have h1 : U_lim j w = -((eucCompC (deriv (u_canon j) w)).1 *
            ((eucCompC (deriv (u_canon (j + 1)) w)).1 * (fderiv ℂ (outLim j) (u_canon (j + 1) w) (1, 0)).2 +
             (eucCompC (deriv (u_canon (j + 1)) w)).2 * (fderiv ℂ (outLim j) (u_canon (j + 1) w) (0, 1)).2) -
          (eucCompC (deriv (u_canon j) w)).2 *
            ((eucCompC (deriv (u_canon (j + 1)) w)).1 * (fderiv ℂ (outLim j) (u_canon (j + 1) w) (1, 0)).1 +
             (eucCompC (deriv (u_canon (j + 1)) w)).2 * (fderiv ℂ (outLim j) (u_canon (j + 1) w) (0, 1)).1)) := by
        dsimp only [U_lim, det2C]; rw [hlin_exp]; simp [smul_eq_mul]
      have h2 : U_step n j w = -((eucCompC (deriv (u_ext n j) w)).1 *
            ((eucCompC (deriv (u_ext n (j + 1)) w)).1 * (fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (1, 0)).2 +
             (eucCompC (deriv (u_ext n (j + 1)) w)).2 * (fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (0, 1)).2) -
          (eucCompC (deriv (u_ext n j) w)).2 *
            ((eucCompC (deriv (u_ext n (j + 1)) w)).1 * (fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (1, 0)).1 +
             (eucCompC (deriv (u_ext n (j + 1)) w)).2 * (fderiv ℂ (outStep j n) (u_ext n (j + 1) w) (0, 1)).1)) := by
        dsimp only [U_step, det2C]; rw [hlin_exp]; simp [smul_eq_mul]
      rw [h1, h2]; exact hn w hw
    have hsub_34 : openBox R (3 * r_K / 4) ⊆ openBox R r_K :=
      fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hU_der := tendstoUniformlyOn_deriv_of_openBox (r₁ := r_K / 4) (r₂ := 3 * r_K / 4) (by linarith)
      ((hU_diff_lim j hj).mono hsub_34)
      ((hU_ev_j j hj).mono fun n hn => hn.1.mono hsub_34)
      (by
        have heq : complexBox R ((r_K / 4 + 3 * r_K / 4) / 2) = complexBox R (r_K / 2) := by congr 1; ring
        rw [heq]; exact hU_eq_u)
    exact ⟨hU_eq_u, hU_der⟩
  have hU_all := ((Filter.eventually_all_finset (Finset.range K)).mpr fun j hj =>
    hU_ev_j j (mem_range.mp hj)).mono fun n hn j (hj : j < K) => hn j (mem_range.mpr hj)
  refine ⟨r_K, outStep, U_step, U_lim, hrK_pos, hrK_le2,
    fun j hj => ⟨hU_diff_lim j hj, fun t _ => (curveShearStep_eq_neg_outLimStep_shear EA hcanon_diff hcanon_real j t).symm⟩,
    hU_all, hU_unif⟩


end

end SmallParameterStandardMap.R22.Step3
