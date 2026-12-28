module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b2a2_CutoffGluing

@[expose] public section

/-!
# R22 Step 2b2b2b1: Subsequential Limit Identification (`R22` L101–107)

Proves `exterior_subseq_limit_is_canonical`: given any diagonalized exterior arm sequence `u_ext`
agreeing with cutoff-glued families `u_m` on `ball 0 (R_seq m)` (`R_seq m → ∞`), every entire
subsequential limit `u_lim` satisfies all hypotheses of `exterior_limit_is_canonical` (`Step2b2b2b1b`)
and therefore equals `matApp B_in (C_canon.Γ j t - scheduleLiftIter ... j z_lift)` on all of `ℝ`.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma abs_det2_le_mul_norm2 (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : det2 u v ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (normSq2_nonneg u)] at hrt
  exact hrt

private lemma tendstoUniformlyOn_comp_subseq {α β : Type*} [PseudoMetricSpace β]
    {f : ℕ → α → β} {g : α → β} {S : Set α} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hunif : TendstoUniformlyOn f g atTop S) :
    TendstoUniformlyOn (fun n => f (ψ n)) g atTop S :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hψ.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp hunif) ε hε)

private lemma subseq_limit_recurrence {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {R_seq : ℕ → ℝ} (hR_top : Tendsto R_seq atTop atTop)
    {u_m : ℕ → ℕ → ℤ → ℂ → ℂ × ℂ}
    (hu_m_rec : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) (R_seq m),
      if EA.S.inwardFwd then
        centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j))
          (u_m m n (inwardDate (EA.S.o_ext n) true j) w) =
          u_m m n (inwardDate (EA.S.o_ext n) true (j + 1)) w
      else
        u_m m n (inwardDate (EA.S.o_ext n) false j) w =
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
            (u_m m n (inwardDate (EA.S.o_ext n) false (j + 1)) w))
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ}
    (hagree_m : ∀ m₀ : ℕ, ∀ᶠ n in atTop, ∀ j ≤ EA.armLen n, ∀ w ∈ ball (0 : ℂ) (R_seq m₀),
      u_ext n j w = u_m m₀ n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w)
    {ψ : ℕ → ℕ} {u_lim : ℕ → ℂ → ℂ × ℂ} (hψ : StrictMono ψ)
    (hunif : ∀ (j : ℕ) (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun n => u_ext (ψ n) j) (u_lim j) atTop (closedBall (0 : ℂ) R))
    (j : ℕ) (t : ℝ) :
    u_lim j (t : ℂ) = outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j
      (u_lim (j + 1) (t : ℂ)) := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_top.eventually (eventually_gt_atTop (|t| + 1)))
  have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) (|t| + 1) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hconv_j := (hunif j (|t| + 1) (by positivity)).tendsto_at ht_cb
  have hconv_j1 := (hunif (j + 1) (|t| + 1) (by positivity)).tendsto_at ht_cb
  have hfast := inward_fast_state_converges EA.S
  cases hf : EA.S.inwardFwd
  · obtain ⟨hsh, hs, hq, hp⟩ := hfast (j + 1)
    obtain ⟨hunif_g, _, _⟩ := centered_germ_limit_eventually F EA.S.hks_pos EA.S.hks_lim
      EA.S.hDp EA.S.hDm EA.S.hs₀ EA.S.hs₀_le (EA.S.horb_good.mono fun n hn => hn _) hsh hs hq hp
    let R_g : ℝ := ‖u_lim (j + 1) (t : ℂ)‖ + 2
    have hg_unif := tendstoUniformlyOn_comp_subseq hψ (hunif_g R_g (by positivity))
    have hcomp_lim : Tendsto (fun n => centeredSectionLiftStep F (EA.S.ks (ψ n))
          (EA.S.orb (ψ n) (inwardDate (EA.S.o_ext (ψ n)) false (j + 1))) (u_ext (ψ n) (j + 1) (t : ℂ)))
        atTop (𝓝 (outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ j
          (u_lim (j + 1) (t : ℂ)))) := by
      have hcont := (differentiable_limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀
        (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).1
        (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).2.1
        (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).2.2).continuous
      rw [Metric.tendsto_nhds]; intro ε hε
      have h1 := (Metric.tendstoUniformlyOn_iff.mp hg_unif) (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp (hcont.continuousAt.tendsto.comp hconv_j1)) (ε / 2) (half_pos hε)
      have h3 := (Metric.tendsto_nhds.mp hconv_j1) 1 one_pos
      filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
      have hmem : u_ext (ψ n) (j + 1) (t : ℂ) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_g := by
        show dist _ (0 : ℂ × ℂ) ≤ R_g; rw [dist_zero_right]
        have htri := norm_add_le (u_ext (ψ n) (j + 1) (t : ℂ) - u_lim (j + 1) (t : ℂ)) (u_lim (j + 1) (t : ℂ))
        simp only [sub_add_cancel] at htri; rw [dist_eq_norm] at hn3; dsimp [R_g]; linarith
      have ha := hn1 _ hmem; rw [dist_comm] at ha; simp only [hf] at ha
      dsimp only [Function.comp_apply] at hn2
      simp only [outLimStep, Bool.false_eq_true, ↓reduceIte]
      exact (dist_triangle _ (limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀
        (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).1
        (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).2.1
        (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).2.2
        (u_ext (ψ n) (j + 1) (t : ℂ))) _).trans_lt (by linarith [ha, hn2])
    have hev_eq : ∀ᶠ n in atTop, u_ext (ψ n) j (t : ℂ) =
        centeredSectionLiftStep F (EA.S.ks (ψ n))
          (EA.S.orb (ψ n) (inwardDate (EA.S.o_ext (ψ n)) false (j + 1))) (u_ext (ψ n) (j + 1) (t : ℂ)) := by
      filter_upwards [hψ.tendsto_atTop.eventually (hagree_m m₀),
        hψ.tendsto_atTop.eventually (hu_m_rec m₀),
        hψ.tendsto_atTop.eventually (EA.harmLen_top.eventually (eventually_gt_atTop j))] with n hag hrec hjarm
      have ht_in : (t : ℂ) ∈ ball (0 : ℂ) (R_seq m₀) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [hm₀ m₀ le_rfl]
      rw [hag j hjarm.le _ ht_in, hag (j + 1) hjarm _ ht_in]
      simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hrec j hjarm (t : ℂ) ht_in
    exact tendsto_nhds_unique hconv_j (hcomp_lim.congr' (hev_eq.mono fun _ h => h.symm))
  · obtain ⟨hsh, hs, hq, hp⟩ := hfast j
    obtain ⟨hunif_g, _, _⟩ := centered_germ_limit_eventually F EA.S.hks_pos EA.S.hks_lim
      EA.S.hDp EA.S.hDm EA.S.hs₀ EA.S.hs₀_le (EA.S.horb_good.mono fun n hn => hn _) hsh hs hq hp
    let R_g : ℝ := ‖u_lim j (t : ℂ)‖ + 2
    have hg_unif := tendstoUniformlyOn_comp_subseq hψ (hunif_g R_g (by positivity))
    let tr := inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ true EA.S.i₀ EA.S.q₀ EA.S.p₀ j
    have hcomp_lim : Tendsto (fun n => centeredSectionLiftStep F (EA.S.ks (ψ n))
          (EA.S.orb (ψ n) (inwardDate (EA.S.o_ext (ψ n)) true j)) (u_ext (ψ n) j (t : ℂ)))
        atTop (𝓝 (limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀ tr.1 tr.2.1 tr.2.2
          (u_lim j (t : ℂ)))) := by
      have hcont := (differentiable_limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀
        tr.1 tr.2.1 tr.2.2).continuous
      rw [Metric.tendsto_nhds]; intro ε hε
      have h1 := (Metric.tendstoUniformlyOn_iff.mp hg_unif) (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp (hcont.continuousAt.tendsto.comp hconv_j)) (ε / 2) (half_pos hε)
      have h3 := (Metric.tendsto_nhds.mp hconv_j) 1 one_pos
      filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
      have hmem : u_ext (ψ n) j (t : ℂ) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_g := by
        show dist _ (0 : ℂ × ℂ) ≤ R_g; rw [dist_zero_right]
        have htri := norm_add_le (u_ext (ψ n) j (t : ℂ) - u_lim j (t : ℂ)) (u_lim j (t : ℂ))
        simp only [sub_add_cancel] at htri; rw [dist_eq_norm] at hn3; dsimp [R_g]; linarith
      have ha := hn1 _ hmem; rw [dist_comm] at ha; simp only [hf] at ha
      dsimp only [Function.comp_apply] at hn2
      exact (dist_triangle _ (limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀
        tr.1 tr.2.1 tr.2.2 (u_ext (ψ n) j (t : ℂ))) _).trans_lt (by linarith [ha, hn2])
    have hev_eq : ∀ᶠ n in atTop, centeredSectionLiftStep F (EA.S.ks (ψ n))
          (EA.S.orb (ψ n) (inwardDate (EA.S.o_ext (ψ n)) true j)) (u_ext (ψ n) j (t : ℂ)) =
        u_ext (ψ n) (j + 1) (t : ℂ) := by
      filter_upwards [hψ.tendsto_atTop.eventually (hagree_m m₀),
        hψ.tendsto_atTop.eventually (hu_m_rec m₀),
        hψ.tendsto_atTop.eventually (EA.harmLen_top.eventually (eventually_gt_atTop j))] with n hag hrec hjarm
      have ht_in : (t : ℂ) ∈ ball (0 : ℂ) (R_seq m₀) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [hm₀ m₀ le_rfl]
      rw [hag j hjarm.le _ ht_in, hag (j + 1) hjarm _ ht_in]
      simpa only [hf, ↓reduceIte] using hrec j hjarm (t : ℂ) ht_in
    have hfwd_eq : limitingCenteredPhysicalStep EA.S.D_plus EA.S.D_minus EA.S.s₀ tr.1 tr.2.1 tr.2.2
        (u_lim j (t : ℂ)) = u_lim (j + 1) (t : ℂ) :=
      tendsto_nhds_unique hcomp_lim (hconv_j1.congr' (hev_eq.mono fun _ h => h.symm))
    simp only [outLimStep, ↓reduceIte]
    rw [← hfwd_eq, limitingCenteredPhysicalStep_left_inv EA.S.D_plus EA.S.D_minus EA.S.hs₀]

private lemma subseq_limit_deep_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {M_seq R_seq : ℕ → ℝ} (hR_top : Tendsto R_seq atTop atTop)
    (hM_half : ∀ m, (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose ≤ M_seq m)
    {u_m : ℕ → ℕ → ℤ → ℂ → ℂ × ℂ} {K_m : ℕ → ℕ}
    (hu_m_deep : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ j : ℕ, K_m m < j → j ≤ EA.armLen n →
      ∃ m_r : ℝ, M_seq m < m_r ∧
        (∃ k_r, j ≤ k_r ∧ k_r ≤ EA.armLen n ∧
          m_r = EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_r)) ∧
        m_r - 2 - EA.C_adj * Real.log (2 + m_r) ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ∧
        let A_maj : ℝ := max (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr + 1
        let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
        let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
        let V₀ := centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n) J_peak (EA.v_J n) (EA.d_J n)
        ∀ w ∈ ball (0 : ℂ) (R_seq m),
          norm2C (u_m m n i w) ≤
            2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) *
              Real.exp (EA.H n i - 2 * m_r) * ‖w‖ ∧
          norm2C (u_m m n i w - w • ofReal2 (V₀ i)) ≤
            EA.C_tr * Real.exp 4 * (2 + m_r) ^ (EA.C_tr + 2 * EA.C_adj) *
              Real.exp (EA.H n i - m_r) *
              (‖w‖ * Real.exp (-m_r - 19 * EA.κ * m_r) +
                4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * EA.κ * m_r) * ‖w‖))
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ}
    (hagree_m : ∀ m₀ : ℕ, ∀ᶠ n in atTop, ∀ j ≤ EA.armLen n, ∀ w ∈ ball (0 : ℂ) (R_seq m₀),
      u_ext n j w = u_m m₀ n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w)
    {ψ : ℕ → ℕ} {u_lim : ℕ → ℂ → ℂ × ℂ} (hψ : StrictMono ψ)
    (hunif : ∀ (j : ℕ) (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun n => u_ext (ψ n) j) (u_lim j) atTop (closedBall (0 : ℂ) R))
    {ε : ℝ} (hε : 0 < ε) (hεχ : ε ≤ EA.χ / 4) (R : ℝ) (hR : 0 < R) :
    let A_maj : ℝ := max (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr + 1
    ∃ j₁ : ℕ, ∀ j ≥ j₁, ∀ w ∈ closedBall (0 : ℂ) R,
      let P_d := A_maj + EA.C_tr + 2 * EA.C_adj
      let m_lo := (EA.χ - ε) * (j : ℝ) - 1
      let m_hi := 2 * ((EA.χ + ε) * (j : ℝ) + 1)
      0 < m_lo ∧ EA.h_lim j ≤ (EA.χ + ε) * (j : ℝ) ∧
      norm2C (u_lim j w) ≤
        2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_hi) ^ P_d *
          Real.exp (EA.h_lim j + 1 - 2 * m_lo) * R ∧
      (w.im = 0 →
        let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
        let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
        let E_j := matApp B_in (matApp (scheduleLiftDerivIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift) EA.E_ang)
        |det2 E_j ((u_lim j w).1.re, (u_lim j w).2.re) - w.re| ≤
          norm2 E_j * (EA.C_tr * Real.exp 4 * (2 + m_hi) ^ (EA.C_tr + 2 * EA.C_adj) *
            Real.exp (EA.h_lim j + 1 - m_lo) *
            (R * Real.exp (-m_lo - 19 * EA.κ * m_lo) +
              4 * A_maj * (2 + m_hi) ^ A_maj * Real.exp (-m_lo - 24 * EA.κ * m_lo) * R))) := by
  intro A_maj
  have hMhalf_spec := (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose_spec
  have hAmaj_pos : 0 < A_maj := by linarith [EA.hCtr1, le_max_right (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr]
  have hP_nn : 0 ≤ A_maj + EA.C_tr + 2 * EA.C_adj := by have := EA.hCtr1; have := EA.hCadj1; positivity
  have hP1_nn : 0 ≤ EA.C_tr + 2 * EA.C_adj := by have := EA.hCtr1; have := EA.hCadj1; positivity
  have hks_nhds : Tendsto EA.S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ EA.S.hks_lim (Eventually.of_forall EA.S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  obtain ⟨j₀_min, hj₀_min⟩ := iterated_height_minimum_asymp hε (by linarith [EA.hχ])
    EA.hH_lim EA.hχ_lim EA.hend
  obtain ⟨j₀_hi, hj₀_hi⟩ := Filter.eventually_atTop.mp
    (EA.hχ_lim.eventually (Iio_mem_nhds (show EA.χ < EA.χ + ε by linarith)))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_top.eventually (eventually_gt_atTop R))
  refine ⟨max (max j₀_min j₀_hi) (max (K_m m₀ + 1) (Nat.ceil ((2 / (EA.χ - ε)) + 1) + 1)), fun j hj w hw => ?_⟩
  have hj_min : j₀_min ≤ j := by omega
  have hj_hi : j₀_hi ≤ j := by omega
  have hj_K : K_m m₀ < j := by omega
  have hchi_sub : 0 < EA.χ - ε := by linarith [EA.hχ]
  have hj_big : (2 / (EA.χ - ε)) + 1 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((2 / (EA.χ - ε)) + 1) ≤ j by omega))
  set m_lo := (EA.χ - ε) * (j : ℝ) - 1
  set m_hi := 2 * ((EA.χ + ε) * (j : ℝ) + 1)
  have hm_lo_pos : 0 < m_lo := by
    have hmul := mul_le_mul_of_nonneg_left hj_big hchi_sub.le
    have hcancel : (EA.χ - ε) * (2 / (EA.χ - ε) + 1) = 2 + (EA.χ - ε) := by field_simp [hchi_sub.ne']
    dsimp [m_lo]; linarith
  have hhl_hi : EA.h_lim j ≤ (EA.χ + ε) * (j : ℝ) := by
    have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact ((div_lt_iff₀ hj_pos).mp (hj₀_hi j hj_hi)).le
  have hw_ball : w ∈ ball (0 : ℂ) (R_seq m₀) := closedBall_subset_ball (hm₀ m₀ le_rfl) hw
  have hw_le : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  have hconv_w := (hunif j R hR).tendsto_at hw
  have h2c_lim : Tendsto (fun n => norm2C (u_ext (ψ n) j w)) atTop (𝓝 (norm2C (u_lim j w))) := by
    have hcont : Continuous norm2C :=
      (((continuous_norm.comp continuous_fst).pow 2 |>.add
        ((continuous_norm.comp continuous_snd).pow 2)).sqrt)
    exact hcont.continuousAt.tendsto.comp hconv_w
  have h1_ev : ∀ᶠ n in atTop, norm2C (u_ext (ψ n) j w) ≤
      2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_hi) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) *
        Real.exp (EA.h_lim j + 1 - 2 * m_lo) * R := by
    filter_upwards [hψ.tendsto_atTop.eventually (hagree_m m₀),
      hψ.tendsto_atTop.eventually (hu_m_deep m₀),
      hψ.tendsto_atTop.eventually (EA.harmLen_top.eventually (eventually_ge_atTop j)),
      hψ.tendsto_atTop.eventually (hj₀_min j hj_min),
      hψ.tendsto_atTop.eventually ((EA.hH_lim j).eventually (Iic_mem_nhds (by linarith : EA.h_lim j < EA.h_lim j + 1)))] with
      n hag hdeep hjarm hmin_n hHj_n
    rw [hag j hjarm w hw_ball]
    obtain ⟨m_r, hm_r_gt, ⟨k_r, hkr1, hkr2, rfl⟩, hHj_ge, hbd_r⟩ := hdeep j hj_K hjarm
    have hm_lo_le : m_lo ≤ EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r) := hmin_n k_r hkr1 hkr2
    have hm_r_le_hi : EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r) ≤ m_hi := by
      have hhalf := hMhalf_spec.2 _ (le_trans (hM_half m₀) hm_r_gt.le); dsimp [m_hi]; linarith
    refine (hbd_r w hw_ball).1.trans ?_
    have hpow : (2 + EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r)) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) ≤
        (2 + m_hi) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hP_nn
    have hexp : Real.exp (EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd j) -
          2 * EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r)) ≤
        Real.exp (EA.h_lim j + 1 - 2 * m_lo) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 4 := by have := EA.hCtr1; positivity
    have h1 := mul_le_mul_of_nonneg_left hpow hfac
    have h2 := mul_le_mul h1 hexp (Real.exp_pos _).le (mul_nonneg hfac (Real.rpow_nonneg (by linarith) _))
    exact mul_le_mul h2 hw_le (norm_nonneg w) (mul_nonneg (mul_nonneg hfac (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le)
  refine ⟨hm_lo_pos, hhl_hi, le_of_tendsto h2c_lim h1_ev, fun hw_im => ?_⟩
  set B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
  set z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
  set E_j := matApp B_in (matApp (scheduleLiftDerivIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift) EA.E_ang)
  let E_seq : ℕ → ℝ × ℝ := fun n =>
    matApp (transferMat (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n)
      (EA.S.o_ext n) (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) (matApp B_in EA.E_ang)
  have hE_lim : Tendsto E_seq atTop (𝓝 E_j) := by
    have hmat_lim := returnDeriv_inward_tendsto EA.S EA.hK j
    have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => matApp M (matApp B_in EA.E_ang) := by
      have hc : ∀ a b : Fin 2, Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b := fun a b =>
        (continuous_apply b : Continuous fun v : Fin 2 → ℝ => v b).comp (continuous_apply a)
      unfold matApp
      exact (((hc 0 0).mul continuous_const).add ((hc 0 1).mul continuous_const)).prodMk
        (((hc 1 0).mul continuous_const).add ((hc 1 1).mul continuous_const))
    have hmul_lim := (hcont.tendsto _).comp hmat_lim
    have hdetB := inwardFrame_det_ne_zero EA.S.hs₀ EA.S.inwardFwd
    have hBL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB)
    have hlim_eq : matApp (B_in * scheduleLiftDerivIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift * B_in⁻¹)
          (matApp B_in EA.E_ang) = E_j := by
      rw [← matApp_mul, Matrix.mul_assoc, Matrix.mul_assoc, hBL, mul_one, matApp_mul]
    rw [hlim_eq] at hmul_lim
    exact hmul_lim
  let rhs_bd : ℝ := EA.C_tr * Real.exp 4 * (2 + m_hi) ^ (EA.C_tr + 2 * EA.C_adj) *
      Real.exp (EA.h_lim j + 1 - m_lo) *
      (R * Real.exp (-m_lo - 19 * EA.κ * m_lo) +
        4 * A_maj * (2 + m_hi) ^ A_maj * Real.exp (-m_lo - 24 * EA.κ * m_lo) * R)
  have hdet_lhs_lim : Tendsto (fun n =>
        |det2 (E_seq (ψ n)) ((u_ext (ψ n) j w).1.re, (u_ext (ψ n) j w).2.re) -
          w.re * det2 (matApp B_in EA.E_ang)
            (centralVel (F.sec (EA.S.ks (ψ n))).returnDeriv (EA.S.orb (ψ n)) (EA.H (ψ n))
              (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd (EA.armLen (ψ n))) (EA.v_J (ψ n)) (EA.d_J (ψ n))
              (EA.S.o_ext (ψ n)))|)
      atTop (𝓝 |det2 E_j ((u_lim j w).1.re, (u_lim j w).2.re) - w.re|) := by
    have hre_lim : Tendsto (fun n => ((u_ext (ψ n) j w).1.re, (u_ext (ψ n) j w).2.re))
        atTop (𝓝 ((u_lim j w).1.re, (u_lim j w).2.re)) :=
      ((Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)).continuousAt.tendsto.comp hconv_w
    have hdet_cont : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2 :=
      ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
        ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
    have hd1 := (hdet_cont.tendsto _).comp ((hE_lim.comp hψ.tendsto_atTop).prodMk_nhds hre_lim)
    have hd2 := (EA.hdet_V0.comp hψ.tendsto_atTop).const_mul w.re
    have hsub_lim := hd1.sub hd2
    rw [mul_one] at hsub_lim
    exact continuous_abs.continuousAt.tendsto.comp hsub_lim
  have hrhs_lim : Tendsto (fun n => norm2 (E_seq (ψ n)) * rhs_bd) atTop (𝓝 (norm2 E_j * rhs_bd)) := by
    have hn_cont : Continuous norm2 := ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
    exact ((hn_cont.tendsto _).comp (hE_lim.comp hψ.tendsto_atTop)).mul_const rhs_bd
  have h2_ev : ∀ᶠ n in atTop,
      |det2 (E_seq (ψ n)) ((u_ext (ψ n) j w).1.re, (u_ext (ψ n) j w).2.re) -
        w.re * det2 (matApp B_in EA.E_ang)
          (centralVel (F.sec (EA.S.ks (ψ n))).returnDeriv (EA.S.orb (ψ n)) (EA.H (ψ n))
            (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd (EA.armLen (ψ n))) (EA.v_J (ψ n)) (EA.d_J (ψ n))
            (EA.S.o_ext (ψ n)))| ≤
      norm2 (E_seq (ψ n)) * rhs_bd := by
    filter_upwards [hψ.tendsto_atTop.eventually (hagree_m m₀),
      hψ.tendsto_atTop.eventually (hu_m_deep m₀),
      hψ.tendsto_atTop.eventually (EA.harmLen_top.eventually (eventually_ge_atTop j)),
      hψ.tendsto_atTop.eventually (hj₀_min j hj_min),
      hψ.tendsto_atTop.eventually ((EA.hH_lim j).eventually (Iic_mem_nhds (by linarith : EA.h_lim j < EA.h_lim j + 1))),
      hψ.tendsto_atTop.eventually (hks_nhds.eventually hgerms),
      hψ.tendsto_atTop.eventually EA.S.horb_good] with
      n hag hdeep hjarm hmin_n hHj_n hg_n hgd_n
    rw [hag j hjarm w hw_ball]
    obtain ⟨m_r, hm_r_gt, ⟨k_r, hkr1, hkr2, rfl⟩, hHj_ge, hbd_r⟩ := hdeep j hj_K hjarm
    have hm_lo_le : m_lo ≤ EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r) := hmin_n k_r hkr1 hkr2
    have hm_r_le_hi : EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r) ≤ m_hi := by
      have hhalf := hMhalf_spec.2 _ (le_trans (hM_half m₀) hm_r_gt.le); dsimp [m_hi]; linarith
    have hdet_all : ∀ t : ℤ, ((F.sec (EA.S.ks (ψ n))).returnDeriv (EA.S.orb (ψ n) t)).det = 1 :=
      fun t => (hg_n.2.2.2.2.2 (EA.S.orb (ψ n) t) (hgd_n t)).2.2.2.2.1
    set Jp := inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd (EA.armLen (ψ n))
    set V₀ := centralVel (F.sec (EA.S.ks (ψ n))).returnDeriv (EA.S.orb (ψ n)) (EA.H (ψ n)) Jp (EA.v_J (ψ n)) (EA.d_J (ψ n))
    set i := inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd j
    have hdet_V : det2 (E_seq (ψ n)) (V₀ i) = det2 (matApp B_in EA.E_ang) (V₀ (EA.S.o_ext (ψ n))) := by
      dsimp only [E_seq, V₀]; rw [← centralVel_transport hdet_all (EA.S.o_ext (ψ n)) i]
      rw [det2_matApp, transferMat_det hdet_all (EA.S.o_ext (ψ n)) i, one_mul]
    have hsub_det : det2 (E_seq (ψ n)) ((u_m m₀ (ψ n) i w).1.re, (u_m m₀ (ψ n) i w).2.re) -
          w.re * det2 (matApp B_in EA.E_ang) (V₀ (EA.S.o_ext (ψ n))) =
        det2 (E_seq (ψ n)) (((u_m m₀ (ψ n) i w).1.re, (u_m m₀ (ψ n) i w).2.re) - w.re • V₀ i) := by
      rw [← hdet_V]; unfold det2; simp; ring
    rw [hsub_det]
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
    have hre_le_2c : norm2 (((u_m m₀ (ψ n) i w).1.re, (u_m m₀ (ψ n) i w).2.re) - w.re • V₀ i) ≤
        norm2C (u_m m₀ (ψ n) i w - w • ofReal2 (V₀ i)) := by
      unfold norm2 normSq2 norm2C
      refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
      · have h1 : (u_m m₀ (ψ n) i w).1.re - w.re * (V₀ i).1 = (u_m m₀ (ψ n) i w - w • ofReal2 (V₀ i)).1.re := by
          rw [hw_eq]; simp [ofReal2]
        rw [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, h1, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      · have h2 : (u_m m₀ (ψ n) i w).2.re - w.re * (V₀ i).2 = (u_m m₀ (ψ n) i w - w • ofReal2 (V₀ i)).2.re := by
          rw [hw_eq]; simp [ofReal2]
        rw [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, h2, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    refine (abs_det2_le_mul_norm2 _ _).trans (mul_le_mul_of_nonneg_left (hre_le_2c.trans ((hbd_r w hw_ball).2.trans ?_)) (Real.sqrt_nonneg _))
    set mk := EA.H (ψ n) (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd k_r)
    have hpow1 : (2 + mk) ^ (EA.C_tr + 2 * EA.C_adj) ≤ (2 + m_hi) ^ (EA.C_tr + 2 * EA.C_adj) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hP1_nn
    have hpow2 : (2 + mk) ^ A_maj ≤ (2 + m_hi) ^ A_maj :=
      Real.rpow_le_rpow (by linarith) (by linarith) hAmaj_pos.le
    have hexp0 : Real.exp (EA.H (ψ n) i - mk) ≤ Real.exp (EA.h_lim j + 1 - m_lo) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp1 : Real.exp (-mk - 19 * EA.κ * mk) ≤ Real.exp (-m_lo - 19 * EA.κ * m_lo) :=
      Real.exp_le_exp.mpr (by nlinarith [EA.hκ])
    have hexp2 : Real.exp (-mk - 24 * EA.κ * mk) ≤ Real.exp (-m_lo - 24 * EA.κ * m_lo) :=
      Real.exp_le_exp.mpr (by nlinarith [EA.hκ])
    have hfac1 : 0 ≤ EA.C_tr * Real.exp 4 := by have := EA.hCtr1; positivity
    have hA := mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hfac1) hexp0 (Real.exp_pos _).le (mul_nonneg hfac1 (Real.rpow_nonneg (by linarith) _))
    have hB1 := mul_le_mul hw_le hexp1 (Real.exp_pos _).le hR.le
    have hB2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity : (0 : ℝ) ≤ 4 * A_maj)) hexp2 (Real.exp_pos _).le (by have : 0 ≤ (2 + m_hi) ^ A_maj := Real.rpow_nonneg (by linarith) _; positivity)) hw_le (norm_nonneg w) (by have : 0 ≤ (2 + m_hi) ^ A_maj := Real.rpow_nonneg (by linarith) _; positivity)
    exact mul_le_mul hA (add_le_add hB1 hB2) (add_nonneg (mul_nonneg (norm_nonneg w) (Real.exp_pos _).le) (by have : 0 ≤ (2 + mk) ^ A_maj := Real.rpow_nonneg (by linarith) _; positivity)) (mul_nonneg (mul_nonneg hfac1 (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le)
  exact le_of_tendsto_of_tendsto hdet_lhs_lim hrhs_lim h2_ev

/-- **Subsequential canonical limit identification (`R22` L101–107):** every entire subsequential
limit `u_lim` of a diagonalized exterior sequence `u_ext` matching cutoff-glued families `u_m`
equals the canonical displacement curve `C_canon.Γ` on `ℝ`. -/
theorem exterior_subseq_limit_is_canonical {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {M_seq R_seq : ℕ → ℝ} (hR_pos : ∀ m, 0 < R_seq m) (hR_top : Tendsto R_seq atTop atTop)
    (hM_half : ∀ m, (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose ≤ M_seq m)
    {u_m : ℕ → ℕ → ℤ → ℂ → ℂ × ℂ} {K_m : ℕ → ℕ}
    (hu_m_ev : ∀ m : ℕ, ∀ᶠ n in atTop,
      K_m m < EA.armLen n ∧
      (∀ j ≤ EA.armLen n,
        let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
        DifferentiableOn ℂ (u_m m n i) (ball (0 : ℂ) (R_seq m)) ∧
        u_m m n i 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R_seq m → (u_m m n i x).1.im = 0 ∧ (u_m m n i x).2.im = 0)) ∧
      (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) (R_seq m),
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j))
            (u_m m n (inwardDate (EA.S.o_ext n) true j) w) =
            u_m m n (inwardDate (EA.S.o_ext n) true (j + 1)) w
        else
          u_m m n (inwardDate (EA.S.o_ext n) false j) w =
            centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
              (u_m m n (inwardDate (EA.S.o_ext n) false (j + 1)) w)) ∧
      (∀ j ≤ EA.armLen n,
        let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
        let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
        deriv (u_m m n i) 0 =
          ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
            J_peak (EA.v_J n) (EA.d_J n) i)) ∧
      (∀ j : ℕ, K_m m < j → j ≤ EA.armLen n →
        ∃ m_r : ℝ, M_seq m < m_r ∧
          (∃ k_r, j ≤ k_r ∧ k_r ≤ EA.armLen n ∧
            m_r = EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_r)) ∧
          m_r - 2 - EA.C_adj * Real.log (2 + m_r) ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ∧
          let A_maj : ℝ := max (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr + 1
          let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
          let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
          let V₀ := centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n) J_peak (EA.v_J n) (EA.d_J n)
          ∀ w ∈ ball (0 : ℂ) (R_seq m),
            norm2C (u_m m n i w) ≤
              2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) *
                Real.exp (EA.H n i - 2 * m_r) * ‖w‖ ∧
            norm2C (u_m m n i w - w • ofReal2 (V₀ i)) ≤
              EA.C_tr * Real.exp 4 * (2 + m_r) ^ (EA.C_tr + 2 * EA.C_adj) *
                Real.exp (EA.H n i - m_r) *
                (‖w‖ * Real.exp (-m_r - 19 * EA.κ * m_r) +
                  4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * EA.κ * m_r) * ‖w‖)))
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ}
    (hagree_m : ∀ m₀ : ℕ, ∀ᶠ n in atTop, ∀ j ≤ EA.armLen n, ∀ w ∈ ball (0 : ℂ) (R_seq m₀),
      u_ext n j w = u_m m₀ n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w)
    {ψ : ℕ → ℕ} {u_lim : ℕ → ℂ → ℂ × ℂ} (hψ : StrictMono ψ)
    (hdiff_lim : ∀ j, Differentiable ℂ (u_lim j))
    (hunif_lim : ∀ (j : ℕ) (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun n => u_ext (ψ n) j) (u_lim j) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (u_ext (ψ n) j)) (deriv (u_lim j)) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (u_ext (ψ n) j))) (deriv (deriv (u_lim j))) atTop
        (closedBall (0 : ℂ) R)) :
    ∀ j : ℕ, ∀ t : ℝ,
      u_lim j (t : ℂ) = ofReal2 (matApp (inwardFrame EA.S.s₀ EA.S.inwardFwd)
        (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j
          (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)))) := by
  have hu_real : ∀ j (t : ℝ), (u_lim j (t : ℂ)).1.im = 0 ∧ (u_lim j (t : ℂ)).2.im = 0 := fun j t => by
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_top.eventually (eventually_gt_atTop (|t| + 1)))
    have hconv := (hunif_lim j (|t| + 1) (by positivity)).1.tendsto_at
      (show (t : ℂ) ∈ closedBall (0 : ℂ) (|t| + 1) by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hev_re : ∀ᶠ n in atTop, (u_ext (ψ n) j (t : ℂ)).1.im = 0 ∧ (u_ext (ψ n) j (t : ℂ)).2.im = 0 := by
      filter_upwards [hψ.tendsto_atTop.eventually (hagree_m m₀), hψ.tendsto_atTop.eventually (hu_m_ev m₀),
        hψ.tendsto_atTop.eventually (EA.harmLen_top.eventually (eventually_ge_atTop j))] with n hag hprop hjarm
      have ht_in : (t : ℂ) ∈ ball (0 : ℂ) (R_seq m₀) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [hm₀ m₀ le_rfl]
      rw [hag j hjarm (t : ℂ) ht_in]; exact (hprop.2.1 j hjarm).2.2 t (by linarith [hm₀ m₀ le_rfl])
    have h1 : Tendsto (fun n => (u_ext (ψ n) j (t : ℂ)).1.im) atTop (𝓝 (u_lim j (t : ℂ)).1.im) :=
      (Complex.continuous_im.comp continuous_fst).continuousAt.tendsto.comp hconv
    have h2 : Tendsto (fun n => (u_ext (ψ n) j (t : ℂ)).2.im) atTop (𝓝 (u_lim j (t : ℂ)).2.im) :=
      (Complex.continuous_im.comp continuous_snd).continuousAt.tendsto.comp hconv
    exact ⟨tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hev_re.mono fun _ h => h.1.symm)),
      tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hev_re.mono fun _ h => h.2.symm))⟩
  have hu_zero : u_lim 0 0 = (0, 0) := by
    have hconv := (hunif_lim 0 1 one_pos).1.tendsto_at (mem_closedBall_self zero_le_one)
    have hev0 : ∀ᶠ n in atTop, u_ext (ψ n) 0 0 = (0, 0) := by
      filter_upwards [hψ.tendsto_atTop.eventually (hagree_m 0), hψ.tendsto_atTop.eventually (hu_m_ev 0)] with n hag hprop
      rw [hag 0 (Nat.zero_le _) 0 (mem_ball_self (hR_pos 0))]; exact (hprop.2.1 0 (Nat.zero_le _)).2.1
    exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  have hu_rec : ∀ j (t : ℝ), u_lim j (t : ℂ) = outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀
      EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j (u_lim (j + 1) (t : ℂ)) :=
    subseq_limit_recurrence EA hR_top (fun m => (hu_m_ev m).mono fun _ h => h.2.2.1) hagree_m hψ
      (fun j R hR => (hunif_lim j R hR).1)
  let A_maj : ℝ := max (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr + 1
  have hAmaj_pos : 0 < A_maj := by linarith [EA.hCtr1, le_max_right (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr]
  have hP_nn : 0 ≤ A_maj + EA.C_tr + 2 * EA.C_adj := by have := EA.hCtr1; have := EA.hCadj1; positivity
  set ε := min (EA.χ / 4) (EA.κ * EA.χ / (4 + 19 * EA.κ))
  have hε_pos : 0 < ε := lt_min (by linarith [EA.hχ]) (div_pos (mul_pos EA.hκ EA.hχ) (by linarith [EA.hκ]))
  have hε_chi4 : ε ≤ EA.χ / 4 := min_le_left _ _
  have hε_kappa : (4 + 19 * EA.κ) * ε ≤ EA.κ * EA.χ := by
    have := (le_div_iff₀ (by linarith [EA.hκ] : 0 < 4 + 19 * EA.κ)).mp (min_le_right (EA.χ / 4) (EA.κ * EA.χ / (4 + 19 * EA.κ)))
    linarith
  have hdeep := fun R hR => subseq_limit_deep_bounds EA hR_top hM_half
    (fun m => (hu_m_ev m).mono fun _ h => h.2.2.2.2) hagree_m hψ (fun j R hR => (hunif_lim j R hR).1)
    hε_pos hε_chi4 R hR
  -- Exponential decay `hu_decay`
  have hu_decay : ∃ c₁ > 0, ∀ R : ℝ, 0 < R → ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ j : ℕ,
      ∀ w ∈ closedBall (0 : ℂ) R, norm2C (u_lim j w) ≤ C_R * Real.exp (-c₁ * (j : ℝ)) := by
    refine ⟨EA.χ / 8, by linarith [EA.hχ], fun R hR => ?_⟩
    obtain ⟨j₁, hj₁⟩ := hdeep R hR
    set P_d := A_maj + EA.C_tr + 2 * EA.C_adj
    obtain ⟨C_dec, hCdec_pos, hCdec⟩ := exists_poly_exp_bound (P := P_d) (c := EA.χ / 8) hP_nn (by linarith [EA.hχ])
    let s : ℝ := max (2 * (EA.χ + ε)) 2
    have hKs : ∀ j : ℕ, (2 + 2 * ((EA.χ + ε) * (j : ℝ) + 1)) ^ P_d ≤ s ^ P_d * (2 + (j : ℝ)) ^ P_d := fun j => by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith [EA.hχ, hε_pos]) (by
        have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        have h1 : 2 * (EA.χ + ε) ≤ s := le_max_left _ _; have h2 : 2 ≤ s := le_max_right _ _; nlinarith) hP_nn
    let C_tail : ℝ := 2 * A_maj * EA.C_tr * Real.exp 7 * s ^ P_d * C_dec * R
    have htail_bd : ∀ j ≥ j₁, ∀ w ∈ closedBall (0 : ℂ) R,
        norm2C (u_lim j w) ≤ C_tail * Real.exp (-(EA.χ / 8) * (j : ℝ)) := fun j hj w hw => by
      obtain ⟨_, hhl, hbd, _⟩ := hj₁ j hj w hw
      have hexp_s : Real.exp (EA.h_lim j + 1 - 2 * ((EA.χ - ε) * (j : ℝ) - 1)) ≤
          Real.exp 3 * Real.exp (-(EA.χ / 8) * (j : ℝ)) * Real.exp (-(EA.χ / 8) * (j : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith [hε_chi4])
      refine hbd.trans ?_
      have hfac : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 4 := by have := EA.hCtr1; positivity
      have hstep1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hKs j) hfac) hexp_s (Real.exp_pos _).le (by positivity)) hR.le
      refine hstep1.trans ?_
      have hfac2 : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 7 * s ^ P_d := by have := EA.hCtr1; positivity
      have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCdec (j : ℝ) (Nat.cast_nonneg j)) hfac2) hR.le) (Real.exp_pos (-(EA.χ / 8) * (j : ℝ))).le
      have he43 : Real.exp 4 * Real.exp 3 = Real.exp 7 := by rw [← Real.exp_add]; norm_num
      dsimp only [C_tail] at hstep2 ⊢
      calc _ = 2 * A_maj * EA.C_tr * (Real.exp 4 * Real.exp 3) * s ^ P_d *
            ((2 + (j : ℝ)) ^ P_d * Real.exp (-(EA.χ / 8) * (j : ℝ))) * R * Real.exp (-(EA.χ / 8) * (j : ℝ)) := by ring
        _ = 2 * A_maj * EA.C_tr * Real.exp 7 * s ^ P_d *
            ((2 + (j : ℝ)) ^ P_d * Real.exp (-(EA.χ / 8) * (j : ℝ))) * R * Real.exp (-(EA.χ / 8) * (j : ℝ)) := by rw [he43]
        _ ≤ _ := hstep2
    have hfin : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ closedBall (0 : ℂ) R,
        norm2C (u_lim j w) ≤ B * Real.exp (-(EA.χ / 8) * (j : ℝ)) := fun j => by
      have hcont : ContinuousOn (fun w => norm2C (u_lim j w)) (closedBall (0 : ℂ) R) :=
        (((continuous_norm.comp continuous_fst).pow 2 |>.add
          ((continuous_norm.comp continuous_snd).pow 2)).sqrt).comp (hdiff_lim j).continuous |>.continuousOn
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
      refine ⟨max B 0 * Real.exp ((EA.χ / 8) * (j : ℝ)), by positivity, fun w hw => ?_⟩
      have h1 := hB w hw
      have hnn : 0 ≤ norm2C (u_lim j w) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h1
      calc norm2C (u_lim j w) ≤ max B 0 := h1.trans (le_max_left _ _)
        _ = max B 0 * Real.exp ((EA.χ / 8) * (j : ℝ)) * Real.exp (-(EA.χ / 8) * (j : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; simp
    let C_fin : ℝ := (Finset.range j₁).sum fun j => (hfin j).choose
    refine ⟨max C_tail C_fin, le_trans (by have := EA.hCtr1; positivity) (le_max_left _ _), fun j w hw => ?_⟩
    by_cases hj : j₁ ≤ j
    · exact (htail_bd j hj w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hle : (hfin j).choose ≤ C_fin := Finset.single_le_sum (fun i _ => (hfin i).choose_spec.1) (Finset.mem_range.mpr (by omega))
      exact ((hfin j).choose_spec.2 w hw).trans (mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (Real.exp_pos _).le)
  -- Asymptotic bracket normalization `hu_norm`
  have hu_norm : ∀ t : ℝ,
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      Tendsto (fun j : ℕ =>
        det2 (matApp B_in (matApp (scheduleLiftDerivIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift) EA.E_ang))
          ((u_lim j (t : ℂ)).1.re, (u_lim j (t : ℂ)).2.re)) atTop (𝓝 t) := by
    intro t
    set R := |t| + 1; have hR : 0 < R := by positivity
    obtain ⟨j₁, hj₁⟩ := hdeep R hR
    obtain ⟨C_E, hCE_pos, hCE⟩ := EA.hE_norm_lim
    set P_n := A_maj + EA.C_tr + 2 * EA.C_adj
    let s : ℝ := max (2 * (EA.χ + ε)) 2
    obtain ⟨C_p, hCp_pos, hCp⟩ := exists_poly_exp_bound (P := P_n) (c := 9 * EA.κ * EA.χ) hP_nn (by have := EA.hκ; have := EA.hχ; positivity)
    have hKs : ∀ j : ℕ, (2 + 2 * ((EA.χ + ε) * (j : ℝ) + 1)) ^ P_n ≤ s ^ P_n * (2 + (j : ℝ)) ^ P_n := fun j => by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith [EA.hχ, hε_pos]) (by
        have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        have h1 : 2 * (EA.χ + ε) ≤ s := le_max_left _ _; have h2 : 2 ≤ s := le_max_right _ _; nlinarith) hP_nn
    have hdom_zero : Tendsto (fun j : ℕ =>
        C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R * Real.exp (3 + 19 * EA.κ) * s ^ P_n * C_p *
          Real.exp (-(9 * EA.κ * EA.χ) * (j : ℝ))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun j : ℕ => Real.exp (-(9 * EA.κ * EA.χ) * (j : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by have := EA.hκ; have := EA.hχ; nlinarith) tendsto_natCast_atTop_atTop)
      simpa using hexp0.const_mul (C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R * Real.exp (3 + 19 * EA.κ) * s ^ P_n * C_p)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hdom_zero
    filter_upwards [eventually_ge_atTop j₁] with j hj
    have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    obtain ⟨hm_lo_pos, hhl, _, hbd_fn⟩ := hj₁ j hj (t : ℂ) ht_cb
    have hbd := hbd_fn (Complex.ofReal_im t); simp only [Complex.ofReal_re] at hbd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; refine hbd.trans ?_
    set m_lo := (EA.χ - ε) * (j : ℝ) - 1; set m_hi := 2 * ((EA.χ + ε) * (j : ℝ) + 1)
    have hexp24 : Real.exp (-m_lo - 24 * EA.κ * m_lo) ≤ Real.exp (-m_lo - 19 * EA.κ * m_lo) :=
      Real.exp_le_exp.mpr (by have := EA.hκ; nlinarith)
    have h1le_hi : (1 : ℝ) ≤ (2 + m_hi) ^ A_maj :=
      Real.one_le_rpow (by have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; dsimp [m_hi]; nlinarith [EA.hχ]) hAmaj_pos.le
    have hsum_le : R * Real.exp (-m_lo - 19 * EA.κ * m_lo) +
          4 * A_maj * (2 + m_hi) ^ A_maj * Real.exp (-m_lo - 24 * EA.κ * m_lo) * R ≤
        (1 + 4 * A_maj) * (2 + m_hi) ^ A_maj * R * Real.exp (-m_lo - 19 * EA.κ * m_lo) := by
      have h1 := mul_le_mul_of_nonneg_right h1le_hi (by positivity : 0 ≤ R * Real.exp (-m_lo - 19 * EA.κ * m_lo))
      have h2 := mul_le_mul_of_nonneg_left hexp24 (by positivity : 0 ≤ 4 * A_maj * (2 + m_hi) ^ A_maj * R)
      linarith
    have hexp_comb : Real.exp (EA.h_lim j) * Real.exp (EA.h_lim j + 1 - m_lo) * Real.exp (-m_lo - 19 * EA.κ * m_lo) ≤
        Real.exp (3 + 19 * EA.κ) * Real.exp (-(9 * EA.κ * EA.χ) * (j : ℝ)) * Real.exp (-(9 * EA.κ * EA.χ) * (j : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul_e := mul_le_mul_of_nonneg_right hε_kappa (Nat.cast_nonneg j)
      dsimp only [m_lo]; linarith [hhl]
    have hpoly_j := hCp (j : ℝ) (Nat.cast_nonneg j)
    have hfac_mid : 0 ≤ EA.C_tr * Real.exp 4 * (2 + m_hi) ^ (EA.C_tr + 2 * EA.C_adj) *
        Real.exp (EA.h_lim j + 1 - m_lo) := by
      have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have h2m : 0 ≤ 2 + m_hi := by dsimp [m_hi]; nlinarith [EA.hχ, hε_pos]
      have := EA.hCtr1; positivity
    have hsum_nn : 0 ≤ R * Real.exp (-m_lo - 19 * EA.κ * m_lo) +
        4 * A_maj * (2 + m_hi) ^ A_maj * Real.exp (-m_lo - 24 * EA.κ * m_lo) * R := by
      have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have h2m : 0 ≤ 2 + m_hi := by dsimp [m_hi]; nlinarith [EA.hχ, hε_pos]
      positivity
    have hstep1 := mul_le_mul (hCE j) (mul_le_mul_of_nonneg_left hsum_le hfac_mid)
      (mul_nonneg hfac_mid hsum_nn) (by positivity)
    refine hstep1.trans ?_
    have hpow_comb : (2 + m_hi) ^ A_maj * (2 + m_hi) ^ (EA.C_tr + 2 * EA.C_adj) = (2 + m_hi) ^ P_n := by
      rw [← Real.rpow_add (by have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; dsimp [m_hi]; nlinarith [EA.hχ]), ← add_assoc]
    have hfac_n : 0 ≤ C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R := by have := EA.hCtr1; positivity
    have hmain_b : C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R * (2 + m_hi) ^ P_n *
          (Real.exp (EA.h_lim j) * Real.exp (EA.h_lim j + 1 - m_lo) * Real.exp (-m_lo - 19 * EA.κ * m_lo)) ≤
        C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R * Real.exp (3 + 19 * EA.κ) * s ^ P_n * C_p *
          Real.exp (-(9 * EA.κ * EA.χ) * (j : ℝ)) := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left (hKs j) hfac_n) hexp_comb (by positivity) (by positivity)
      refine ha.trans ?_
      have hfac3 : 0 ≤ C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R * Real.exp (3 + 19 * EA.κ) * s ^ P_n := by
        have := EA.hCtr1; positivity
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_j hfac3) (Real.exp_pos (-(9 * EA.κ * EA.χ) * (j : ℝ))).le
      linarith
    calc _ = C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R *
          ((2 + m_hi) ^ A_maj * (2 + m_hi) ^ (EA.C_tr + 2 * EA.C_adj)) *
          (Real.exp (EA.h_lim j) * Real.exp (EA.h_lim j + 1 - m_lo) * Real.exp (-m_lo - 19 * EA.κ * m_lo)) := by ring
      _ = C_E * EA.C_tr * Real.exp 4 * (1 + 4 * A_maj) * R * (2 + m_hi) ^ P_n *
          (Real.exp (EA.h_lim j) * Real.exp (EA.h_lim j + 1 - m_lo) * Real.exp (-m_lo - 19 * EA.κ * m_lo)) := by rw [hpow_comb]
      _ ≤ _ := hmain_b
  -- Initial bracket `hu_vel0`
  have hu_vel0 : det2 (matApp (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.E_ang)
      ((deriv (u_lim 0) 0).1.re, (deriv (u_lim 0) 0).2.re) = 1 := by
    have hd_lim := (hunif_lim 0 1 one_pos).2.1.tendsto_at (mem_closedBall_self zero_le_one)
    have hre_lim : Tendsto (fun n => ((deriv (u_ext (ψ n) 0) 0).1.re, (deriv (u_ext (ψ n) 0) 0).2.re))
        atTop (𝓝 ((deriv (u_lim 0) 0).1.re, (deriv (u_lim 0) 0).2.re)) :=
      ((Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd)).continuousAt.tendsto.comp hd_lim
    have hdet_cont : Continuous fun v : ℝ × ℝ => det2 (matApp (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.E_ang) v :=
      (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
    have h1 := (hdet_cont.tendsto _).comp hre_lim
    have hev : ∀ᶠ n in atTop, ((deriv (u_ext (ψ n) 0) 0).1.re, (deriv (u_ext (ψ n) 0) 0).2.re) =
        centralVel (F.sec (EA.S.ks (ψ n))).returnDeriv (EA.S.orb (ψ n)) (EA.H (ψ n))
          (inwardDate (EA.S.o_ext (ψ n)) EA.S.inwardFwd (EA.armLen (ψ n))) (EA.v_J (ψ n)) (EA.d_J (ψ n))
          (EA.S.o_ext (ψ n)) := by
      filter_upwards [hψ.tendsto_atTop.eventually (hagree_m 0), hψ.tendsto_atTop.eventually (hu_m_ev 0)] with n hag hprop
      have heq_nhds : u_ext (ψ n) 0 =ᶠ[𝓝 (0 : ℂ)] u_m 0 (ψ n) (EA.S.o_ext (ψ n)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hR_pos 0))) fun w hw => by
          simpa [inwardDate] using hag 0 (Nat.zero_le _) w hw
      rw [heq_nhds.deriv_eq]
      have hdv := hprop.2.2.2.1 0 (Nat.zero_le _)
      simp only [inwardDate_zero] at hdv; rw [hdv]; simp [ofReal2]
    exact tendsto_nhds_unique h1 ((EA.hdet_V0.comp hψ.tendsto_atTop).congr' (hev.mono fun _ h => by simp [h]))
  exact exterior_limit_is_canonical EA.S.hs₀ EA.hK EA.hreg EA.hbr EA.C_canon EA.huniq_canon
    hdiff_lim hu_real hu_zero hu_rec hu_decay hu_norm hu_vel0

end

end SmallParameterStandardMap.R22.Step2b2
