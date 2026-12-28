module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b2b1_ExteriorSubseqCanon

@[expose] public section

/-!
# R22 Step 2b2b2b2: Diagonalization & Full-Sequence Exterior Convergence (`R22` L99–107)

Diagonalizes `glued_cutoff_arm` (`Step2b2b2a2`) across growing cutoffs `M_m` using
`eqOn_ball_of_arm_recurrence` (`Step2b2b2b1a`), invokes `exterior_subseq_limit_is_canonical`
(`Step2b2b2b1`) and `full_seq_unif_of_unique_subseq` (`Step2b2b2a`), and exports full-sequence
uniform convergence of `u_ext`, `deriv u_ext`, `deriv (deriv u_ext)` on every `closedBall 0 R`,
uniform positive velocity lower bounds on `complexBox R r_box`, and exact arm recurrence.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- **Full-sequence exterior convergence (`R22` L99–107):** constructs a single cutoff-independent
sequence `u_ext : ℕ → ℕ → ℂ → ℂ × ℂ` and entire canonical limit `u_canon : ℕ → ℂ → ℂ × ℂ`
matching `C_canon.Γ` on `ℝ`, with full-sequence uniform convergence of `u_ext`, `deriv u_ext`,
`deriv (deriv u_ext)` on every `closedBall 0 R`, uniform positive velocity lower bounds on
`complexBox R r_box`, and exact `centeredSectionLiftStep` arm recurrence on every `ball 0 R`. -/
theorem exterior_curve_full_convergence {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F) :
    ∃ (u_ext : ℕ → ℕ → ℂ → ℂ × ℂ) (u_canon : ℕ → ℂ → ℂ × ℂ),
      (∀ j : ℕ, Differentiable ℂ (u_canon j)) ∧
      (∀ j : ℕ, ∀ t : ℝ,
        let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
        let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
        u_canon j (t : ℂ) =
          ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift))) ∧
      (∀ (j : ℕ) (R : ℝ), 0 < R →
        TendstoUniformlyOn (fun n => u_ext n j) (u_canon j) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (u_ext n j)) (deriv (u_canon j)) atTop (closedBall (0 : ℂ) R) ∧
        TendstoUniformlyOn (fun n => deriv (deriv (u_ext n j))) (deriv (deriv (u_canon j))) atTop
          (closedBall (0 : ℂ) R)) ∧
      (∀ R : ℝ, 0 < R → ∃ c_vel r_box : ℝ, 0 < c_vel ∧ 0 < r_box ∧ r_box ≤ 1 / 2 ∧
        (∀ w ∈ complexBox R r_box, c_vel ≤ norm2C (deriv (u_canon 0) w)) ∧
        (∀ᶠ n in atTop, ∀ w ∈ complexBox R r_box, c_vel ≤ norm2C (deriv (u_ext n 0) w))) ∧
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
        (∀ t ∈ ball (0 : ℂ) R,
          let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
          u_ext n (EA.armLen n) t =
            t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
              J_peak (EA.v_J n) (EA.d_J n) J_peak)) ∧
        (∀ j ≤ EA.armLen n,
          DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R) ∧
          u_ext n j 0 = (0, 0) ∧
          (∀ x : ℝ, |x| < R → (u_ext n j x).1.im = 0 ∧ (u_ext n j x).2.im = 0)) ∧
        (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R,
          if EA.S.inwardFwd then
            centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (u_ext n j w) =
              u_ext n (j + 1) w
          else
            u_ext n j w = centeredSectionLiftStep F (EA.S.ks n)
              (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1))) (u_ext n (j + 1) w))) := by
  set M_half := (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose
  have hMhalf_spec := (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose_spec
  let M_seq : ℕ → ℝ := fun m => max EA.M_arm_cut M_half + (m : ℝ)
  let R_seq : ℕ → ℝ := fun m => Real.exp (3 * EA.κ * M_seq m)
  have hR_pos : ∀ m, 0 < R_seq m := fun m => Real.exp_pos _
  have hR_le : ∀ m, R_seq m ≤ Real.exp (4 * EA.κ * M_seq m) := fun m =>
    Real.exp_le_exp.mpr (by
      have hm_pos : 0 < M_seq m := by dsimp [M_seq]; linarith [hMhalf_spec.1, le_max_right EA.M_arm_cut M_half]
      nlinarith [EA.hκ])
  have hR_mono : Monotone R_seq := fun a b hab =>
    Real.exp_le_exp.mpr (by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      dsimp [M_seq]; nlinarith [EA.hκ])
  have hR_top : Tendsto R_seq atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by linarith [EA.hκ] : 0 < 3 * EA.κ)
      (tendsto_atTop_add_const_left atTop (max EA.M_arm_cut M_half) tendsto_natCast_atTop_atTop))
  have hglued : ∀ m : ℕ, _ := fun m =>
    glued_cutoff_arm hC EA (M_cut := M_seq m) (R_t := R_seq m)
      (by dsimp [M_seq]; linarith [le_max_left EA.M_arm_cut M_half])
      (by dsimp [M_seq]; linarith [le_max_right EA.M_arm_cut M_half])
      (hR_pos m) (hR_le m)
  let u_m : ℕ → ℕ → ℤ → ℂ → ℂ × ℂ := fun m => (hglued m).choose
  let K_m : ℕ → ℕ := fun m => (hglued m).choose_spec.choose
  have hu_m_spec : ∀ m : ℕ, _ := fun m => (hglued m).choose_spec.choose_spec
  have hks_nhds : Tendsto EA.S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ EA.S.hks_lim (Eventually.of_forall EA.S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hex_N : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (K_m m < EA.armLen n ∧
       (∀ t ∈ ball (0 : ℂ) (R_seq m),
         let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
         u_m m n J_peak t =
           t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
             J_peak (EA.v_J n) (EA.d_J n) J_peak)) ∧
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
               (u_m m n (inwardDate (EA.S.o_ext n) false (j + 1)) w))) := fun m => by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_m_spec m).1
    exact ⟨N, fun n hn => let h := hN n hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  let N_th : ℕ → ℕ := Nat.rec (hex_N 0).choose fun m prev => max (prev + 1) (hex_N (m + 1)).choose
  have hN_smono : StrictMono N_th := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ m, (hex_N m).choose ≤ N_th m := fun m => by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let S_of : ℕ → Finset ℕ := fun n =>
    @Finset.filter ℕ (fun m => N_th m ≤ n) (fun m => Nat.decLe (N_th m) n) (Finset.range (n + 1))
  let m_of : ℕ → ℕ := fun n => if h : (S_of n).Nonempty then (S_of n).max' h else 0
  have hm_of_ge : ∀ m₀ n, N_th m₀ ≤ n → m₀ ≤ m_of n ∧ N_th (m_of n) ≤ n := by
    intro m₀ n hn
    have hle : m₀ ≤ N_th m₀ := hN_smono.id_le m₀
    have hmem : m₀ ∈ S_of n := by
      simp only [S_of, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hn⟩
    have hne : (S_of n).Nonempty := ⟨m₀, hmem⟩
    have hm_eq : m_of n = (S_of n).max' hne := by simp only [m_of, hne, ↓reduceDIte]
    rw [hm_eq]
    have hmax_mem := Finset.max'_mem (S_of n) hne
    simp only [S_of, Finset.mem_filter, Finset.mem_range] at hmax_mem
    exact ⟨Finset.le_max' _ m₀ hmem, hmax_mem.2⟩
  let u_ext : ℕ → ℕ → ℂ → ℂ × ℂ := fun n j w =>
    u_m (m_of n) n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w
  have hagree_m : ∀ m₀ : ℕ, ∀ᶠ n in atTop, ∀ j ≤ EA.armLen n, ∀ w ∈ ball (0 : ℂ) (R_seq m₀),
      u_ext n j w = u_m m₀ n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w := by
    intro m₀
    filter_upwards [eventually_ge_atTop (N_th m₀), hks_nhds.eventually hgerms, EA.S.horb_good] with n hn hg hgd
    obtain ⟨hm_ge, hNm_le⟩ := hm_of_ge m₀ n hn
    have hprop_m := (hex_N (m_of n)).choose_spec n (le_trans (hN_ge _) hNm_le)
    have hprop_0 := (hex_N m₀).choose_spec n (le_trans (hN_ge _) hn)
    have hRsub : ball (0 : ℂ) (R_seq m₀) ⊆ ball (0 : ℂ) (R_seq (m_of n)) := ball_subset_ball (hR_mono hm_ge)
    exact eqOn_ball_of_arm_recurrence F (hR_pos m₀)
      (fun j _ => by
        set t := if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) true j else inwardDate (EA.S.o_ext n) false (j + 1)
        have hgz := hg.2.2.2.2.2 (EA.S.orb n t) (hgd t)
        obtain ⟨germFwd, germInv, _, _, hg_eq, _, _, hg_inv, _, _, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
        exact centeredSectionLiftStep_inj_of_good F hgz.2.2.2.2.2.2.1
          ⟨germFwd, germInv, hg_eq, fun ζ hζ => (hg_inv ζ hζ).2.1⟩)
      (fun w hw => by
        dsimp only [u_ext]
        exact (hprop_m.2.1 w (hRsub hw)).trans (hprop_0.2.1 w hw).symm)
      (fun j hj => (hprop_m.2.2.1 j hj).1.mono hRsub)
      (fun j hj => (hprop_0.2.2.1 j hj).1)
      (fun j hj => (hprop_m.2.2.1 j hj).2.1)
      (fun j hj => (hprop_0.2.2.1 j hj).2.1)
      (fun j hj w hw => hprop_m.2.2.2 j hj w (hRsub hw))
      (fun j hj w hw => hprop_0.2.2.2 j hj w hw)
  have hloc_ext : ∀ (j : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (u_ext n j) (ball (0 : ℂ) R) ∧ ∀ w ∈ ball (0 : ℂ) R, ‖u_ext n j w‖ ≤ M := by
    intro j R hR
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_top.eventually (eventually_ge_atTop R))
    obtain ⟨B_j, hBj_nn, hBj_ev⟩ := (hu_m_spec m₀).2 j
    refine ⟨B_j, hBj_nn, ?_⟩
    filter_upwards [hagree_m m₀, eventually_ge_atTop (N_th m₀), EA.harmLen_top.eventually (eventually_ge_atTop j), hBj_ev] with
      n hag hn hjarm hBj
    have hprop_0 := (hex_N m₀).choose_spec n (le_trans (hN_ge _) hn)
    have hsub : ball (0 : ℂ) R ⊆ ball (0 : ℂ) (R_seq m₀) := ball_subset_ball (hm₀ m₀ le_rfl)
    refine ⟨((hprop_0.2.2.1 j hjarm).1.mono hsub).congr fun w hw => hag j hjarm w (hsub hw),
      fun w hw => by rw [hag j hjarm w (hsub hw)]; exact hBj w (hsub hw)⟩
  have hu_m_ev := fun m => (hu_m_spec m).1.mono fun n h =>
    And.intro h.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 h.2.2.2.2.2)))
  have hM_half_all : ∀ m, M_half ≤ M_seq m := fun m => by dsimp [M_seq]; linarith [le_max_right EA.M_arm_cut M_half]
  obtain ⟨ψ₀, u_canon, hψ₀, hcanon_diff, hunif₀⟩ := diagonal_entire_subseq_limit hloc_ext
  have hcanon_real := exterior_subseq_limit_is_canonical EA hR_pos hR_top hM_half_all hu_m_ev hagree_m hψ₀ hcanon_diff hunif₀
  have hfull := full_seq_unif_of_unique_subseq hloc_ext fun ψ u_lim hψ hdiff hunif => fun j =>
    entire_eq_of_real_eq (hdiff j) (hcanon_diff j) fun t => by
      rw [exterior_subseq_limit_is_canonical EA hR_pos hR_top hM_half_all hu_m_ev hagree_m hψ hdiff hunif j t, hcanon_real j t]
  have hcanon_d_nonz : ∀ t : ℝ, deriv (u_canon 0) (t : ℂ) ≠ (0, 0) := fun t h0 => by
    set B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
    have hdetB := inwardFrame_det_ne_zero EA.S.hs₀ EA.S.inwardFwd
    have hdC : HasDerivAt (u_canon 0) (deriv (u_canon 0) (t : ℂ)) (t : ℂ) := (hcanon_diff 0 (t : ℂ)).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => u_canon 0 (s : ℂ)) (deriv (u_canon 0) (t : ℂ)) t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
      refine hcomp.congr' (Eventually.of_forall fun h => by simp [Complex.coe_smul])
        (Eventually.of_forall fun _ => rfl) |>.trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    have hre1 : HasDerivAt (fun s : ℝ => (u_canon 0 (s : ℂ)).1.re) (deriv (u_canon 0) (t : ℂ)).1.re t := by
      simpa [Function.comp_def] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hdR)
    have hre2 : HasDerivAt (fun s : ℝ => (u_canon 0 (s : ℂ)).2.re) (deriv (u_canon 0) (t : ℂ)).2.re t := by
      simpa [Function.comp_def] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hdR)
    have hfun : (fun s : ℝ => ((u_canon 0 (s : ℂ)).1.re, (u_canon 0 (s : ℂ)).2.re)) =
        fun s : ℝ => matApp B_in (EA.C_canon.Γ 0 s -
          (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀))) := by
      funext s; rw [hcanon_real 0 s]; simp [ofReal2, scheduleLiftIter, B_in]
    have hΓ_da : HasDerivAt (EA.C_canon.Γ 0) (deriv (EA.C_canon.Γ 0) t) t :=
      (EA.C_canon.analytic 0 t (mem_univ _)).differentiableAt.hasDerivAt
    have hB_da : HasDerivAt (fun s : ℝ => matApp B_in (EA.C_canon.Γ 0 s -
          (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀))))
        (matApp B_in (deriv (EA.C_canon.Γ 0) t)) t := by
      have hsub := hΓ_da.sub_const (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀))
      have hsub1 : HasDerivAt (fun s => (EA.C_canon.Γ 0 s -
          (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀))).1)
          (deriv (EA.C_canon.Γ 0) t).1 t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsub
      have hsub2 : HasDerivAt (fun s => (EA.C_canon.Γ 0 s -
          (if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀))).2)
          (deriv (EA.C_canon.Γ 0) t).2 t :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsub
      exact ((hsub1.const_mul (B_in 0 0)).add (hsub2.const_mul (B_in 0 1))).prodMk
        ((hsub1.const_mul (B_in 1 0)).add (hsub2.const_mul (B_in 1 1)))
    have hveq : matApp B_in (deriv (EA.C_canon.Γ 0) t) = (0, 0) := by
      have h := (hre1.prodMk hre2).deriv; rw [hfun, hB_da.deriv, h0] at h; simpa using h
    have hBL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB)
    have hΓ0 : deriv (EA.C_canon.Γ 0) t = (0, 0) := by
      calc deriv (EA.C_canon.Γ 0) t = matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) (deriv (EA.C_canon.Γ 0) t) := (matApp_one _).symm
        _ = matApp (B_in⁻¹ * B_in) (deriv (EA.C_canon.Γ 0) t) := by rw [hBL]
        _ = matApp B_in⁻¹ (matApp B_in (deriv (EA.C_canon.Γ 0) t)) := matApp_mul _ _ _
        _ = (0, 0) := by rw [hveq]; simp [matApp]
    exact EA.himm t hΓ0
  refine ⟨u_ext, u_canon, hcanon_diff, hcanon_real, hfull.2, ?_, ?_⟩
  · intro R hR
    exact uniform_norm2C_lower_bound_of_nonzero_real hR
      ((hcanon_diff 0).contDiff (n := 2) |>.continuous_deriv (by norm_num)).continuousOn
      (fun t _ => hcanon_d_nonz t) (hfull.2 0 (R + 1) (by linarith)).2.1
  · intro R hR
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_top.eventually (eventually_ge_atTop R))
    filter_upwards [hagree_m m₀, eventually_ge_atTop (N_th m₀)] with n hag hn
    have hprop := (hex_N m₀).choose_spec n (le_trans (hN_ge _) hn)
    have hsub : ball (0 : ℂ) R ⊆ ball (0 : ℂ) (R_seq m₀) := ball_subset_ball (hm₀ m₀ le_rfl)
    refine ⟨fun t ht => by rw [hag (EA.armLen n) le_rfl t (hsub ht)]; exact hprop.2.1 t (hsub ht),
      fun j hj => ⟨((hprop.2.2.1 j hj).1.mono hsub).congr fun w hw => hag j hj w (hsub hw),
        by rw [hag j hj 0 (mem_ball_self (hR_pos m₀))]; exact (hprop.2.2.1 j hj).2.1,
        fun x hx => by
          have hx_in : (x : ℂ) ∈ ball (0 : ℂ) (R_seq m₀) := by
            rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_le (hm₀ m₀ le_rfl)
          rw [hag j hj (x : ℂ) hx_in]; exact (hprop.2.2.1 j hj).2.2 x (hx.trans_le (hm₀ m₀ le_rfl))⟩,
      fun j hj w hw => by
        rw [hag j hj.le w (hsub hw), hag (j + 1) hj w (hsub hw)]
        have hrec := hprop.2.2.2 j hj w (hsub hw)
        cases hfwd : EA.S.inwardFwd <;> simp only [hfwd, Bool.false_eq_true, ↓reduceIte] at hrec ⊢ <;> exact hrec⟩

end

end SmallParameterStandardMap.R22.Step2b2
