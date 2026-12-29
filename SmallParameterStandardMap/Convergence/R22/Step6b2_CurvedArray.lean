module

public import SmallParameterStandardMap.Convergence.R22.Step6b1_GridInputs
public import SmallParameterStandardMap.Convergence.R22.Step5b_CurvedArrayTransverse

@[expose] public section

/-!
# R22 Step 6b2. The curved array on the finite square

We build the scalar data of Step 5 from the common anchor estimates and pass the
entry and column comparisons to the simultaneous polynomial subtraction theorem.
The reference amplitude is controlled by the row scalar jet and its limiting value.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω} {i j : ℕ}
  {D_exc : Set ℝ}

private def arcErr (x : ℝ) : ℝ := 2 * Real.exp (-(4 / 1000 : ℝ) * x)

private def diskR (c x : ℝ) : ℝ := Real.exp (c * x) / 2

private lemma diskR_top {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => diskR c (x n)) atTop atTop :=
  (Real.tendsto_exp_atTop.comp (hx.const_mul_atTop hc)).atTop_div_const (by norm_num : (0 : ℝ) < 2)

private lemma diskR_sub (c x : ℝ) :
    closedBall (0 : ℂ) (diskR c x) ⊆ ball (0 : ℂ) (Real.exp (c * x)) :=
  closedBall_subset_ball (half_lt_self (Real.exp_pos _))

private lemma grid_growth {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {c : ℝ} {d : ℕ} (h : 2 < (d + 1 : ℝ) * c) :
    Tendsto (fun n => max 1 (Real.exp (2 * x n)) / (diskR c (x n)) ^ (d + 1))
      atTop (𝓝 0) := by
  have h₀ := Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (sub_neg.mpr h))
  have h₁ := h₀.mul_const ((2 : ℝ) ^ (d + 1))
  rw [zero_mul] at h₁
  refine h₁.congr' ?_
  filter_upwards [hx.eventually_ge_atTop 0] with n hn
  simp only [Function.comp_apply, diskR, max_eq_right (Real.one_le_exp (by positivity : 0 ≤ 2 * x n)),
    div_pow, div_div_eq_mul_div, ← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (2 - (d + 1 : ℝ) * c) * x n = 2 * x n - (d + 1 : ℝ) * (c * x n) by ring,
    Real.exp_sub, div_mul_eq_mul_div]

private structure ArcEstimates (x c : ℝ) (Y : ℂ → ℂ × ℂ) (A : ℂ → ℂ)
    (side : Bool) (s t : ℝ) : Prop where
  hY : DifferentiableOn ℂ Y (ball 0 (Real.exp (c * x)))
  hA : DifferentiableOn ℂ A (ball 0 (Real.exp (c * x)))
  hYr : ∀ u : ℝ, |u| ≤ diskR c x → realPair (Y u)
  hAr : ∀ u : ℝ, |u| ≤ diskR c x → (A u).im = 0
  hAb : ∀ z ∈ closedBall (0 : ℂ) (diskR c x), ‖A z‖ ≤ 2 * max 1 (Real.exp (2 * x))
  happ : ∀ z ∈ closedBall (0 : ℂ) (diskR c x),
    ‖(Y z).1 - (if side then z else (t : ℂ))‖ ≤ arcErr x ∧
    ‖(Y z).2 - (if side then (s : ℂ) else z)‖ ≤ arcErr x

private lemma arc_estimates {side : Bool} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (A : AnchorArcData T deg M_idx ω i side) :
    ∀ᶠ n in atTop, ArcEstimates (T.x_off n ω) deg.c_disk (A.Y_arc n) (A.A_fn n) side
      (T.s_move n (i+1) 0 ω) (T.t_move n 0 (i+1) ω) := by
  filter_upwards [A.hmain_ev, A.hanchor_coord, (goodOmega_x_off_top hω).1.eventually_ge_atTop 0]
    with n hmain hcoord hx
  have hA := hmain.scalar_diff
  have hAb := hmain.scalar_bound
  have hAr := hmain.scalar_real
  have hY := hmain.arc_diff
  have hYr := hmain.arc_real
  have hlin := hmain.arc_close
  let x := T.x_off n ω
  have hlt : diskR deg.c_disk x < Real.exp (deg.c_disk * x) := half_lt_self (Real.exp_pos _)
  refine ⟨hY, hA, fun u hu => hYr u (hu.trans_lt hlt), fun u hu => hAr u (hu.trans_lt hlt),
    fun z hz => (hAb z (diskR_sub _ _ hz)).trans (by gcongr; exact le_max_right _ _), ?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ Real.exp (deg.c_disk * x) :=
    (mem_closedBall_zero_iff.mp hz).trans hlt.le
  have hb : Real.exp (-(55 / 10000 : ℝ) * x) * ‖z‖ ≤ Real.exp (-(4 / 1000 : ℝ) * x) := by
    refine (mul_le_mul_of_nonneg_left hz' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    change 0 ≤ x at hx
    nlinarith [deg.hc_lt]
  have combine {w u : ℂ} {a b : ℝ}
      (hw : ‖w - (a : ℂ) - u‖ ≤ Real.exp (-(55 / 10000 : ℝ) * x) * ‖z‖)
      (ha : ‖((a - b : ℝ) : ℂ)‖ ≤ Real.exp (-(4 / 1000 : ℝ) * x)) :
      ‖w - ((b : ℂ) + u)‖ ≤ arcErr x := by
    rw [show w - ((b : ℂ) + u) = (w - a - u) + ((a - b : ℝ) : ℂ) by push_cast; ring]
    exact (norm_add_le _ _).trans ((add_le_add (hw.trans hb) ha).trans_eq (two_mul _).symm)
  have hc := (norm_le_norm2C (ofReal2 _)).trans ((norm2C_ofReal2 _).le.trans hcoord)
  have h₁ := combine (hlin z hz).1 ((norm_fst_le _).trans hc)
  have h₂ := combine (hlin z hz).2 ((norm_snd_le _).trans hc)
  cases side <;> simpa [x] using And.intro h₁ h₂

private lemma sample_limit {f : ℕ → ℂ} {u x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, ‖f n - (u n : ℂ)‖ ≤ arcErr (x n)) :
    Tendsto (fun n => (f n).re) atTop (𝓝 a) := by
  have h₀ : Tendsto (fun n => arcErr (x n)) atTop (𝓝 0) := by
    simpa only [mul_zero, arcErr, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
      (hx.const_mul_atTop_of_neg (by norm_num : -(4 / 1000 : ℝ) < 0))).const_mul 2
  refine hu.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₀)
  filter_upwards [h] with n hn
  rw [dist_comm, Real.dist_eq]
  simpa only [Complex.sub_re, Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans hn

private lemma row_samples (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {P : AnchorArcData T deg M_idx ω i true} {Q : AnchorArcData T deg M_idx ω j false}
    {U : GridColumnData Q} (E : GridEntryData P Q U) (hj : j < M_idx) :
    ∀ᶠ n in atTop,
      let t := T.t_move n (i+1) (j+1) ω
      rePair (P.Y_arc n t) = valleyCoord T ω n (i+1) (j+1) ∧
      rePair (deriv (P.Y_arc n) t) = valleyAlpha T ω n (i+1) (j+1) • valleyV T ω n (i+1) (j+1) ∧
      |E.f_val n| ≤ 3 * Real.exp (2 * T.x_off n ω) := by
  have hlim := (E.hf_jet.add E.hHP).abs
  have htop := Real.tendsto_exp_atTop.comp ((goodOmega_x_off_top hω).1.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2))
  filter_upwards [P.hmain_ev, hlim.eventually (gt_mem_nhds (lt_add_one _)),
    htop.eventually_ge_atTop (_ + 1)] with n hn hlim' hg
  have hr := hn.radius
  have hAb := hn.scalar_bound
  have hsample := hn.sample
  obtain ⟨ht, hpos, hspeed, _⟩ := hsample (j+1) (Nat.succ_pos _) hj
  let t := T.t_move n (i+1) (j+1) ω
  have heq : P.Y_arc n t = ofReal2 (valleyCoord T ω n (i+1) (j+1)) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_le_norm2C _).trans hpos))
  refine ⟨congrArg rePair heq, hspeed, ?_⟩
  have hA := (Complex.abs_re_le_norm _).trans (hAb t (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (show |t| ≤ 4 from ht).trans_lt (hr.trans_lt (half_lt_self (Real.exp_pos _)))))
  have h1 := hlim'.le.trans hg
  change |E.f_val n - ((P.A_fn n t).re + E.H_P n) + E.H_P n| ≤ Real.exp (2 * T.x_off n ω) at h1
  rw [sub_add_eq_sub_sub, sub_add_cancel] at h1
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hA).1, (abs_le.mp h1).1],
    by linarith [(abs_le.mp hA).2, (abs_le.mp h1).2]⟩)

variable {P : ∀ i : Fin M_idx, AnchorArcData T deg M_idx ω i.val true}
  {Q : ∀ j : Fin M_idx, AnchorArcData T deg M_idx ω j.val false}
  {U : ∀ j, GridColumnData (Q j)}
  (E : ∀ i j, GridEntryData (P i) (Q j) (U j))

private lemma jet_bounds :
    ∃ B > 0, ∀ᶠ n in atTop, ∀ i j, |(E i j).H_P n| ≤ B ∧ |(E i j).H_Q n| ≤ B ∧
      |(E i j).H_P' n| ≤ B ∧ |(E i j).H_Q' n| ≤ B := by
  have hb : ∀ i j, ∃ B, ∀ᶠ n in atTop,
      max (max |(E i j).H_P n| |(E i j).H_Q n|) (max |(E i j).H_P' n| |(E i j).H_Q' n|) < B :=
    fun i j => ⟨_, ((((E i j).hHP.abs.max (E i j).hHQ.abs).max
      ((E i j).hHP'.abs.max (E i j).hHQ'.abs))).eventually (gt_mem_nhds (lt_add_one _))⟩
  choose B hb using hb
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range (fun p : Fin M_idx × Fin M_idx => B p.1 p.2)).bddAbove
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  filter_upwards [hb i j] with n hn
  have h : B i j ≤ C₀ := hC₀ (Set.mem_range_self (i, j))
  simpa only [max_le_iff, and_assoc] using hn.le.trans (h.trans (le_max_left _ 1))

private lemma reference_shift (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hM : deg.n_deg + 1 ≤ M_idx) (i j : Fin M_idx) :
    Tendsto (fun n =>
      (1 + Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (deg.n_deg + 1) × Fin (deg.n_deg + 1) =>
        |(E (Fin.castLE hM p.1) (Fin.castLE hM p.2)).f_val n|)) *
        norm2 (rePair ((Q j).Y_arc n (T.s_move n (i.val+1) (j.val+1) ω)) -
          rePair ((P i).Y_arc n (T.t_move n (i.val+1) (j.val+1) ω))) +
      |(E i j).Q_bar n - (E i j).f_val n|) atTop (𝓝 0) := by
  have h := ((E i j).hpos_shift.const_mul 4).add (E i j).hQ_shift.abs
  rw [mul_zero, abs_zero, add_zero] at h
  have hb : ∀ᶠ n in atTop, ∀ a b, |(E a b).f_val n| ≤ 3 * Real.exp (2 * T.x_off n ω) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (row_samples hω (E a b) b.isLt).mono fun _ he => he.2.2
  refine squeeze_zero' ?_ ?_ h
  · exact .of_forall fun n => add_nonneg (mul_nonneg
      (add_nonneg zero_le_one ((abs_nonneg _).trans
        (Finset.le_sup' (fun p : Fin (deg.n_deg + 1) × Fin (deg.n_deg + 1) =>
          |(E (Fin.castLE hM p.1) (Fin.castLE hM p.2)).f_val n|) (Finset.mem_univ (0, 0))))) (Real.sqrt_nonneg _)) (abs_nonneg _)
  filter_upwards [hb, row_samples hω (E i j) j.isLt, (goodOmega_x_off_top hω).1.eventually_ge_atTop 0]
    with n hn hi hx
  rw [hi.1, ← mul_assoc]
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) _
  exact (add_le_add (Real.one_le_exp (by positivity : 0 ≤ 2 * T.x_off n ω))
    (Finset.sup'_le _ _ fun _ _ => hn _ _)).trans_eq (by ring)

/-- Assemble the scalar data with the actual and corrected positions given by the two arcs. -/
private def gridScalarData (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hM : deg.n_deg + 1 ≤ M_idx) : CurvedArrayScalarData deg.n_deg M_idx M_idx := by
  have hx := (goodOmega_x_off_top hω).1
  have hR := diskR_top deg.hc_pos hx
  have he : Tendsto (fun n => arcErr (T.x_off n ω)) atTop (𝓝 0) := by
    simpa only [mul_zero, arcErr, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
      (hx.const_mul_atTop_of_neg (by norm_num : -(4 / 1000 : ℝ) < 0))).const_mul 2
  have hmem {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
      ∀ᶠ n in atTop, (u n : ℂ) ∈ closedBall (0 : ℂ) (diskR deg.c_disk (T.x_off n ω)) := by
    filter_upwards [hu.abs.eventually (gt_mem_nhds (lt_add_one _)), hR.eventually_ge_atTop (|a| + 1)]
      with n hn hr
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hn.le.trans hr
  have hs (i : Fin M_idx) (c : ℕ) (hc : c ≤ M_idx) :=
    (hω.moves (i.val+1) i.isLt c hc).1 (Nat.succ_pos _)
  have ht (j : Fin M_idx) (r : ℕ) (hr : r ≤ M_idx) :=
    (hω.moves r hr (j.val+1) j.isLt).2.1 (Nat.succ_pos _)
  have hP (i : Fin M_idx) := arc_estimates hω (P i)
  have hQ (j : Fin M_idx) := arc_estimates hω (Q j)
  have hB := (jet_bounds E).choose_spec
  have hεR : ∀ᶠ n in atTop, arcErr (T.x_off n ω) ≤ arcErr (T.x_off n ω) * diskR deg.c_disk (T.x_off n ω) :=
    (hR.eventually_ge_atTop 1).mono fun _ hn => le_mul_of_one_le_right (by unfold arcErr; positivity) hn
  refine {
    hn := deg.hn_ge1, hI := hM, hJ := hM
    s_lim := fun i => T.s_pos i.val ω, t_lim := fun j => T.t_pos j.val ω
    hs_inj := fun _ _ h => Fin.ext (by_contra fun hne => hω.distinct_s _ _ hne h)
    ht_inj := fun _ _ h => Fin.ext (by_contra fun hne => hω.distinct_t _ _ hne h)
    R := fun n => diskR deg.c_disk (T.x_off n ω), G := fun n => max 1 (Real.exp (2 * T.x_off n ω))
    hR_top := hR, hG_ge1 := fun _ => le_max_left _ _, hGR_zero := grid_growth hx deg.hnc_gt2
    Ω_R := fun n => ball 0 (Real.exp (deg.c_disk * T.x_off n ω))
    hΩ_open := fun _ => isOpen_ball, hΩ_sub := .of_forall fun _ => diskR_sub _ _
    s_hat := fun n i => T.s_move n (i.val+1) 0 ω, t_hat := fun n j => T.t_move n 0 (j.val+1) ω
    hs_hat := fun i => hs i 0 (Nat.zero_le _), ht_hat := fun j => ht j 0 (Nat.zero_le _)
    Y := fun n i => (P i).Y_arc n, C_arc := fun n j => (Q j).Y_arc n
    hY_diff := eventually_all.mpr fun i => (hP i).mono fun _ h => h.hY
    hC_diff := eventually_all.mpr fun j => (hQ j).mono fun _ h => h.hY
    hY_real := eventually_all.mpr fun i => (hP i).mono fun _ h => h.hYr
    hC_real := eventually_all.mpr fun j => (hQ j).mono fun _ h => h.hYr
    ε_arc := fun n => arcErr (T.x_off n ω), δ_arc := fun n => arcErr (T.x_off n ω)
    hε_nn := fun _ => by unfold arcErr; positivity
    hδ_nn := fun _ => by unfold arcErr; positivity
    hε_zero := he, hδ_zero := he
    hY_approx := eventually_all.mpr fun i => ((hP i).and hεR).mono fun _ h z hz =>
      ⟨(h.1.happ z hz).1.trans h.2, (h.1.happ z hz).2⟩
    hC_approx := eventually_all.mpr fun j => ((hQ j).and hεR).mono fun _ h z hz =>
      ⟨(h.1.happ z hz).1, (h.1.happ z hz).2.trans h.2⟩
    t_par := fun n i j => T.t_move n (i.val+1) (j.val+1) ω
    s_par := fun n i j => T.s_move n (i.val+1) (j.val+1) ω
    ht_par := fun i j => ht j _ i.isLt, hs_par := fun i j => hs i _ j.isLt
    hyPos_lim := ?_, hyBar_lim := ?_
    g := fun n i => (P i).A_fn n, k := fun n j => (Q j).A_fn n
    hg_diff := eventually_all.mpr fun i => (hP i).mono fun _ h => h.hA
    hk_diff := eventually_all.mpr fun j => (hQ j).mono fun _ h => h.hA
    hg_real := eventually_all.mpr fun i => (hP i).mono fun _ h => h.hAr
    hk_real := eventually_all.mpr fun j => (hQ j).mono fun _ h => h.hAr
    C_gk := 2, hC_gk_pos := by norm_num
    hg_bd := eventually_all.mpr fun i => (hP i).mono fun _ h => h.hAb
    hk_bd := eventually_all.mpr fun j => (hQ j).mono fun _ h => h.hAb
    f_val := fun n i j => (E i j).f_val n, Q_bar := fun n i j => (E i j).Q_bar n
    H_P := fun n i j => (E i j).H_P n, H_Q := fun n i j => (E i j).H_Q n
    C_H := (jet_bounds E).choose, hC_H_pos := hB.1
    hHP_bd := hB.2.mono fun _ h i j => (h i j).1
    hHQ_bd := hB.2.mono fun _ h i j => (h i j).2.1
    hf_jet := fun i j => (E i j).hf_jet, hQ_jet := fun i j => (E i j).hQ_jet
    hA0_shift := reference_shift E hω hM }
  · intro i j
    have h := ((hP i).and (hmem (ht j _ i.isLt))).mono fun _ hh => hh.1.happ _ hh.2
    exact (sample_limit hx (ht j _ i.isLt) (h.mono fun _ a => a.1)).prodMk_nhds
      (sample_limit hx (hs i 0 (Nat.zero_le _)) (h.mono fun _ a => a.2))
  · intro i j
    have h := ((hQ j).and (hmem (hs i _ j.isLt))).mono fun _ hh => hh.1.happ _ hh.2
    exact (sample_limit hx (ht j 0 (Nat.zero_le _)) (h.mono fun _ a => a.1)).prodMk_nhds
      (sample_limit hx (hs i _ j.isLt) (h.mono fun _ a => a.2))

/-- R21 simultaneous comparison with bounded coefficients on the chosen finite square. -/
theorem grid_bounded_polynomials
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hM : deg.m_grid + 1 ≤ M_idx) :
    ∃ (p q : ℕ → Fin M_idx → Fin (deg.n_deg + 1) → ℝ)
      (L : ℕ → Fin M_idx → Fin (deg.m_col + 1) → ℝ) (B : ℝ), 0 < B ∧
      (∀ᶠ n in atTop, (∀ i k, |p n i k| ≤ B) ∧ (∀ j k, |q n j k| ≤ B) ∧
        (∀ j k, |L n j k| ≤ B)) ∧
      ∀ i j, (Tendsto (fun n =>
        let t := T.t_move n (i.val+1) (j.val+1) ω
        let s := T.s_move n (i.val+1) (j.val+1) ω
        (polyEvalReal deg.n_deg (p n i) t + (E i j).H_P n) -
          (polyEvalReal deg.n_deg (q n j) s + (E i j).H_Q n)) atTop (𝓝 0)) ∧
      Tendsto (fun n =>
        let t := T.t_move n (i.val+1) (j.val+1) ω
        let s := T.s_move n (i.val+1) (j.val+1) ω
        (polyDerivEvalReal deg.n_deg (p n i) t + (E i j).H_P' n) -
          (polyDerivEvalReal deg.n_deg (q n j) s + (E i j).H_Q' n +
            polyEvalReal deg.m_col (L n j) s)) atTop (𝓝 0) := by
  let D := gridScalarData E hω ((Nat.succ_le_succ deg.hn_le_mgrid).trans hM)
  have hm := (Nat.succ_le_succ deg.hmcol_le_mgrid).trans hM
  have hvel (i j : Fin M_idx) :=
    (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg
      (deg.hq_le_mgrid.trans (Nat.le_of_succ_le hM))).2 _ i.isLt _ j.isLt
  have hx := (goodOmega_x_off_top hω).1
  have hr : ∀ᶠ n in atTop,
      Real.exp (deg.c_col * T.x_off n ω) ≤ Real.exp (deg.c_disk * T.x_off n ω) :=
    (hx.eventually_ge_atTop 0).mono fun _ hn =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right deg.hccol_lt_c.le hn)
  have hB := (jet_bounds E).choose_spec
  let Btr (n : ℕ) := ∑ j, (U j).B_tr n
  have hBtr : Tendsto (fun n => Btr n / (diskR deg.c_col (T.x_off n ω)) ^ (deg.m_col+1))
      atTop (𝓝 0) := by
    simpa only [Btr, diskR, Finset.sum_div, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => (U j).hBtr_zero)
  obtain ⟨_, p, q, L, B, _, hBpos, _, hbd, hlim⟩ :=
    curvedArray_full_jet_and_transverse D hm
      (fun n i j => (E i j).dP n) (fun n i j => (E i j).dQ n) (fun n i j => (E i j).dQ_bar n)
      (fun n i j => valleyV T ω n (i.val+1) (j.val+1))
      (fun n i j => valleyW T ω n (i.val+1) (j.val+1))
      (fun n i j => valleyAlpha T ω n (i.val+1) (j.val+1))
      (fun n i j => (E i j).H_P' n) (fun n i j => (E i j).H_Q' n)
      _ hB.1 (hB.2.mono fun _ h i j => (h i j).2.2.1) (hB.2.mono fun _ h i j => (h i j).2.2.2)
      (fun i j => (hvel i j).1) (fun i j => (hvel i j).2.1) (fun i j => (hvel i j).2.2)
      (eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (row_samples hω (E i j) j.isLt).mono fun _ h => h.2.1)
      (fun i j => (E i j).hdP_arc) (fun i j => (E i j).hdQ_arc)
      (fun i j => (E i j).hdQ_shift) (fun i j => (E i j).hsparse_v)
      _ (diskR_top deg.hccol_pos hx) (hr.mono fun _ h => div_le_div_of_nonneg_right h (by norm_num))
      (fun n => ball 0 (Real.exp (deg.c_col * T.x_off n ω))) (fun _ => isOpen_ball)
      (.of_forall fun _ => diskR_sub _ _) (hr.mono fun _ h => ball_subset_ball h)
      (fun n j => (U j).V_col n) (fun n j => (U j).K_col n)
      (eventually_all.mpr fun j => (U j).hmain.mono fun _ h => h.1)
      (eventually_all.mpr fun j => (U j).hmain.mono fun _ h => h.2.1)
      (eventually_all.mpr fun j => (U j).hmain.mono fun _ h => h.2.2.1)
      (eventually_all.mpr fun j => (U j).hmain.mono fun _ h => h.2.2.2.1)
      (fun i j => (E i j).hV_sample)
      Btr (fun n => Finset.sum_nonneg fun j _ => (U j).hBtr_nn n) hBtr
      (eventually_all.mpr fun j => (U j).hmain.mono fun n h s hs =>
        (h.2.2.2.2 s hs).trans (Finset.single_le_sum (f := fun a => (U a).B_tr n)
          (fun a _ => (U a).hBtr_nn n) (Finset.mem_univ j)))
      (fun i j => (E i j).hdQ_trans)
  refine ⟨p, q, L, B, hBpos, hbd.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩,
    fun i j => ⟨?_, (hlim i j).2.2.2.2.2⟩⟩
  have h := (hlim i j).2.1.sub (hlim i j).1
  simp only [sub_self, sub_sub_sub_cancel_left] at h
  exact h

end

end SmallParameterStandardMap.R22.Step6
