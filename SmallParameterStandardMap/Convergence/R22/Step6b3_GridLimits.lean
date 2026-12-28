module

public import SmallParameterStandardMap.Convergence.R22.Step6b2_CurvedArray

@[expose] public section

/-!
# R22 Step 6b3. Simultaneous polynomial limits and the marked grid

Take one subsequence for the three coefficient families, pass to both identities,
and subtract each anchor's Taylor polynomial. The resulting grid uses the original
probability space and the frame and profile maps of Step 0.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω}
  {D_all : Set ℝ}

open Polynomial

private def coeffPoly {d : ℕ} (p : Fin (d+1) → ℝ) : Polynomial ℝ :=
  ∑ k, Polynomial.C (p k) * X ^ k.val

private lemma coeffPoly_degree {d : ℕ} (p : Fin (d+1) → ℝ) :
    (coeffPoly p).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

private lemma coeffPoly_limits {d : ℕ} {p : ℕ → Fin (d+1) → ℝ} {p₀ : Fin (d+1) → ℝ}
    {u : ℕ → ℝ} {x : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => polyEvalReal d (p n) (u n)) atTop (𝓝 ((coeffPoly p₀).eval x)) ∧
    Tendsto (fun n => polyDerivEvalReal d (p n) (u n)) atTop
      (𝓝 ((derivative (coeffPoly p₀)).eval x)) := by
  simp only [coeffPoly, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, polyEvalReal, polyDerivEvalReal]
  refine ⟨tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.mp hp k).mul (hu.pow _),
    tendsto_finsetSum _ fun k _ => ?_⟩
  rw [mul_comm (p₀ k)]
  exact ((tendsto_pi_nhds.mp hp k).const_mul _).mul (hu.pow _)

private def shearPoly (G : ℝ → ℝ) (q : ℕ) : Polynomial ℝ :=
  coeffPoly (d := q) fun k => iteratedDeriv k.val G 0 / (k.val.factorial : ℝ)

private lemma shearPoly_eval (G : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    (shearPoly G q).eval x = tayQ G q x := by
  simp only [shearPoly, coeffPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, tayQ]
  exact Fin.sum_univ_eq_sum_range (fun k => iteratedDeriv k G 0 / (k.factorial : ℝ) * x ^ k) _

private lemma shearPoly_deriv (G : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    (derivative (shearPoly G q)).eval x = deriv (tayQ G q) x := by
  rw [← Polynomial.deriv, funext (shearPoly_eval G q)]

/-- Compactness in the product retains a single choice of all coefficients for both jets. -/
private lemma common_subsequence {M d m : ℕ} {p q : ℕ → Fin M → Fin (d+1) → ℝ}
    {L : ℕ → Fin M → Fin (m+1) → ℝ} {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ n in atTop, (∀ i k, |p n i k| ≤ B) ∧ (∀ j k, |q n j k| ≤ B) ∧
      (∀ j k, |L n j k| ≤ B)) :
    ∃ (σ : ℕ → ℕ) (p₀ q₀ : Fin M → Fin (d+1) → ℝ) (L₀ : Fin M → Fin (m+1) → ℝ),
      StrictMono σ ∧ (∀ i, Tendsto (fun n => p (σ n) i) atTop (𝓝 (p₀ i))) ∧
      (∀ j, Tendsto (fun n => q (σ n) j) atTop (𝓝 (q₀ j))) ∧
      (∀ j, Tendsto (fun n => L (σ n) j) atTop (𝓝 (L₀ j))) := by
  let v (n : ℕ) := (p n, q n, L n)
  have hmem : ∀ᶠ n in atTop, v n ∈ closedBall 0 B := by
    filter_upwards [h] with n hn
    simpa only [v, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
      pi_norm_le_iff_of_nonneg hB.le, Real.norm_eq_abs] using hn
  obtain ⟨⟨p₀, q₀, L₀⟩, _, σ, hσ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq' hmem.frequently
  exact ⟨σ, p₀, q₀, L₀, hσ, tendsto_pi_nhds.mp hlim.fst_nhds,
    tendsto_pi_nhds.mp hlim.snd_nhds.fst_nhds, tendsto_pi_nhds.mp hlim.snd_nhds.snd_nhds⟩

/-- Exact value and first derivative identities after taking limits and absorbing `T_q G`. -/
theorem grid_polynomials_from_inputs
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_all (deg.m_grid + 2) ω) (data : GridInputs T deg ω) :
    ∃ (p q L : Fin (deg.m_grid + 2) → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ deg.m_grid ∧ (q i).natDegree ≤ deg.m_grid ∧
        (L i).natDegree ≤ deg.m_grid) ∧
      ∀ i j : Fin (deg.m_grid + 2),
        let Pm := gridMark D_plus D_minus (!T.pOnLeft) (T.P_mark i.val ω)
        let Qm := gridMark D_plus D_minus T.pOnLeft (T.Q_mark j.val ω)
        let s := T.s_pos i.val ω
        let t := T.t_pos j.val ω
        r22MarkProfile D_plus D_minus Pm t + (p i).eval t =
          r22MarkProfile D_plus D_minus Qm s + (q j).eval s ∧
        r22MarkProfileDeriv D_plus D_minus Pm t + (derivative (p i)).eval t =
          r22MarkProfileDeriv D_plus D_minus Qm s + (derivative (q j)).eval s + (L j).eval s := by
  let M := deg.m_grid + 2
  obtain ⟨P, Q, U, hE⟩ := data
  let E (i j : Fin M) := Classical.choice (hE i j)
  obtain ⟨p, q, L, B, hB, hbd, hlim⟩ :=
    grid_bounded_polynomials E hSplit hC hks_pos hks_lim hDp hDm hω (Nat.le_succ _)
  obtain ⟨σ, p₀, q₀, L₀, hσ, hp, hq, hL⟩ := common_subsequence hB hbd
  have htop := hσ.tendsto_atTop
  let A (i : Fin M) := gridMark D_plus D_minus (!T.pOnLeft) (T.P_mark i.val ω)
  let Z (j : Fin M) := gridMark D_plus D_minus T.pOnLeft (T.Q_mark j.val ω)
  let s (i : Fin M) := T.s_pos i.val ω
  let t (j : Fin M) := T.t_pos j.val ω
  let TA (i : Fin M) := shearPoly (gridShear (P i)) deg.q
  let TZ (j : Fin M) := shearPoly (gridShear (Q j)) deg.q
  let FA := r22MarkProfile D_plus D_minus
  let Fd := r22MarkProfileDeriv D_plus D_minus
  have hcell (i j : Fin M) :
      (FA (A i) (t j) - (TA i).eval (t j)) + (coeffPoly (p₀ i)).eval (t j) =
        (FA (Z j) (s i) - (TZ j).eval (s i)) + (coeffPoly (q₀ j)).eval (s i) ∧
      (Fd (A i) (t j) - (derivative (TA i)).eval (t j)) +
          (derivative (coeffPoly (p₀ i))).eval (t j) =
        (Fd (Z j) (s i) - (derivative (TZ j)).eval (s i)) +
          (derivative (coeffPoly (q₀ j))).eval (s i) + (coeffPoly (L₀ j)).eval (s i) := by
    have moves := hω.moves _ i.isLt _ j.isLt
    have hs := (moves.1 (Nat.succ_pos _)).comp htop
    have ht := (moves.2.1 (Nat.succ_pos _)).comp htop
    have hp' := coeffPoly_limits (hp i) ht
    have hq' := coeffPoly_limits (hq j) hs
    have hL' := coeffPoly_limits (hL j) hs
    have hv := sub_eq_zero.mp (tendsto_nhds_unique
      ((hp'.1.add ((E i j).hHP.comp htop)).sub (hq'.1.add ((E i j).hHQ.comp htop)))
      ((hlim i j).1.comp htop))
    have hd := sub_eq_zero.mp (tendsto_nhds_unique
      ((hp'.2.add ((E i j).hHP'.comp htop)).sub ((hq'.2.add ((E i j).hHQ'.comp htop)).add hL'.1))
      ((hlim i j).2.comp htop))
    simp only [TA, TZ, shearPoly_eval, shearPoly_deriv]
    rw [add_comm _ ((coeffPoly _).eval _), add_comm _ ((coeffPoly (q₀ j)).eval _),
      add_comm _ ((derivative (coeffPoly _)).eval _),
      add_comm _ ((derivative (coeffPoly (q₀ j))).eval _)]
    exact ⟨hv, hd⟩
  obtain ⟨p₁, q₁, hp₁, hq₁, hid⟩ := canonical_profile_rectangle_from_taylor_subtracted
    deg.hq_le_mgrid (FA ∘ A) (Fd ∘ A) (FA ∘ Z) (Fd ∘ Z) TA TZ s t
    (coeffPoly ∘ p₀) (coeffPoly ∘ q₀) (coeffPoly ∘ L₀)
    (fun _ => coeffPoly_degree _) (fun _ => coeffPoly_degree _)
    (fun _ => (coeffPoly_degree _).trans deg.hn_le_mgrid)
    (fun _ => (coeffPoly_degree _).trans deg.hn_le_mgrid)
    (fun _ => (coeffPoly_degree _).trans deg.hmcol_le_mgrid)
    (fun i j => (hcell i j).1) (fun i j => (hcell i j).2)
  exact ⟨p₁, q₁, coeffPoly ∘ L₀, fun i => ⟨hp₁ i, hq₁ i⟩, hid⟩

/-- Complete the R22 grid from the deterministic comparisons at every good realization.
The identity map preserves the original pair of recentered crossings pointwise. -/
theorem markedProfileGrid_of_anchor_data
    (hR23 : RegularProfilesProp) (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C) (hDp_pos : 0 < D_plus) (hDm_gt : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hD_cnt : D_all.Countable) (deg : R22Degrees T.lam)
    (hdata : ∀ ω, GoodTwoPeakOmega T D_all (deg.m_grid + 2) ω → GridInputs T deg ω) :
    ∃ (G : MarkedProfileGrid (D_minus / D_plus) D_all) (f : T.Ω → G.Ω),
      @Measurable T.Ω G.Ω T.mΩ G.mΩ f ∧
      @MeasurePreserving T.Ω G.Ω T.mΩ G.mΩ f T.π G.π ∧
      ∀ ω, G.X (f ω) = T.X ω ∧ G.Z (f ω) = T.Z ω := by
  let _ := T.mΩ
  obtain ⟨hreg, hcanon, _⟩ := ae_twoPeak_grid_good hR23 hDp_pos hDm_gt T hD_cnt
  have hgood := ae_goodTwoPeakOmega T hR23 hDp_pos hDm_gt hD_cnt (deg.m_grid + 2)
  let A (i : ℕ) (ω : T.Ω) := gridMark D_plus D_minus (!T.pOnLeft) (T.P_mark i ω)
  let Z (j : ℕ) (ω : T.Ω) := gridMark D_plus D_minus T.pOnLeft (T.Q_mark j ω)
  have hA (i : ℕ) : Measurable (A i) :=
    ((measurable_r22FrameIdx _ _ _).comp (T.meas_P i)).prodMk (T.meas_P i)
  have hZ (j : ℕ) : Measurable (Z j) :=
    ((measurable_r22FrameIdx _ _ _).comp (T.meas_Q j)).prodMk (T.meas_Q j)
  have hF := measurable_r22MarkProfile D_plus D_minus
  have hFd := measurable_r22MarkProfileDeriv D_plus D_minus
  let G : MarkedProfileGrid (D_minus / D_plus) D_all := {
    m := deg.m_grid, m_ge_four := deg.hmgrid_ge4, R_bound := 3, R_pos := by norm_num
    Ω := T.Ω, mΩ := T.mΩ, π := T.π, isProb := T.isProb
    P_mark := T.P_mark, Q_mark := T.Q_mark, s_pos := T.s_pos, t_pos := T.t_pos
    X := T.X, Z := T.Z
    frameFamily := r22FrameFamily D_plus D_minus
    frameFamily_analytic := r22FrameFamily_analytic _ _
    frameFamily_det_ne_zero := fun k _ h => r22FrameFamily_det_ne_zero hDp_pos hDm_gt k h
    frameIdxP := fun i ω => (A i ω).1, frameIdxQ := fun j ω => (Z j ω).1
    aL := T.aL, bL := T.bL, aR := T.aR, bR := T.bR
    meas_P := T.meas_P, meas_Q := T.meas_Q, meas_s := T.meas_s, meas_t := T.meas_t
    meas_X := T.meas_X, meas_Z := T.meas_Z
    meas_frameIdxP := fun i => (hA i).fst, meas_frameIdxQ := fun j => (hZ j).fst
    meas_intervals := T.meas_intervals, intervals_sub := T.intervals_sub
    ac_P := T.ac_P, ac_Q := T.ac_Q, ac_X := T.ac_X, ac_Z := T.ac_Z
    regular_and_scale := hreg, height_inv := T.height_inv
    positions_cond_uniform := T.positions_cond_uniform
    exchangeable_marks := twoPeak_exchangeable_with_frames T
    profileP := fun i ω => r22MarkProfile D_plus D_minus (A i ω)
    profileDerivP := fun i ω => r22MarkProfileDeriv D_plus D_minus (A i ω)
    profileQ := fun j ω => r22MarkProfile D_plus D_minus (Z j ω)
    profileDerivQ := fun j ω => r22MarkProfileDeriv D_plus D_minus (Z j ω)
    meas_profileP := fun i => hF.comp (((hA i).comp measurable_fst).prodMk measurable_snd)
    meas_profileDerivP := fun i => hFd.comp (((hA i).comp measurable_fst).prodMk measurable_snd)
    meas_profileQ := fun j => hF.comp (((hZ j).comp measurable_fst).prodMk measurable_snd)
    meas_profileDerivQ := fun j => hFd.comp (((hZ j).comp measurable_fst).prodMk measurable_snd)
    markProfile := r22MarkProfile D_plus D_minus
    markProfileDeriv := r22MarkProfileDeriv D_plus D_minus
    meas_markProfile := hF, meas_markProfileDeriv := hFd
    profile_from_mark := fun _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    profile_is_canonical := hcanon
    grid_polynomial_eq := hgood.mono fun ω hω =>
      grid_polynomials_from_inputs hSplit hC hks_pos hks_lim hDp hDm hω (hdata ω hω) }
  exact ⟨G, id, measurable_id, MeasurePreserving.id T.π, fun _ => ⟨rfl, rfl⟩⟩

end

end SmallParameterStandardMap.R22.Step6
