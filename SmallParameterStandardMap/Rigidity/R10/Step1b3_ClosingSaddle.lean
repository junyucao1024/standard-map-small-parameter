module

public import SmallParameterStandardMap.Rigidity.R10.Step1b2b_ClosingBranch
public import SmallParameterStandardMap.Rigidity.R08.Step4b2a_LiftedSymmetries

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1b3, `≤ 600` lines): Uniform Hyperbolic Closing Lemma & Saddle Trace Bound

Completes the reusable uniform hyperbolic closing lemma (`uniform_hyperbolic_closing`,
`R10` L92–112) on top of `exists_shadowing_branch`:
1. Reorders the `1/8`-Lipschitz output map `Q(s_in, u_out) = (u_in, s_out)` into a `(1/8)`-contraction
   on `[-r₀, r₀]²`, producing a periodic lifted point `p_lift` (`F_lift^n p_lift = p_lift + 2π k`)
   with `wNorm n α (orb p_lift - orb z_lift) ≤ C_close * norm2 Δ`.
2. Builds a continuous connecting path `γ : [0, 1] → ℝ × ℝ` from `z_lift` to `p_lift` whose endpoints
   `γ(t)` and `F_lift^n (γ t) - 2π k` both stay within `C_close * norm2 Δ` of `z_lift`.
3. Proves the saddle hyperbolicity bound `2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace|`
   directly from `HasFDerivAt` along the two coordinate curves `p_t = branch(s*, u* + t)` and
   `q_t = branch(s* + t, u*)` (yielding `|tr| ≥ (63/64) * 8 - 1/8 > 2`).
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-! ### 1. Matrix trace/det in the `(E₀, Y₀)` frame and 10-line cone trace lemma -/

private lemma frame_matrix_trace_det {E₀ Y₀ : ℝ × ℝ} (hdet : det2 E₀ Y₀ ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let a11 := uCoord E₀ Y₀ (matApp M E₀)
    let a12 := uCoord E₀ Y₀ (matApp M Y₀)
    let a21 := sCoord E₀ Y₀ (matApp M E₀)
    let a22 := sCoord E₀ Y₀ (matApp M Y₀)
    a11 + a22 = M.trace ∧ a11 * a22 - a12 * a21 = M.det := by
  intro a11 a12 a21 a22
  have h1 : a11 + a22 = M 0 0 + M 1 1 := by
    dsimp only [a11, a22, uCoord, sCoord, det2, matApp]
    field_simp [show E₀.1 * Y₀.2 - E₀.2 * Y₀.1 ≠ 0 from hdet]
    ring
  have h2 : a11 * a22 - a12 * a21 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    dsimp only [a11, a12, a21, a22, uCoord, sCoord, det2, matApp]
    field_simp [show E₀.1 * Y₀.2 - E₀.2 * Y₀.1 ≠ 0 from hdet]
    ring
  exact ⟨by simpa [Matrix.trace, Fin.sum_univ_two] using h1,
    by simpa [Matrix.det_fin_two] using h2⟩

private lemma trace_gt_two_of_cone_entries {a11 a12 a21 a22 r : ℝ}
    (hdet : a11 * a22 - a12 * a21 = 1)
    (ha11 : 8 ≤ |a11|) (ha21 : |a21| ≤ (1 / 8 : ℝ) * |a11|)
    (hr : |r| ≤ 1 / 8) (ha12 : a11 * r + a12 = 0) :
    2 < |a11 + a22| := by
  have ha11_pos : 0 < |a11| := by linarith
  have ha11_ne : a11 ≠ 0 := abs_pos.mp ha11_pos
  have ha12_eq : a12 = -(a11 * r) := by linarith
  have hfac : a11 * (a22 + r * a21) = 1 := by rw [ha12_eq] at hdet; linarith
  have ha22_eq : a22 = a11⁻¹ - r * a21 := by
    have h1 : a22 + r * a21 = a11⁻¹ := by
      calc a22 + r * a21 = a11⁻¹ * (a11 * (a22 + r * a21)) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha11_ne, one_mul]
        _ = a11⁻¹ * 1 := by rw [hfac]
        _ = a11⁻¹ := mul_one _
    linarith
  have ha22_le : |a22| ≤ |a11|⁻¹ + (1 / 64 : ℝ) * |a11| := by
    rw [ha22_eq]
    calc |a11⁻¹ - r * a21| ≤ |a11⁻¹| + |r * a21| := abs_sub _ _
      _ = |a11|⁻¹ + |r| * |a21| := by rw [abs_inv, abs_mul]
      _ ≤ |a11|⁻¹ + (1 / 8) * ((1 / 8) * |a11|) :=
          add_le_add le_rfl (mul_le_mul hr ha21 (abs_nonneg _) (by norm_num))
      _ = |a11|⁻¹ + (1 / 64 : ℝ) * |a11| := by ring
  have hinv_le : |a11|⁻¹ ≤ 1 / 8 := by
    rw [inv_le_comm₀ ha11_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have htri : |a11| - |a22| ≤ |a11 + a22| := by
    have := abs_add_le (a11 + a22) (-a22)
    rw [add_neg_cancel_right, abs_neg] at this; linarith
  linarith

/-! ### 2. 2D contraction fixed point on `[-r₀, r₀]²` -/

private lemma exists_fixedPoint_square {r₀ : ℝ} (hr₀ : 0 < r₀)
    {R : ℝ × ℝ → ℝ × ℝ}
    (hmaps : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |((R p).1)| ≤ r₀ ∧ |((R p).2)| ≤ r₀)
    (hlip : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      max |(R p).1 - (R q).1| |(R p).2 - (R q).2| ≤ (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2|) :
    ∃ p : ℝ × ℝ, |p.1| ≤ r₀ ∧ |p.2| ≤ r₀ ∧ R p = p ∧
      max |p.1| |p.2| ≤ (8 / 7 : ℝ) * max |(R (0, 0)).1| |(R (0, 0)).2| := by
  let S : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) r₀
  have hmem_iff : ∀ p : ℝ × ℝ, p ∈ S ↔ |p.1| ≤ r₀ ∧ |p.2| ≤ r₀ := fun p => by
    simp only [S, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have h0_mem : (0 : ℝ × ℝ) ∈ S := by rw [hmem_iff]; simp [hr₀.le]
  let seq : ℕ → ℝ × ℝ := fun k => R^[k] (0, 0)
  have hseq_mem : ∀ k, seq k ∈ S := fun k => by
    induction k with
    | zero => exact h0_mem
    | succ k ih =>
      rw [show seq (k + 1) = R (seq k) from Function.iterate_succ_apply' R k (0, 0), hmem_iff]
      exact hmaps _ ((hmem_iff _).mp ih).1 ((hmem_iff _).mp ih).2
  have hdist_eq : ∀ p q : ℝ × ℝ, dist p q = max |p.1 - q.1| |p.2 - q.2| := fun p q => by
    simp [Prod.dist_eq, Real.dist_eq]
  have hstep : ∀ k, dist (seq (k + 1)) (seq k) ≤ (1 / 8 : ℝ) ^ k * dist (R (0, 0)) (0, 0) := fun k => by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [show seq (k + 2) = R (seq (k + 1)) from Function.iterate_succ_apply' R (k + 1) (0, 0),
        show seq (k + 1) = R (seq k) from Function.iterate_succ_apply' R k (0, 0)]
      have h1 := (hmem_iff _).mp (hseq_mem (k + 1))
      have h2 := (hmem_iff _).mp (hseq_mem k)
      have hL : dist (R (seq (k + 1))) (R (seq k)) ≤ (1 / 8 : ℝ) * dist (seq (k + 1)) (seq k) := by
        rw [hdist_eq, hdist_eq]; exact hlip _ _ h1.1 h1.2 h2.1 h2.2
      have hrew : R (R (seq k)) = R (seq (k + 1)) := by
        rw [show seq (k + 1) = R (seq k) from Function.iterate_succ_apply' R k (0, 0)]
      rw [hrew]
      calc dist (R (seq (k + 1))) (R (seq k))
          ≤ (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ k * dist (R (0, 0)) (0, 0)) :=
            hL.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = (1 / 8 : ℝ) ^ (k + 1) * dist (R (0, 0)) (0, 0) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 8 : ℝ) (dist (R (0, 0)) (0, 0)) (by norm_num)
      fun k => by rw [dist_comm, mul_comm]; exact hstep k
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_mem : p ∈ S := hS_closed.mem_of_tendsto hp_lim (Eventually.of_forall hseq_mem)
  obtain ⟨hp1, hp2⟩ := (hmem_iff p).mp hp_mem
  -- Directly prove `dist (R p) p = 0` from `seq (k + 1) = R (seq k) → p`
  have hp_fix : R p = p := by
    have hd0 : dist (R p) p = 0 := by
      refine le_antisymm ?_ dist_nonneg
      have hlim1 : Tendsto (fun k => (1 / 8 : ℝ) * dist (seq k) p) atTop (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.mp hp_lim).const_mul (1 / 8 : ℝ)
      have hlim2 : Tendsto (fun k => dist (seq (k + 1)) p) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (hp_lim.comp (tendsto_add_atTop_nat 1))
      have hlim0 : Tendsto (fun k => (1 / 8 : ℝ) * dist (seq k) p + dist (seq (k + 1)) p) atTop (𝓝 0) := by
        simpa using hlim1.add hlim2
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k => ?_
      have htri := dist_triangle (R p) (seq (k + 1)) p
      have hk := (hmem_iff _).mp (hseq_mem k)
      have h1 : dist (R p) (seq (k + 1)) ≤ (1 / 8 : ℝ) * dist (seq k) p := by
        rw [show seq (k + 1) = R (seq k) from Function.iterate_succ_apply' R k (0, 0),
          hdist_eq, dist_comm (seq k) p, hdist_eq]
        exact hlip p (seq k) hp1 hp2 hk.1 hk.2
      linarith
    exact dist_eq_zero.mp hd0
  have hp_norm : max |p.1| |p.2| ≤ (8 / 7 : ℝ) * max |(R (0, 0)).1| |(R (0, 0)).2| := by
    have hL := hlip p (0, 0) hp1 hp2 (by simp [hr₀.le]) (by simp [hr₀.le])
    rw [hp_fix] at hL
    have htri : max |p.1| |p.2| ≤ max |p.1 - (R (0, 0)).1| |p.2 - (R (0, 0)).2| +
        max |(R (0, 0)).1| |(R (0, 0)).2| := by
      refine max_le ?_ ?_
      · have h1 : |p.1| ≤ |p.1 - (R (0, 0)).1| + |(R (0, 0)).1| := by
          simpa [sub_add_cancel] using abs_add_le (p.1 - (R (0, 0)).1) (R (0, 0)).1
        linarith [le_max_left |p.1 - (R (0, 0)).1| |p.2 - (R (0, 0)).2|,
          le_max_left |(R (0, 0)).1| |(R (0, 0)).2|]
      · have h2 : |p.2| ≤ |p.2 - (R (0, 0)).2| + |(R (0, 0)).2| := by
          simpa [sub_add_cancel] using abs_add_le (p.2 - (R (0, 0)).2) (R (0, 0)).2
        linarith [le_max_right |p.1 - (R (0, 0)).1| |p.2 - (R (0, 0)).2|,
          le_max_right |(R (0, 0)).1| |(R (0, 0)).2|]
    simp only [sub_zero] at hL
    linarith
  exact ⟨p, hp1, hp2, hp_fix, hp_norm⟩

/-! ### 2b. Standalone helpers: connecting path `γ` and saddle trace bound -/

private lemma norm_le_norm2 (w : ℝ × ℝ) : ‖w‖ ≤ norm2 w := by
  rw [Prod.norm_def, max_le_iff]; constructor
  · rw [Real.norm_eq_abs, norm2, normSq2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2])
  · rw [Real.norm_eq_abs, norm2, normSq2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1])

private lemma norm2_le_two_norm (w : ℝ × ℝ) : norm2 w ≤ 2 * ‖w‖ := by
  have h1 : |w.1| ≤ ‖w‖ := Real.norm_eq_abs w.1 ▸ norm_fst_le w
  have h2 : |w.2| ≤ ‖w‖ := Real.norm_eq_abs w.2 ▸ norm_snd_le w
  have hs1 : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold norm2 normSq2
  exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])).trans_eq
    (Real.sqrt_sq (mul_nonneg two_pos.le (norm_nonneg w)))

private lemma closing_connecting_path {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_lift E₀ Y₀ Δ : ℝ × ℝ} {n : ℕ} {k_q k_p : ℤ} {α C r₀ C_out : ℝ}
    (hC_pos : 0 < C) (hr₀ : 0 < r₀) (hCout : 0 < C_out)
    {branch : ℝ × ℝ → Fin (n + 1) → ℝ × ℝ} {pstar : ℝ × ℝ}
    (hps1 : |pstar.1| ≤ r₀) (hps2 : |pstar.2| ≤ r₀)
    (hΔ_eq : Δ = scheduleLiftIter A d i₀.val n z_lift - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift)
    (huΔ_le_C : |uCoord E₀ Y₀ Δ| ≤ 2 * C * norm2 Δ)
    (huΔ_r₀ : |uCoord E₀ Y₀ Δ| ≤ r₀)
    (hps_bd : max |pstar.1| |pstar.2| ≤ 2 * C_out * norm2 Δ)
    (hbr_all : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ →
      ∀ j : Fin (n + 1),
        scheduleLiftIter A d i₀.val j.val (z_lift + branch p ⟨0, Nat.zero_lt_succ n⟩) =
          scheduleLiftIter A d i₀.val j.val z_lift + branch p j)
    (hbr_base : branch (0, uCoord E₀ Y₀ Δ) = 0)
    (hbr_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      wNorm n α (branch p - branch q) ≤ C_out * max |p.1 - q.1| |p.2 - q.2|) :
    ∃ γ : ℝ → ℝ × ℝ,
      Continuous γ ∧ γ 0 = z_lift ∧ γ 1 = z_lift + branch pstar ⟨0, Nat.zero_lt_succ n⟩ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        norm2 (γ t - z_lift) ≤ (C_out * (2 * C_out + 2 * C) + 1) * norm2 Δ ∧
        norm2 (scheduleLiftIter A d i₀.val n (γ t) -
          (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift) ≤
            (C_out * (2 * C_out + 2 * C) + 1) * norm2 Δ := by
  let param : ℝ → ℝ × ℝ := fun t =>
    let s := max 0 (min 1 t)
    (s * pstar.1, (1 - s) * uCoord E₀ Y₀ Δ + s * pstar.2)
  let γ : ℝ → ℝ × ℝ := fun t => z_lift + branch (param t) ⟨0, Nat.zero_lt_succ n⟩
  have hparam_in : ∀ t : ℝ, |(param t).1| ≤ r₀ ∧ |(param t).2| ≤ r₀ := fun t => by
    set s := max 0 (min 1 t)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    constructor
    · dsimp only [param]; rw [abs_mul, abs_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)).trans (by simpa using hps1)
    · dsimp only [param]
      calc |(1 - s) * uCoord E₀ Y₀ Δ + s * pstar.2|
          ≤ |(1 - s) * uCoord E₀ Y₀ Δ| + |s * pstar.2| := abs_add_le _ _
        _ = (1 - s) * |uCoord E₀ Y₀ Δ| + s * |pstar.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hs1]), abs_of_nonneg hs0]
        _ ≤ (1 - s) * r₀ + s * r₀ := add_le_add
            (mul_le_mul_of_nonneg_left huΔ_r₀ (by linarith only [hs1])) (mul_le_mul_of_nonneg_left hps2 hs0)
        _ = r₀ := by ring
  have hγ_cont : Continuous γ := by
    have hparam_cont : Continuous param := by
      unfold param
      have hs : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact (hs.mul continuous_const).prodMk
        (((continuous_const.sub hs).mul continuous_const).add (hs.mul continuous_const))
    have hbr0_cont : Continuous (fun t => branch (param t) ⟨0, Nat.zero_lt_succ n⟩) := by
      rw [Metric.continuous_iff]
      intro t ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuous_iff.mp hparam_cont t (ε / (C_out + 1)) (by positivity)
      refine ⟨δ, hδ, fun s hs => ?_⟩
      have hdist_p := hδ_prop s hs
      have hp1 := hparam_in s; have hp2 := hparam_in t
      have hL := hbr_lip (param s) (param t) hp1.1 hp1.2 hp2.1 hp2.2
      have hD0 : edgeDist n 0 = 0 := by unfold edgeDist; simp
      have h0_le : norm2 ((branch (param s) - branch (param t)) ⟨0, Nat.zero_lt_succ n⟩) ≤
          wNorm n α (branch (param s) - branch (param t)) := by
        simpa only [hD0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using
          le_wNorm n α (branch (param s) - branch (param t)) ⟨0, Nat.zero_lt_succ n⟩
      have hnorm_le : dist (branch (param s) ⟨0, Nat.zero_lt_succ n⟩)
          (branch (param t) ⟨0, Nat.zero_lt_succ n⟩) ≤
          norm2 ((branch (param s) - branch (param t)) ⟨0, Nat.zero_lt_succ n⟩) := by
        rw [dist_eq_norm]; exact norm_le_norm2 _
      have hmax_le : max |(param s).1 - (param t).1| |(param s).2 - (param t).2| < ε / (C_out + 1) := by
        simpa [Prod.dist_eq, Real.dist_eq] using hdist_p
      calc dist (branch (param s) ⟨0, Nat.zero_lt_succ n⟩) (branch (param t) ⟨0, Nat.zero_lt_succ n⟩)
          ≤ C_out * max |(param s).1 - (param t).1| |(param s).2 - (param t).2| :=
            hnorm_le.trans (h0_le.trans hL)
        _ < C_out * (ε / (C_out + 1)) := mul_lt_mul_of_pos_left hmax_le hCout
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C_out + 1)]
          nlinarith only [hε, hCout]
    exact continuous_const.add hbr0_cont
  refine ⟨γ, hγ_cont, ?_, ?_, ?_⟩
  · have hp0 : param 0 = (0, uCoord E₀ Y₀ Δ) := by simp [param]
    dsimp only [γ]; rw [hp0, hbr_base]; simp
  · have hp1 : param 1 = pstar := by simp [param]
    dsimp only [γ]; rw [hp1]
  · intro t ⟨ht0, ht1⟩
    have hpt := hparam_in t
    have hL := hbr_lip (param t) (0, uCoord E₀ Y₀ Δ) hpt.1 hpt.2 (by simp [hr₀.le]) huΔ_r₀
    rw [hbr_base, sub_zero] at hL
    have hs_eq : max 0 (min 1 t) = t := by rw [min_eq_right ht1, max_eq_right ht0]
    have hmax : max |(param t).1 - 0| |(param t).2 - uCoord E₀ Y₀ Δ| ≤
        (2 * C_out + 2 * C) * norm2 Δ := by
      dsimp only [param]; rw [hs_eq, sub_zero]
      have h2eq : (1 - t) * uCoord E₀ Y₀ Δ + t * pstar.2 - uCoord E₀ Y₀ Δ =
          t * (pstar.2 - uCoord E₀ Y₀ Δ) := by ring
      rw [h2eq, abs_mul, abs_mul, abs_of_nonneg ht0]
      refine max_le ?_ ?_
      · have h1 := (le_max_left |pstar.1| |pstar.2|).trans hps_bd
        calc t * |pstar.1| ≤ 1 * |pstar.1| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
          _ = |pstar.1| := one_mul _
          _ ≤ (2 * C_out + 2 * C) * norm2 Δ := by nlinarith only [h1, norm2_nonneg' Δ, hC_pos]
      · have h2 := (le_max_right |pstar.1| |pstar.2|).trans hps_bd
        have hsub : |pstar.2 - uCoord E₀ Y₀ Δ| ≤ (2 * C_out + 2 * C) * norm2 Δ :=
          (abs_sub _ _).trans (by linarith only [h2, huΔ_le_C])
        calc t * |pstar.2 - uCoord E₀ Y₀ Δ| ≤ 1 * ((2 * C_out + 2 * C) * norm2 Δ) :=
              mul_le_mul ht1 hsub (abs_nonneg _) zero_le_one
          _ = (2 * C_out + 2 * C) * norm2 Δ := one_mul _
    have hw_t : wNorm n α (branch (param t)) ≤ C_out * (2 * C_out + 2 * C) * norm2 Δ :=
      hL.trans ((mul_le_mul_of_nonneg_left hmax hCout.le).trans_eq (by ring))
    have hD0 : edgeDist n 0 = 0 := by unfold edgeDist; simp
    have hDn : edgeDist n n = 0 := by unfold edgeDist; simp
    have h0_le : norm2 (branch (param t) ⟨0, Nat.zero_lt_succ n⟩) ≤ C_out * (2 * C_out + 2 * C) * norm2 Δ := by
      have := le_wNorm n α (branch (param t)) ⟨0, Nat.zero_lt_succ n⟩
      simpa only [hD0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using this.trans hw_t
    have hn_le : norm2 (branch (param t) ⟨n, Nat.lt_succ_self n⟩) ≤ C_out * (2 * C_out + 2 * C) * norm2 Δ := by
      have := le_wNorm n α (branch (param t)) ⟨n, Nat.lt_succ_self n⟩
      simpa only [hDn, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using this.trans hw_t
    constructor
    · dsimp only [γ]; rw [add_sub_cancel_left]
      exact h0_le.trans (mul_le_mul_of_nonneg_right (by linarith only []) (norm2_nonneg' Δ))
    · have hrew : scheduleLiftIter A d i₀.val n (γ t) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift =
          branch (param t) ⟨n, Nat.lt_succ_self n⟩ + Δ := by
        dsimp only [γ]; rw [hbr_all (param t) hpt.1 hpt.2 ⟨n, Nat.lt_succ_self n⟩, hΔ_eq]
        ext <;> simp <;> ring
      rw [hrew]
      refine (norm2_add_le' _ _).trans ?_
      linarith only [hn_le]

private lemma closing_saddle_trace_gt_two {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_lift E₀ Y₀ Δ : ℝ × ℝ} {n : ℕ} {α C r₀ C_out : ℝ}
    (hC_pos : 0 < C) (hr₀ : 0 < r₀) (hCout : 0 < C_out)
    (hE₀1 : norm2 E₀ = 1) (hY₀1 : norm2 Y₀ = 1) (hdet0_lo : C⁻¹ ≤ |det2 E₀ Y₀|)
    {branch : ℝ × ℝ → Fin (n + 1) → ℝ × ℝ} {pstar : ℝ × ℝ}
    (hps1 : |pstar.1| ≤ r₀) (hps2 : |pstar.2| ≤ r₀) (hps_half : max |pstar.1| |pstar.2| ≤ r₀ / 2)
    (hbr_all : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ →
      (∀ j : Fin (n + 1),
        scheduleLiftIter A d i₀.val j.val (z_lift + branch p ⟨0, Nat.zero_lt_succ n⟩) =
          scheduleLiftIter A d i₀.val j.val z_lift + branch p j) ∧
      sCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) = p.1 ∧
      uCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) = p.2)
    (hbr_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      wNorm n α (branch p - branch q) ≤ C_out * max |p.1 - q.1| |p.2 - q.2|)
    (hQ_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      max |uCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) - uCoord E₀ Y₀ (branch q ⟨0, Nat.zero_lt_succ n⟩)|
          |sCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) - sCoord E₀ Y₀ (branch q ⟨n, Nat.lt_succ_self n⟩ + Δ)| ≤
        (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2|) :
    2 < |(scheduleLiftDerivIter A d i₀.val n (z_lift + branch pstar ⟨0, Nat.zero_lt_succ n⟩)).trace| := by
  have hdet0_ne : det2 E₀ Y₀ ≠ 0 := by
    intro h0'; rw [h0', abs_zero] at hdet0_lo; linarith only [hdet0_lo, inv_pos.mpr hC_pos]
  set vstar := branch pstar
  set p_lift : ℝ × ℝ := z_lift + vstar ⟨0, Nat.zero_lt_succ n⟩
  obtain ⟨hvstar_orb, hvstar_s0, hvstar_un⟩ := hbr_all pstar hps1 hps2
  set M := scheduleLiftDerivIter A d i₀.val n p_lift
  have hMdet : M.det = 1 := scheduleLiftDerivIter_det_one' A d i₀.val n p_lift
  obtain ⟨hMtr, hMdet'⟩ := frame_matrix_trace_det hdet0_ne M
  set a11 := uCoord E₀ Y₀ (matApp M E₀)
  set a12 := uCoord E₀ Y₀ (matApp M Y₀)
  set a21 := sCoord E₀ Y₀ (matApp M E₀)
  set a22 := sCoord E₀ Y₀ (matApp M Y₀)
  rw [hMdet] at hMdet'
  rw [← hMtr]
  have hfd := scheduleLiftIter_hasFDerivAt A d i₀.val n p_lift
  have hlittle := hfd.isLittleO
  have hD0 : edgeDist n 0 = 0 := by unfold edgeDist; simp
  have hcurve1 : 8 ≤ |a11| ∧ |a21| ≤ (1 / 8 : ℝ) * |a11| := by
    have hε_bound : ∀ ε : ℝ, 0 < ε → 8 ≤ |a11| + ε ∧ |a21| ≤ (1 / 8 : ℝ) * |a11| + 2 * ε := by
      intro ε hε
      have hlo := Asymptotics.isLittleO_iff.mp hlittle (show 0 < ε / (4 * C + 1) by positivity)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp hlo
      set t : ℝ := min (r₀ / 2) (δ / (2 * C_out + 1))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_r : |pstar.2 + t| ≤ r₀ := by
        have h1 := (le_max_right |pstar.1| |pstar.2|).trans hps_half
        exact (abs_add_le _ _).trans (by rw [abs_of_pos ht_pos]; linarith only [h1, min_le_left (r₀ / 2) (δ / (2 * C_out + 1))])
      set q := (pstar.1, pstar.2 + t)
      obtain ⟨hq_orb, hq_s0, hq_un⟩ := hbr_all q hps1 ht_r
      set dp := branch q ⟨0, Nat.zero_lt_succ n⟩ - vstar ⟨0, Nat.zero_lt_succ n⟩
      set df := scheduleLiftIter A d i₀.val n (p_lift + dp) - scheduleLiftIter A d i₀.val n p_lift
      have hdp_s : sCoord E₀ Y₀ dp = 0 := by rw [sCoord_sub, hq_s0, hvstar_s0, sub_self]
      have hdp_u : uCoord E₀ Y₀ dp = uCoord E₀ Y₀ (branch q ⟨0, Nat.zero_lt_succ n⟩) -
          uCoord E₀ Y₀ (vstar ⟨0, Nat.zero_lt_succ n⟩) := by rw [uCoord_sub]
      have hdp_eq : dp = uCoord E₀ Y₀ dp • E₀ := by
        conv_lhs => rw [frame_decomp hdet0_ne dp]
        rw [hdp_s, zero_smul, add_zero]
      have hQL := hQ_lip q pstar hps1 ht_r hps1 hps2
      have hmax_q : max |q.1 - pstar.1| |q.2 - pstar.2| = t := by
        simp [q, abs_of_pos ht_pos, max_eq_right ht_pos.le]
      rw [hmax_q] at hQL
      have hdu_le : |uCoord E₀ Y₀ dp| ≤ (1 / 8 : ℝ) * t := by
        rw [hdp_u]; exact (le_max_left _ _).trans hQL
      have hdf_eq : df = branch q ⟨n, Nat.lt_succ_self n⟩ - vstar ⟨n, Nat.lt_succ_self n⟩ := by
        dsimp only [df, p_lift]
        rw [show z_lift + vstar ⟨0, Nat.zero_lt_succ n⟩ + dp = z_lift + branch q ⟨0, Nat.zero_lt_succ n⟩ by
          dsimp only [dp]; abel, hq_orb ⟨n, Nat.lt_succ_self n⟩, hvstar_orb ⟨n, Nat.lt_succ_self n⟩]
        abel
      have hdf_u : uCoord E₀ Y₀ df = t := by
        rw [hdf_eq, show branch q ⟨n, Nat.lt_succ_self n⟩ - vstar ⟨n, Nat.lt_succ_self n⟩ =
          (branch q ⟨n, Nat.lt_succ_self n⟩ + Δ) - (vstar ⟨n, Nat.lt_succ_self n⟩ + Δ) by abel,
          uCoord_sub, hq_un, hvstar_un]; dsimp [q]; ring
      have hdf_s : |sCoord E₀ Y₀ df| ≤ (1 / 8 : ℝ) * t := by
        rw [hdf_eq, show branch q ⟨n, Nat.lt_succ_self n⟩ - vstar ⟨n, Nat.lt_succ_self n⟩ =
          (branch q ⟨n, Nat.lt_succ_self n⟩ + Δ) - (vstar ⟨n, Nat.lt_succ_self n⟩ + Δ) by abel,
          sCoord_sub]
        exact (le_max_right _ _).trans hQL
      have hdp_norm : ‖dp‖ < δ := by
        have hL := hbr_lip q pstar hps1 ht_r hps1 hps2
        rw [hmax_q] at hL
        have h0_le : norm2 dp ≤ wNorm n α (branch q - vstar) := by
          simpa only [Pi.sub_apply, hD0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using
            le_wNorm n α (branch q - vstar) ⟨0, Nat.zero_lt_succ n⟩
        have ht_d : t ≤ δ / (2 * C_out + 1) := min_le_right _ _
        calc ‖dp‖ ≤ norm2 dp := norm_le_norm2 dp
          _ ≤ C_out * t := h0_le.trans hL
          _ ≤ C_out * (δ / (2 * C_out + 1)) := mul_le_mul_of_nonneg_left ht_d hCout.le
          _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * C_out + 1)]; nlinarith only [hδ, hCout]
      have hrem : ‖df - matApp M dp‖ ≤ ε / (4 * C + 1) * ‖dp‖ := by
        have h := hδ_prop (show p_lift + dp ∈ Metric.ball p_lift δ by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdp_norm)
        simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at h
        exact h
      have hrem2 : norm2 (df - matApp M dp) ≤ 2 * (ε / (4 * C + 1)) * norm2 dp := by
        have h1 := norm2_le_two_norm (df - matApp M dp)
        have h3 := norm_le_norm2 dp
        calc norm2 (df - matApp M dp) ≤ 2 * ‖df - matApp M dp‖ := h1
          _ ≤ 2 * (ε / (4 * C + 1) * ‖dp‖) := mul_le_mul_of_nonneg_left hrem two_pos.le
          _ ≤ 2 * (ε / (4 * C + 1) * norm2 dp) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) two_pos.le
          _ = _ := by ring
      have hdp_n2 : norm2 dp = |uCoord E₀ Y₀ dp| := by
        conv_lhs => rw [hdp_eq]
        rw [norm2_smul', hE₀1, mul_one]
      have hdu_pos : 0 < |uCoord E₀ Y₀ dp| := by
        by_contra hle
        have h0' : uCoord E₀ Y₀ dp = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hle) (abs_nonneg _))
        have hdp0 : dp = 0 := by rw [hdp_eq, h0', zero_smul]
        have hdf0 : df = 0 := by dsimp only [df]; rw [hdp0, add_zero, sub_self]
        rw [hdf0] at hdf_u; unfold uCoord det2 at hdf_u; simp at hdf_u; linarith only [hdf_u, ht_pos]
      have hu_err : |t - uCoord E₀ Y₀ dp * a11| ≤ ε * |uCoord E₀ Y₀ dp| := by
        have heq : t - uCoord E₀ Y₀ dp * a11 = uCoord E₀ Y₀ (df - matApp M dp) := by
          rw [uCoord_sub E₀ Y₀ df (matApp M dp), hdf_u]
          conv_rhs => rw [hdp_eq]
          rw [matApp_smul, uCoord_smul]
        rw [heq]
        have hb := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hrem2 (by positivity))
        rw [hdp_n2] at hb
        have hfac : 2 * C * (2 * (ε / (4 * C + 1))) ≤ ε := by
          have : 4 * C / (4 * C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
          calc 2 * C * (2 * (ε / (4 * C + 1))) = ε * (4 * C / (4 * C + 1)) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
            _ = ε := mul_one ε
        calc |uCoord E₀ Y₀ (df - matApp M dp)| ≤ 2 * C * (2 * (ε / (4 * C + 1))) * |uCoord E₀ Y₀ dp| := by linarith only [hb]
          _ ≤ ε * |uCoord E₀ Y₀ dp| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      have hs_err : |sCoord E₀ Y₀ df - uCoord E₀ Y₀ dp * a21| ≤ ε * |uCoord E₀ Y₀ dp| := by
        have heq : sCoord E₀ Y₀ df - uCoord E₀ Y₀ dp * a21 = sCoord E₀ Y₀ (df - matApp M dp) := by
          rw [sCoord_sub E₀ Y₀ df (matApp M dp)]
          conv_rhs => rw [hdp_eq]
          rw [matApp_smul, sCoord_smul]
        rw [heq]
        have hb := (abs_sCoord_le hC_pos hE₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left hrem2 (by positivity))
        rw [hdp_n2] at hb
        have hfac : 2 * C * (2 * (ε / (4 * C + 1))) ≤ ε := by
          have : 4 * C / (4 * C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
          calc 2 * C * (2 * (ε / (4 * C + 1))) = ε * (4 * C / (4 * C + 1)) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
            _ = ε := mul_one ε
        calc |sCoord E₀ Y₀ (df - matApp M dp)| ≤ 2 * C * (2 * (ε / (4 * C + 1))) * |uCoord E₀ Y₀ dp| := by linarith only [hb]
          _ ≤ ε * |uCoord E₀ Y₀ dp| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      constructor
      · have ht_le : t ≤ (|a11| + ε) * |uCoord E₀ Y₀ dp| := by
          have h1 : |t| ≤ |t - uCoord E₀ Y₀ dp * a11| + |uCoord E₀ Y₀ dp * a11| := by
            simpa [sub_add_cancel] using abs_add_le (t - uCoord E₀ Y₀ dp * a11) (uCoord E₀ Y₀ dp * a11)
          rw [abs_of_pos ht_pos, abs_mul] at h1; linarith only [h1, hu_err]
        have h8 : 8 * |uCoord E₀ Y₀ dp| ≤ t := by linarith only [hdu_le]
        nlinarith only [h8, ht_le, hdu_pos]
      · have h1 : |uCoord E₀ Y₀ dp| * |a21| ≤ (1 / 8 : ℝ) * t + ε * |uCoord E₀ Y₀ dp| := by
          have htr : |uCoord E₀ Y₀ dp * a21| ≤ |sCoord E₀ Y₀ df| + |sCoord E₀ Y₀ df - uCoord E₀ Y₀ dp * a21| := by
            simpa [sub_sub_cancel] using abs_sub (sCoord E₀ Y₀ df) (sCoord E₀ Y₀ df - uCoord E₀ Y₀ dp * a21)
          rw [abs_mul] at htr; linarith only [htr, hdf_s, hs_err]
        have h2 : t ≤ (|a11| + ε) * |uCoord E₀ Y₀ dp| := by
          have htr : |t| ≤ |t - uCoord E₀ Y₀ dp * a11| + |uCoord E₀ Y₀ dp * a11| := by
            simpa [sub_add_cancel] using abs_add_le (t - uCoord E₀ Y₀ dp * a11) (uCoord E₀ Y₀ dp * a11)
          rw [abs_of_pos ht_pos, abs_mul] at htr; linarith only [htr, hu_err]
        have h3 : |a21| ≤ (1 / 8 : ℝ) * (|a11| + ε) + ε := by nlinarith only [h1, h2, hdu_pos]
        linarith only [h3, hε]
    constructor
    · by_contra hlt; push Not at hlt
      have := (hε_bound ((8 - |a11|) / 2) (by linarith only [hlt])).1; linarith only [this, hlt]
    · by_contra hlt; push Not at hlt
      have := (hε_bound ((|a21| - (1 / 8 : ℝ) * |a11|) / 4) (by linarith only [hlt])).2; linarith only [this, hlt]
  have hcurve2 : ∃ r : ℝ, |r| ≤ 1 / 8 ∧ a11 * r + a12 = 0 := by
    let tk : ℕ → ℝ := fun k => (r₀ / 2) / ((k : ℝ) + 1)
    have htk_pos : ∀ k, 0 < tk k := fun k => by positivity
    have htk_le : ∀ k, tk k ≤ r₀ / 2 := fun k => by
      dsimp only [tk]; exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have htk_zero : Tendsto tk atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := r₀ / 2)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let rk : ℕ → ℝ := fun k =>
      uCoord E₀ Y₀ (branch (pstar.1 + tk k, pstar.2) ⟨0, Nat.zero_lt_succ n⟩ -
        vstar ⟨0, Nat.zero_lt_succ n⟩) / tk k
    have hrk_mem : ∀ k, rk k ∈ Icc (-(1 / 8 : ℝ)) (1 / 8) := fun k => by
      rw [Set.mem_Icc, ← abs_le]
      have hs_r : |pstar.1 + tk k| ≤ r₀ := by
        have h1 := (le_max_left |pstar.1| |pstar.2|).trans hps_half
        exact (abs_add_le _ _).trans (by rw [abs_of_pos (htk_pos k)]; linarith only [h1, htk_le k])
      have hQL := hQ_lip (pstar.1 + tk k, pstar.2) pstar hs_r hps2 hps1 hps2
      have hmax : max |(pstar.1 + tk k) - pstar.1| |pstar.2 - pstar.2| = tk k := by
        simp [abs_of_pos (htk_pos k), max_eq_left (htk_pos k).le]
      rw [hmax] at hQL
      dsimp only [rk]
      rw [abs_div, abs_of_pos (htk_pos k), div_le_iff₀ (htk_pos k), uCoord_sub]
      exact (le_max_left _ _).trans hQL
    obtain ⟨r, hr_mem, φ, hφ_mono, hr_lim⟩ := isCompact_Icc.tendsto_subseq hrk_mem
    refine ⟨r, abs_le.mpr hr_mem, ?_⟩
    suffices hzero : ∀ ε : ℝ, 0 < ε → |a11 * r + a12| ≤ ε by
      by_contra hne
      have := hzero (|a11 * r + a12| / 2) (by positivity)
      linarith only [this, abs_pos.mpr hne]
    intro ε hε
    have hlo := Asymptotics.isLittleO_iff.mp hlittle (show 0 < ε / (16 * C + 1) by positivity)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp hlo
    have htk_sub : Tendsto (fun m => tk (φ m)) atTop (𝓝 0) := htk_zero.comp hφ_mono.tendsto_atTop
    have hev1 : ∀ᶠ m in atTop, tk (φ m) < δ / (2 * C_out + 1) :=
      htk_sub.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ m in atTop, |rk (φ m) - r| < ε / (2 * (|a11| + 1)) := by
      have := (Metric.tendsto_atTop.mp hr_lim) (ε / (2 * (|a11| + 1))) (by positivity)
      exact eventually_atTop.mpr (by obtain ⟨N, hN⟩ := this; exact ⟨N, fun m hm => by simpa [Real.dist_eq] using hN m hm⟩)
    obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
    set k := φ m
    have hs_r : |pstar.1 + tk k| ≤ r₀ := by
      have h1 := (le_max_left |pstar.1| |pstar.2|).trans hps_half
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (htk_pos k)]; linarith only [h1, htk_le k])
    set q := (pstar.1 + tk k, pstar.2)
    obtain ⟨hq_orb, hq_s0, hq_un⟩ := hbr_all q hs_r hps2
    set dp := branch q ⟨0, Nat.zero_lt_succ n⟩ - vstar ⟨0, Nat.zero_lt_succ n⟩
    set df := scheduleLiftIter A d i₀.val n (p_lift + dp) - scheduleLiftIter A d i₀.val n p_lift
    have hdp_s : sCoord E₀ Y₀ dp = tk k := by rw [sCoord_sub, hq_s0, hvstar_s0]; dsimp [q]; ring
    have hdp_u : uCoord E₀ Y₀ dp = rk k * tk k := by dsimp [rk, q, dp]; field_simp [(htk_pos k).ne']
    have hdp_eq : dp = (rk k * tk k) • E₀ + tk k • Y₀ := by
      rw [frame_decomp hdet0_ne dp, hdp_u, hdp_s]
    have hdf_u : uCoord E₀ Y₀ df = 0 := by
      have hdf_eq : df = (branch q ⟨n, Nat.lt_succ_self n⟩ + Δ) - (vstar ⟨n, Nat.lt_succ_self n⟩ + Δ) := by
        dsimp only [df, p_lift]
        rw [show z_lift + vstar ⟨0, Nat.zero_lt_succ n⟩ + dp = z_lift + branch q ⟨0, Nat.zero_lt_succ n⟩ by
          dsimp only [dp]; abel, hq_orb ⟨n, Nat.lt_succ_self n⟩, hvstar_orb ⟨n, Nat.lt_succ_self n⟩]
        abel
      rw [hdf_eq, uCoord_sub, hq_un, hvstar_un]; dsimp [q]; ring
    have hdp_norm : ‖dp‖ < δ := by
      have hL := hbr_lip q pstar hs_r hps2 hps1 hps2
      have hmax : max |q.1 - pstar.1| |q.2 - pstar.2| = tk k := by
        simp [q, abs_of_pos (htk_pos k), max_eq_left (htk_pos k).le]
      rw [hmax] at hL
      have h0_le : norm2 dp ≤ wNorm n α (branch q - vstar) := by
        simpa only [Pi.sub_apply, hD0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using
          le_wNorm n α (branch q - vstar) ⟨0, Nat.zero_lt_succ n⟩
      calc ‖dp‖ ≤ norm2 dp := norm_le_norm2 dp
        _ ≤ C_out * tk k := h0_le.trans hL
        _ ≤ C_out * (δ / (2 * C_out + 1)) := mul_le_mul_of_nonneg_left hm1.le hCout.le
        _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * C_out + 1)]; nlinarith only [hδ, hCout]
    have hrem : ‖df - matApp M dp‖ ≤ ε / (16 * C + 1) * ‖dp‖ := by
      have h := hδ_prop (show p_lift + dp ∈ Metric.ball p_lift δ by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdp_norm)
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at h
      exact h
    have hdp_n2_le : norm2 dp ≤ 2 * tk k := by
      rw [hdp_eq]
      refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', norm2_smul', hE₀1, hY₀1, mul_one, mul_one, abs_mul, abs_of_pos (htk_pos k)]
      have hrk_abs : |rk k| ≤ 1 / 8 := abs_le.mpr (hrk_mem k)
      nlinarith only [hrk_abs, htk_pos k]
    have hrem_u : |uCoord E₀ Y₀ (df - matApp M dp)| ≤ (ε / 2) * tk k := by
      have h1 : norm2 (df - matApp M dp) ≤ 2 * (ε / (16 * C + 1)) * (2 * tk k) := by
        calc norm2 (df - matApp M dp) ≤ 2 * ‖df - matApp M dp‖ := norm2_le_two_norm _
          _ ≤ 2 * (ε / (16 * C + 1) * ‖dp‖) := mul_le_mul_of_nonneg_left hrem two_pos.le
          _ ≤ 2 * (ε / (16 * C + 1) * norm2 dp) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_norm2 dp) (by positivity)) two_pos.le
          _ ≤ 2 * (ε / (16 * C + 1) * (2 * tk k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdp_n2_le (by positivity)) two_pos.le
          _ = _ := by ring
      have h2 := (abs_uCoord_le hC_pos hY₀1 hdet0_lo _).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hfac : 16 * C / (16 * C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
      have h3 : 2 * C * (2 * (ε / (16 * C + 1)) * (2 * tk k)) ≤ (ε / 2) * tk k := by
        calc 2 * C * (2 * (ε / (16 * C + 1)) * (2 * tk k))
            = (16 * C / (16 * C + 1)) * ((ε / 2) * tk k) := by ring
          _ ≤ 1 * ((ε / 2) * tk k) := mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = (ε / 2) * tk k := one_mul _
      exact h2.trans h3
    have hlin_u : uCoord E₀ Y₀ (df - matApp M dp) = -((a11 * rk k + a12) * tk k) := by
      rw [uCoord_sub, hdf_u, hdp_eq, matApp_add, matApp_smul, matApp_smul, uCoord_add, uCoord_smul, uCoord_smul]
      ring
    rw [hlin_u, abs_neg, abs_mul, abs_of_pos (htk_pos k)] at hrem_u
    have hsmall_k : |a11 * rk k + a12| ≤ ε / 2 := le_of_mul_le_mul_right hrem_u (htk_pos k)
    have hdiff_r : |(a11 * r + a12) - (a11 * rk k + a12)| ≤ ε / 2 := by
      rw [show (a11 * r + a12) - (a11 * rk k + a12) = a11 * (r - rk k) by ring, abs_mul, abs_sub_comm]
      have hle1 : |a11| / (|a11| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
      calc |a11| * |rk k - r| ≤ |a11| * (ε / (2 * (|a11| + 1))) :=
            mul_le_mul_of_nonneg_left hm2.le (abs_nonneg _)
        _ = (ε / 2) * (|a11| / (|a11| + 1)) := by field_simp
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = ε / 2 := mul_one _
    have htri := abs_add_le ((a11 * r + a12) - (a11 * rk k + a12)) (a11 * rk k + a12)
    rw [sub_add_cancel] at htri; linarith only [htri, hdiff_r, hsmall_k]
  obtain ⟨r, hr, ha12⟩ := hcurve2
  exact trace_gt_two_of_cone_entries hMdet' hcurve1.1 hcurve1.2 hr ha12

/-! ### 3. Main Uniform Hyperbolic Closing Lemma (`R10` L92–112) -/

/-- **Uniform Hyperbolic Closing Lemma (`R10` L92–112, shared by `R10`, `R09`, `R24`)**:
For any `(A, d)` and Pesin block parameters `χ₀ > 0, C ≥ 1`, there exist uniform constants
`η₀, ρ₁, C_close > 0` and `N₀ ≥ 1` such that for every lifted return `z_lift` of length `n ≥ N₀`
between points of `PesinTuple A d χ₀ (χ₀/40) C` with frame closeness `norm2 (E_n - E₀) ≤ η₀` and
shift `Δ = scheduleLiftIter A d i₀.val n z_lift - (2π k_q, 2π k_p) - z_lift` of norm `≤ ρ₁`:
there exists a periodic lifted point `p_lift` and a continuous connecting path `γ : [0, 1] → ℝ × ℝ`
such that:
1. `scheduleLiftIter A d i₀.val n p_lift = (p_lift.1 + 2π k_q, p_lift.2 + 2π k_p)`;
2. `∀ j ≤ n, norm2 (F_lift^j p_lift - F_lift^j z_lift) ≤ C_close * norm2 Δ * exp(-α D_j)`;
3. `γ 0 = z_lift`, `γ 1 = p_lift`, `Continuous γ`, and for every `t ∈ Icc 0 1`,
   `norm2 (γ t - z_lift) ≤ C_close * norm2 Δ` and
   `norm2 (F_lift^n (γ t) - (2π k_q, 2π k_p) - z_lift) ≤ C_close * norm2 Δ`;
4. `2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace|` (hyperbolic saddle return). -/
theorem uniform_hyperbolic_closing {A : ℝ} {d : SineSchedule} {χ₀ C : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C) :
    let a := χ₀ - χ₀ / 80
    let α := a / 3
    ∃ (η₀ ρ₁ C_close : ℝ) (N₀ : ℕ),
      0 < η₀ ∧ 0 < ρ₁ ∧ 0 < C_close ∧ 1 ≤ N₀ ∧
      ∀ {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n : ℝ × ℝ} {n : ℕ} {k_q k_p : ℤ},
        N₀ ≤ n →
        ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C →
        ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈
          PesinTuple A d χ₀ (χ₀ / 40) C →
        norm2 (E_n - E₀) ≤ η₀ →
        let Δ : ℝ × ℝ :=
          scheduleLiftIter A d i₀.val n z_lift - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift
        norm2 Δ ≤ ρ₁ →
        ∃ (p_lift : ℝ × ℝ) (γ : ℝ → ℝ × ℝ),
          scheduleLiftIter A d i₀.val n p_lift =
            (p_lift.1 + 2 * Real.pi * k_q, p_lift.2 + 2 * Real.pi * k_p) ∧
          (∀ j : Fin (n + 1),
            Real.exp (α * (edgeDist n j.val : ℝ)) *
              norm2 (scheduleLiftIter A d i₀.val j.val p_lift -
                scheduleLiftIter A d i₀.val j.val z_lift) ≤ C_close * norm2 Δ) ∧
          Continuous γ ∧ γ 0 = z_lift ∧ γ 1 = p_lift ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            norm2 (γ t - z_lift) ≤ C_close * norm2 Δ ∧
            norm2 (scheduleLiftIter A d i₀.val n (γ t) -
              (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift) ≤ C_close * norm2 Δ) ∧
          2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace| := by
  intro a α
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨η₀, R₀, r₀, ρ₀, C_out, N₀, hη₀, hR₀, hr₀, hρ₀, hCout, hN₀, h2Cρ, hbranch⟩ :=
    exists_shadowing_branch (A := A) (d := d) hχ hC
  set ρ₁ : ℝ := min ρ₀ (r₀ / (4 * C_out + 1))
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (by positivity)
  set C_close : ℝ := C_out * (2 * C_out + 2 * C) + 1
  have hCclose : 0 < C_close := by positivity
  refine ⟨η₀, ρ₁, C_close, N₀, hη₀, hρ₁, hCclose, hN₀, ?_⟩
  intro i₀ z_lift E₀ Y₀ E_n Y_n n k_q k_p hn_ge h0 hn hEn_close Δ hΔ_le
  have hΔ_ρ₀ : norm2 Δ ≤ ρ₀ := hΔ_le.trans (min_le_left _ _)
  obtain ⟨branch, hbr_all, hbr_base, hbr_lip, hQ0, hQ_lip⟩ :=
    hbranch hn_ge h0 hn hEn_close hΔ_ρ₀
  have hdet0_lo : C⁻¹ ≤ |det2 E₀ Y₀| := h0.2.2.1
  have hdet0_ne : det2 E₀ Y₀ ≠ 0 := by
    intro h0'; rw [h0', abs_zero] at hdet0_lo; linarith [inv_pos.mpr hC_pos]
  have hE₀1 : norm2 E₀ = 1 := h0.1
  have hY₀1 : norm2 Y₀ = 1 := h0.2.1
  let Q : ℝ × ℝ → ℝ × ℝ := fun p =>
    (uCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩),
     sCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ))
  let R : ℝ × ℝ → ℝ × ℝ := fun p => ((Q p).2, (Q p).1)
  have hR_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |q.1| ≤ r₀ → |q.2| ≤ r₀ →
      max |(R p).1 - (R q).1| |(R p).2 - (R q).2| ≤ (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by
    intro p q hp1 hp2 hq1 hq2
    simpa only [R, Q, max_comm] using hQ_lip p q hp1 hp2 hq1 hq2
  have hR0_le : max |(R (0, 0)).1| |(R (0, 0)).2| ≤ C_out * norm2 Δ := by
    simpa only [R, Q, max_comm] using hQ0
  have hCΔ_le : C_out * norm2 Δ ≤ r₀ / 4 := by
    have h1 : norm2 Δ ≤ r₀ / (4 * C_out + 1) := hΔ_le.trans (min_le_right _ _)
    calc C_out * norm2 Δ ≤ C_out * (r₀ / (4 * C_out + 1)) := mul_le_mul_of_nonneg_left h1 hCout.le
      _ ≤ r₀ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity : 0 < 4 * C_out + 1) (by norm_num : (0 : ℝ) < 4)]
        calc C_out * r₀ * 4 = (4 * C_out) * r₀ := by ring
          _ ≤ (4 * C_out + 1) * r₀ := mul_le_mul_of_nonneg_right (by linarith only []) hr₀.le
          _ = r₀ * (4 * C_out + 1) := by ring
  have hR_maps : ∀ p : ℝ × ℝ, |p.1| ≤ r₀ → |p.2| ≤ r₀ → |(R p).1| ≤ r₀ ∧ |(R p).2| ≤ r₀ := by
    intro p hp1 hp2
    have hL := hR_lip p (0, 0) hp1 hp2 (by simp [hr₀.le]) (by simp [hr₀.le])
    simp only [sub_zero] at hL
    have hbd : max |(R p).1 - (R (0, 0)).1| |(R p).2 - (R (0, 0)).2| ≤ (1 / 8 : ℝ) * r₀ :=
      hL.trans (mul_le_mul_of_nonneg_left (max_le hp1 hp2) (by norm_num))
    constructor
    · have h1 : |(R p).1| ≤ |(R p).1 - (R (0, 0)).1| + |(R (0, 0)).1| := by
        simpa [sub_add_cancel] using abs_add_le ((R p).1 - (R (0, 0)).1) (R (0, 0)).1
      linarith [le_max_left |(R p).1 - (R (0, 0)).1| |(R p).2 - (R (0, 0)).2|,
        le_max_left |(R (0, 0)).1| |(R (0, 0)).2|]
    · have h2 : |(R p).2| ≤ |(R p).2 - (R (0, 0)).2| + |(R (0, 0)).2| := by
        simpa [sub_add_cancel] using abs_add_le ((R p).2 - (R (0, 0)).2) (R (0, 0)).2
      linarith [le_max_right |(R p).1 - (R (0, 0)).1| |(R p).2 - (R (0, 0)).2|,
        le_max_right |(R (0, 0)).1| |(R (0, 0)).2|]
  obtain ⟨pstar, hps1, hps2, hps_fix, hps_norm⟩ := exists_fixedPoint_square hr₀ hR_maps hR_lip
  have hps_bd : max |pstar.1| |pstar.2| ≤ 2 * C_out * norm2 Δ := by
    have h1 := hps_norm.trans (mul_le_mul_of_nonneg_left hR0_le (by norm_num))
    nlinarith [mul_nonneg hCout.le (norm2_nonneg' Δ)]
  have hps_half : max |pstar.1| |pstar.2| ≤ r₀ / 2 := by linarith
  -- Define closed periodic point `p_lift` and connecting path `γ`
  set vstar := branch pstar
  set p_lift : ℝ × ℝ := z_lift + vstar ⟨0, Nat.zero_lt_succ n⟩
  obtain ⟨_, _, hvstar_orb, hvstar_s0, hvstar_un⟩ := hbr_all pstar hps1 hps2
  have hvstar_u0 : uCoord E₀ Y₀ (vstar ⟨0, Nat.zero_lt_succ n⟩) = pstar.2 :=
    congrArg Prod.snd hps_fix
  have hvstar_sn : sCoord E₀ Y₀ (vstar ⟨n, Nat.lt_succ_self n⟩ + Δ) = pstar.1 :=
    congrArg Prod.fst hps_fix
  have hvstar_eq : vstar ⟨n, Nat.lt_succ_self n⟩ + Δ = vstar ⟨0, Nat.zero_lt_succ n⟩ := by
    rw [frame_decomp hdet0_ne (vstar ⟨n, Nat.lt_succ_self n⟩ + Δ),
      frame_decomp hdet0_ne (vstar ⟨0, Nat.zero_lt_succ n⟩),
      hvstar_un, hvstar_sn, hvstar_u0, hvstar_s0]
  have hp_per : scheduleLiftIter A d i₀.val n p_lift =
      (p_lift.1 + 2 * Real.pi * k_q, p_lift.2 + 2 * Real.pi * k_p) := by
    have horb_n := hvstar_orb ⟨n, Nat.lt_succ_self n⟩
    dsimp only [p_lift]
    rw [horb_n]
    have hΔ_def : scheduleLiftIter A d i₀.val n z_lift =
        z_lift + (2 * Real.pi * k_q, 2 * Real.pi * k_p) + Δ := by
      dsimp only [Δ]; ext <;> simp <;> ring
    rw [hΔ_def]
    have hsum : z_lift + (2 * Real.pi * k_q, 2 * Real.pi * k_p) + Δ + vstar ⟨n, Nat.lt_succ_self n⟩ =
        (z_lift + (vstar ⟨n, Nat.lt_succ_self n⟩ + Δ)) + (2 * Real.pi * k_q, 2 * Real.pi * k_p) := by
      abel
    rw [hsum, hvstar_eq]; ext <;> simp
  -- Weighted shadowing bound for `p_lift`
  have huΔ_le_C : |uCoord E₀ Y₀ Δ| ≤ 2 * C * norm2 Δ := abs_uCoord_le hC_pos hY₀1 hdet0_lo Δ
  have huΔ_r₀ : |uCoord E₀ Y₀ Δ| ≤ r₀ :=
    huΔ_le_C.trans ((mul_le_mul_of_nonneg_left hΔ_ρ₀ (by positivity)).trans h2Cρ)
  have hvstar_wNorm : wNorm n α vstar ≤ C_out * (2 * C_out + 2 * C) * norm2 Δ := by
    have hL := hbr_lip pstar (0, uCoord E₀ Y₀ Δ) hps1 hps2 (by simp [hr₀.le]) huΔ_r₀
    rw [hbr_base, sub_zero, sub_zero] at hL
    have hmax : max |pstar.1| |pstar.2 - uCoord E₀ Y₀ Δ| ≤ (2 * C_out + 2 * C) * norm2 Δ := by
      refine max_le ?_ ?_
      · have h1 := (le_max_left |pstar.1| |pstar.2|).trans hps_bd
        nlinarith only [h1, norm2_nonneg' Δ, hC_pos]
      · have h2 := (le_max_right |pstar.1| |pstar.2|).trans hps_bd
        have hsub := abs_sub pstar.2 (uCoord E₀ Y₀ Δ)
        linarith only [h2, huΔ_le_C, hsub]
    exact hL.trans ((mul_le_mul_of_nonneg_left hmax hCout.le).trans_eq (by ring))
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_bd⟩ := closing_connecting_path
    hC_pos hr₀ hCout hps1 hps2 rfl huΔ_le_C huΔ_r₀ hps_bd
    (fun p hp1 hp2 => (hbr_all p hp1 hp2).2.2.1) hbr_base hbr_lip
  have htr_gt : 2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace| :=
    closing_saddle_trace_gt_two hC_pos hr₀ hCout hE₀1 hY₀1 hdet0_lo hps1 hps2 hps_half
      (fun p hp1 hp2 => by
        obtain ⟨_, _, horb, hs0, hun⟩ := hbr_all p hp1 hp2
        exact ⟨horb, hs0, hun⟩)
      hbr_lip hQ_lip
  refine ⟨p_lift, γ, hp_per, fun j => ?_, hγ_cont, hγ0, hγ1, hγ_bd, htr_gt⟩
  rw [hvstar_orb j, add_sub_cancel_left]
  exact (le_wNorm n α vstar j).trans
    (hvstar_wNorm.trans (mul_le_mul_of_nonneg_right (by dsimp [C_close]; linarith only []) (norm2_nonneg' Δ)))

end SmallParameterStandardMap.Rigidity.R10
