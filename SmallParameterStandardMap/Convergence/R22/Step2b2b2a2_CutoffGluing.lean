module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b2a1_ExteriorArmHelpers
public import Mathlib.Order.SuccPred.Int

@[expose] public section

/-!
# R22 Step 2b2b2a2: Cutoff Gluing of Deep Blocks and Terminal Maps (`R22` L99)

Proves `glued_cutoff_arm`: for any sufficiently large deep cutoff `M_cut` and radius
`0 < R_t ≤ exp (4 * κ * M_cut)`, glues `DeepArmMotionOutput` (`Step2b1b`) with
`exists_terminal_outward_maps` (`Step2b2b1`) into a single holomorphic arm family `u_cut` on
`ball 0 R_t` with exact `centeredSectionLiftStep` recurrence, exact initial derivative `V₀`,
deep-block quantitative bounds for `j > K_M`, and uniform bounds at every fixed inward index `j`.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Combine `hT_arm` on block `r` with `mo.block_bounds r` to produce the height-exponentiated
upper bound and linear-approximation error at any deep index `j` (`k_last ≤ j ≤ armLen`). -/
private lemma deep_block_covering_estimate {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {o_ext : ℤ} {inwardFwd : Bool} {armLen : ℕ} {v_J : ℝ × ℝ}
    {d_J κ C_tr C_adj M_cut R_t : ℝ}
    (hκ : 0 < κ) (hCtr1 : 1 ≤ C_tr) (hCadj1 : 1 ≤ C_adj)
    (hM_half : (exists_half_log_cutoff (C_adj := C_adj) (by linarith)).choose ≤ M_cut)
    (hRt_le : R_t ≤ Real.exp (4 * κ * M_cut))
    (mo : DeepArmMotionOutput F k orb H (inwardDate o_ext inwardFwd armLen) inwardFwd armLen 0
      v_J d_J κ C_tr C_adj M_cut)
    (hL_pos : 0 < mo.numBlocks)
    (hT_n : ∀ (j₁ j₂ : ℕ) (m : ℝ), j₁ ≤ j₂ → j₂ ≤ armLen →
      (∀ t, j₁ ≤ t → t ≤ j₂ → m ≤ H (inwardDate o_ext inwardFwd t)) →
      ∀ a b : ℕ, j₁ ≤ a → a ≤ j₂ → j₁ ≤ b → b ≤ j₂ →
        eucOpNorm (transferMat (F.sec k).returnDeriv orb (inwardDate o_ext inwardFwd a)
          (inwardDate o_ext inwardFwd b)) ≤
          C_tr * (2 + |m|) ^ C_tr *
            Real.exp (H (inwardDate o_ext inwardFwd a) + H (inwardDate o_ext inwardFwd b) - 2 * m))
    {j : ℕ} (hjk : armLen - mo.idx (Fin.last mo.numBlocks) ≤ j) (hjarm : j ≤ armLen) :
    ∃ r : Fin mo.numBlocks,
      let k_r := armLen - mo.idx r.castSucc
      let m_r := H (inwardDate o_ext inwardFwd k_r)
      let i := inwardDate o_ext inwardFwd j
      let J_peak := inwardDate o_ext inwardFwd armLen
      let V₀ := centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
      let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
      j ≤ k_r ∧ k_r ≤ armLen ∧ M_cut < m_r ∧
      m_r - 2 - C_adj * Real.log (2 + m_r) ≤ H i ∧
      DifferentiableOn ℂ (mo.u_arm i) (ball (0 : ℂ) R_t) ∧
      mo.u_arm i 0 = (0, 0) ∧
      (∀ x : ℝ, |x| < R_t → (mo.u_arm i x).1.im = 0 ∧ (mo.u_arm i x).2.im = 0) ∧
      (∀ w ∈ ball (0 : ℂ) R_t,
        norm2C (mo.u_arm i w) ≤
          2 * A_maj * C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + C_tr + 2 * C_adj) *
            Real.exp (H i - 2 * m_r) * ‖w‖ ∧
        norm2C (mo.u_arm i w - w • ofReal2 (V₀ i)) ≤
          C_tr * Real.exp 4 * (2 + m_r) ^ (C_tr + 2 * C_adj) * Real.exp (H i - m_r) *
            (‖w‖ * Real.exp (-m_r - 19 * κ * m_r) +
              4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * κ * m_r) * ‖w‖)) := by
  have hMhalf_spec := (exists_half_log_cutoff (C_adj := C_adj) (by linarith)).choose_spec
  let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
  have hAmaj_pos : 0 < A_maj := by linarith [le_max_right (4 * Real.sqrt 2 * C_tr) C_tr]
  have hidx_last_le := mo.idx_le (Fin.last mo.numBlocks)
  obtain ⟨r, hr1, hr2⟩ := exists_covering_block mo.idx_zero mo.idx_strictMono
    (p := armLen - j) (by omega) hL_pos
  have h1 : armLen - mo.idx r.succ ≤ j := by have := mo.idx_le r.succ; omega
  have h2 : j ≤ armLen - mo.idx r.castSucc := by have := mo.idx_le r.castSucc; omega
  have hu_r_eq := inwardDate_from_peak o_ext inwardFwd (mo.idx_le r.castSucc)
  have hu_n_eq := inwardDate_from_peak o_ext inwardFwd (mo.idx_le r.succ)
  have hmem_Icc : inwardDate o_ext inwardFwd j ∈ Finset.Icc
      (min (inwardDate o_ext inwardFwd (armLen - mo.idx r.castSucc))
           (inwardDate o_ext inwardFwd (armLen - mo.idx r.succ)))
      (max (inwardDate o_ext inwardFwd (armLen - mo.idx r.castSucc))
           (inwardDate o_ext inwardFwd (armLen - mo.idx r.succ))) := by
    rw [Finset.mem_Icc]; cases inwardFwd <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨le_trans (min_le_left _ _) (by omega), le_trans (by omega) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by omega), le_trans (by omega) (le_max_left _ _)⟩
  have hm_r_gt : M_cut < H (inwardDate o_ext inwardFwd (armLen - mo.idx r.castSucc)) := by
    have := mo.boundary_deep r; rwa [hu_r_eq] at this
  have hdrop_r := mo.boundary_drop r
  rw [hu_r_eq, hu_n_eq] at hdrop_r
  have hrun_next : ∀ t, armLen - mo.idx r.succ ≤ t → t ≤ armLen - mo.idx r.castSucc →
      H (inwardDate o_ext inwardFwd (armLen - mo.idx r.succ)) ≤ H (inwardDate o_ext inwardFwd t) := by
    intro t ht1 ht2
    have h := mo.boundary_running_min r.succ (armLen - t) (by have := mo.idx_le r.succ; omega)
    rw [hu_n_eq, inwardDate_from_peak o_ext inwardFwd (by omega),
      Nat.sub_sub_self (by have := mo.idx_le r.castSucc; omega)] at h
    exact h
  set m_r := H (inwardDate o_ext inwardFwd (armLen - mo.idx r.castSucc))
  set m_next := H (inwardDate o_ext inwardFwd (armLen - mo.idx r.succ))
  have hm_r_pos : 0 < m_r := by linarith [hMhalf_spec.1, hM_half]
  have hm_next_nn : 0 ≤ m_next := by
    have hhalf := hMhalf_spec.2 m_r (le_trans hM_half hm_r_gt.le)
    have hd1 : m_r - 2 - C_adj * Real.log (2 + m_r) ≤ m_next := hdrop_r.1
    linarith
  have hj12 : armLen - mo.idx r.succ ≤ armLen - mo.idx r.castSucc := by
    have := mo.idx_strictMono (Fin.castSucc_lt_succ (i := r)); have := mo.idx_le r.succ; omega
  have hT_r := hT_n (armLen - mo.idx r.succ) (armLen - mo.idx r.castSucc) m_next
    hj12 (Nat.sub_le _ _) hrun_next (armLen - mo.idx r.castSucc) j hj12 le_rfl h1 h2
  have hT_simp : eucOpNorm (transferMat (F.sec k).returnDeriv orb
        (inwardDate o_ext inwardFwd (armLen - mo.idx r.castSucc)) (inwardDate o_ext inwardFwd j)) ≤
      C_tr * Real.exp 4 * (2 + m_r) ^ (C_tr + 2 * C_adj) *
        Real.exp (H (inwardDate o_ext inwardFwd j) - m_r) := by
    refine hT_r.trans ?_
    rw [abs_of_nonneg hm_next_nn]
    have hpow_le : (2 + m_next) ^ C_tr ≤ (2 + m_r) ^ C_tr :=
      Real.rpow_le_rpow (by linarith) (by linarith [hdrop_r.2]) (by linarith)
    have hexp_le : Real.exp (m_r + H (inwardDate o_ext inwardFwd j) - 2 * m_next) ≤
        Real.exp 4 * (2 + m_r) ^ (2 * C_adj) * Real.exp (H (inwardDate o_ext inwardFwd j) - m_r) := by
      have hrpow : (2 + m_r) ^ (2 * C_adj) = Real.exp (2 * C_adj * Real.log (2 + m_r)) := by
        rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
      rw [hrpow, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hdrop_r.1])
    calc C_tr * (2 + m_next) ^ C_tr * Real.exp (m_r + H (inwardDate o_ext inwardFwd j) - 2 * m_next)
        ≤ C_tr * (2 + m_r) ^ C_tr *
            (Real.exp 4 * (2 + m_r) ^ (2 * C_adj) * Real.exp (H (inwardDate o_ext inwardFwd j) - m_r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hexp_le (Real.exp_pos _).le (by positivity)
      _ = C_tr * Real.exp 4 * ((2 + m_r) ^ C_tr * (2 + m_r) ^ (2 * C_adj)) *
            Real.exp (H (inwardDate o_ext inwardFwd j) - m_r) := by ring
      _ = C_tr * Real.exp 4 * (2 + m_r) ^ (C_tr + 2 * C_adj) *
            Real.exp (H (inwardDate o_ext inwardFwd j) - m_r) := by rw [← Real.rpow_add (by linarith)]
  have hblk := (mo.block_bounds r).1 (inwardDate o_ext inwardFwd j) (by rwa [hu_r_eq, hu_n_eq])
  rw [hu_r_eq] at hblk
  have hRt_r : R_t ≤ Real.exp (8 * κ * m_r) :=
    hRt_le.trans (Real.exp_le_exp.mpr (by nlinarith [hMhalf_spec.1, hM_half]))
  refine ⟨r, h2, Nat.sub_le _ _, hm_r_gt, hdrop_r.1.trans (hrun_next j h1 h2),
    hblk.2.1.mono (ball_subset_ball hRt_r), hblk.1, fun x hx => hblk.2.2.1 x (hx.trans_le hRt_r),
    fun w hw => ?_⟩
  have hbd_w := hblk.2.2.2.1 w (ball_subset_ball hRt_r hw)
  constructor
  · refine hbd_w.2.trans ?_
    calc 2 * A_maj * (2 + m_r) ^ A_maj *
          eucOpNorm (transferMat (F.sec k).returnDeriv orb
            (inwardDate o_ext inwardFwd (armLen - mo.idx r.castSucc)) (inwardDate o_ext inwardFwd j)) *
          Real.exp (-m_r) * ‖w‖
        ≤ 2 * A_maj * (2 + m_r) ^ A_maj *
          (C_tr * Real.exp 4 * (2 + m_r) ^ (C_tr + 2 * C_adj) *
            Real.exp (H (inwardDate o_ext inwardFwd j) - m_r)) *
          Real.exp (-m_r) * ‖w‖ := by
            have hfac : 0 ≤ 2 * A_maj * (2 + m_r) ^ A_maj := by positivity
            have hfac2 : 0 ≤ Real.exp (-m_r) * ‖w‖ := by positivity
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_simp hfac) hfac2
            linarith
      _ = 2 * A_maj * C_tr * Real.exp 4 *
          ((2 + m_r) ^ A_maj * (2 + m_r) ^ (C_tr + 2 * C_adj)) *
          (Real.exp (H (inwardDate o_ext inwardFwd j) - m_r) * Real.exp (-m_r)) * ‖w‖ := by ring
      _ = 2 * A_maj * C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + C_tr + 2 * C_adj) *
          Real.exp (H (inwardDate o_ext inwardFwd j) - 2 * m_r) * ‖w‖ := by
          rw [← Real.rpow_add (by linarith), ← Real.exp_add, ← add_assoc,
            show H (inwardDate o_ext inwardFwd j) - m_r + -m_r = H (inwardDate o_ext inwardFwd j) - 2 * m_r by ring]
  · exact hbd_w.1.trans (mul_le_mul_of_nonneg_right hT_simp (by positivity))

/-- **Cutoff gluing lemma (`R22` L99):** for any sufficiently large deep cutoff `M_cut` and radius
`0 < R_t ≤ exp (4 * κ * M_cut)`, glues `DeepArmMotionOutput` and `exists_terminal_outward_maps`
into a single holomorphic arm family `u_cut n` on `ball 0 R_t` satisfying the exact
`centeredSectionLiftStep` recurrence from `J_peak` to `o_ext`, uniformly bounded at every fixed
inward index `j`. -/
theorem glued_cutoff_arm {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {M_cut R_t : ℝ} (hM_arm : EA.M_arm_cut ≤ M_cut)
    (hM_half : (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose ≤ M_cut)
    (hRt_pos : 0 < R_t) (hRt_le : R_t ≤ Real.exp (4 * EA.κ * M_cut)) :
    ∃ (u_cut : ℕ → ℤ → ℂ → ℂ × ℂ) (K_M : ℕ),
      (∀ᶠ n in atTop,
        K_M < EA.armLen n ∧
        (∀ t ∈ ball (0 : ℂ) R_t,
          let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
          u_cut n J_peak t =
            t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
              J_peak (EA.v_J n) (EA.d_J n) J_peak)) ∧
        (∀ j ≤ EA.armLen n,
          let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
          DifferentiableOn ℂ (u_cut n i) (ball (0 : ℂ) R_t) ∧
          u_cut n i 0 = (0, 0) ∧
          (∀ x : ℝ, |x| < R_t → (u_cut n i x).1.im = 0 ∧ (u_cut n i x).2.im = 0)) ∧
        (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R_t,
          if EA.S.inwardFwd then
            centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j))
              (u_cut n (inwardDate (EA.S.o_ext n) true j) w) =
              u_cut n (inwardDate (EA.S.o_ext n) true (j + 1)) w
          else
            u_cut n (inwardDate (EA.S.o_ext n) false j) w =
              centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
                (u_cut n (inwardDate (EA.S.o_ext n) false (j + 1)) w)) ∧
        (∀ j ≤ EA.armLen n,
          let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
          let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
          deriv (u_cut n i) 0 =
            ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
              J_peak (EA.v_J n) (EA.d_J n) i)) ∧
        (∀ j : ℕ, K_M < j → j ≤ EA.armLen n →
          ∃ m_r : ℝ, M_cut < m_r ∧
            (∃ k_r, j ≤ k_r ∧ k_r ≤ EA.armLen n ∧
              m_r = EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_r)) ∧
            m_r - 2 - EA.C_adj * Real.log (2 + m_r) ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ∧
            let A_maj : ℝ := max (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr + 1
            let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
            let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
            let V₀ := centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n) J_peak (EA.v_J n) (EA.d_J n)
            ∀ w ∈ ball (0 : ℂ) R_t,
              norm2C (u_cut n i w) ≤
                2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) *
                  Real.exp (EA.H n i - 2 * m_r) * ‖w‖ ∧
              norm2C (u_cut n i w - w • ofReal2 (V₀ i)) ≤
                EA.C_tr * Real.exp 4 * (2 + m_r) ^ (EA.C_tr + 2 * EA.C_adj) *
                  Real.exp (EA.H n i - m_r) *
                  (‖w‖ * Real.exp (-m_r - 19 * EA.κ * m_r) +
                    4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * EA.κ * m_r) * ‖w‖))) ∧
      (∀ j : ℕ, ∃ B_j : ℝ, 0 ≤ B_j ∧ ∀ᶠ n in atTop,
        ∀ w ∈ ball (0 : ℂ) R_t, ‖u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w‖ ≤ B_j) := by
  have hMhalf_spec := (exists_half_log_cutoff (C_adj := EA.C_adj) (by linarith [EA.hCadj1])).choose_spec
  let A_maj : ℝ := max (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr + 1
  have hAmaj_pos : 0 < A_maj := by linarith [EA.hCtr1, le_max_right (4 * Real.sqrt 2 * EA.C_tr) EA.C_tr]
  have hP_nn : 0 ≤ A_maj + EA.C_tr + 2 * EA.C_adj := by have := EA.hCtr1; have := EA.hCadj1; positivity
  obtain ⟨C_bd, hCbd_pos, hCbd⟩ := exists_poly_exp_bound (P := A_maj) (c := 1) hAmaj_pos.le one_pos
  obtain ⟨C_p2, hCp2_pos, hCp2⟩ := exists_poly_exp_bound (P := A_maj + EA.C_tr + 2 * EA.C_adj) (c := 2) hP_nn (by norm_num)
  obtain ⟨K_M, hKM⟩ := EA.hend M_cut
  let R_in : ℝ := A_maj * C_bd * R_t + 1
  have hRin_pos : 0 < R_in := by positivity
  have hex_term : ∀ K : ℕ, _ := fun K => exists_terminal_outward_maps hC EA.S K R_in hRin_pos
  let Ψ : ℕ → ℕ → ℕ → ℂ × ℂ → ℂ × ℂ := fun K => (hex_term K).choose
  let R_out : ℕ → ℕ → ℝ := fun K => (hex_term K).choose_spec.choose
  have hΨ_spec : ∀ K : ℕ, _ := fun K => (hex_term K).choose_spec.choose_spec
  have hmo_ev := EA.harm_motion M_cut hM_arm
  let u_cut : ℕ → ℤ → ℂ → ℂ × ℂ := fun n i w =>
    if hne : Nonempty (DeepArmMotionOutput F (EA.S.ks n) (EA.S.orb n) (EA.H n)
        (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)) EA.S.inwardFwd (EA.armLen n) 0
        (EA.v_J n) (EA.d_J n) EA.κ EA.C_tr EA.C_adj M_cut) then
      let mo := Classical.choice hne
      let k_last := EA.armLen n - mo.idx (Fin.last mo.numBlocks)
      let j_int : ℤ := if EA.S.inwardFwd then i - EA.S.o_ext n else EA.S.o_ext n - i
      if 0 ≤ j_int ∧ j_int.toNat ≤ k_last then
        Ψ k_last n j_int.toNat (mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) w)
      else
        mo.u_arm i w
    else (0, 0)
  have hterm_all : ∀ᶠ n in atTop, ∀ K ∈ Finset.range (K_M + 1),
      (∀ j ≤ K, DifferentiableOn ℂ (Ψ K n j) (ball ((0 : ℂ), (0 : ℂ)) R_in)) ∧
      (∀ j ≤ K, Ψ K n j (0, 0) = (0, 0)) ∧
      (∀ j ≤ K, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ K n j ζ‖ < R_out K j) ∧
      (∀ j ≤ K, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
        (Ψ K n j (u, v)).1.im = 0 ∧ (Ψ K n j (u, v)).2.im = 0) ∧
      (∀ j < K, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (Ψ K n j ζ) =
            Ψ K n (j + 1) ζ
        else
          Ψ K n j ζ = centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
            (Ψ K n (j + 1) ζ)) := by
    rw [eventually_all_finset]; intro K _
    have hsp := hΨ_spec K
    have h1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (K + 1), DifferentiableOn ℂ (Ψ K n j) (ball (0, 0) R_in) := by
      rw [eventually_all_finset]; intro j hj; exact hsp.2.2.1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h2 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (K + 1), Ψ K n j (0, 0) = (0, 0) := by
      rw [eventually_all_finset]; intro j hj; exact hsp.2.2.2.2.1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h3 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (K + 1), ∀ ζ ∈ closedBall (0, 0) R_in, ‖Ψ K n j ζ‖ < R_out K j := by
      rw [eventually_all_finset]; intro j hj; exact hsp.2.2.2.2.2.1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h4 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (K + 1), ∀ u v : ℝ,
        ((u : ℂ), (v : ℂ)) ∈ closedBall (0, 0) R_in → (Ψ K n j (u, v)).1.im = 0 ∧ (Ψ K n j (u, v)).2.im = 0 := by
      rw [eventually_all_finset]; intro j hj; exact hsp.2.2.2.2.2.2.1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h5 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range K, ∀ ζ ∈ closedBall (0, 0) R_in,
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j)) (Ψ K n j ζ) =
            Ψ K n (j + 1) ζ
        else
          Ψ K n j ζ = centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
            (Ψ K n (j + 1) ζ) := by
      rw [eventually_all_finset]; intro j hj; exact hsp.2.2.2.2.2.2.2.2.1 j (Finset.mem_range.mp hj)
    filter_upwards [h1, h2, h3, h4, h5] with n hn1 hn2 hn3 hn4 hn5
    exact ⟨fun j hj => hn1 j (Finset.mem_range.mpr (by omega)),
      fun j hj => hn2 j (Finset.mem_range.mpr (by omega)),
      fun j hj => hn3 j (Finset.mem_range.mpr (by omega)),
      fun j hj => hn4 j (Finset.mem_range.mpr (by omega)),
      fun j hj => hn5 j (Finset.mem_range.mpr hj)⟩
  have hks_nhds : Tendsto EA.S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ EA.S.hks_lim (Eventually.of_forall EA.S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have harm_gt : ∀ᶠ n in atTop, K_M < EA.armLen n := EA.harmLen_top.eventually (eventually_gt_atTop K_M)
  have hmain : ∀ᶠ n in atTop,
      K_M < EA.armLen n ∧
      (∀ t ∈ ball (0 : ℂ) R_t,
        let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
        u_cut n J_peak t =
          t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
            J_peak (EA.v_J n) (EA.d_J n) J_peak)) ∧
      (∀ j ≤ EA.armLen n,
        let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
        DifferentiableOn ℂ (u_cut n i) (ball (0 : ℂ) R_t) ∧
        u_cut n i 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R_t → (u_cut n i x).1.im = 0 ∧ (u_cut n i x).2.im = 0)) ∧
      (∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R_t,
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j))
            (u_cut n (inwardDate (EA.S.o_ext n) true j) w) =
            u_cut n (inwardDate (EA.S.o_ext n) true (j + 1)) w
        else
          u_cut n (inwardDate (EA.S.o_ext n) false j) w =
            centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
              (u_cut n (inwardDate (EA.S.o_ext n) false (j + 1)) w)) ∧
      (∀ j ≤ EA.armLen n,
        let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
        let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
        deriv (u_cut n i) 0 =
          ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
            J_peak (EA.v_J n) (EA.d_J n) i)) ∧
      (∀ j : ℕ, K_M < j → j ≤ EA.armLen n →
        ∃ m_r : ℝ, M_cut < m_r ∧
          (∃ k_r, j ≤ k_r ∧ k_r ≤ EA.armLen n ∧
            m_r = EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_r)) ∧
          m_r - 2 - EA.C_adj * Real.log (2 + m_r) ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ∧
          let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
          let J_peak := inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)
          let V₀ := centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n) J_peak (EA.v_J n) (EA.d_J n)
          ∀ w ∈ ball (0 : ℂ) R_t,
            norm2C (u_cut n i w) ≤
              2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) *
                Real.exp (EA.H n i - 2 * m_r) * ‖w‖ ∧
            norm2C (u_cut n i w - w • ofReal2 (V₀ i)) ≤
              EA.C_tr * Real.exp 4 * (2 + m_r) ^ (EA.C_tr + 2 * EA.C_adj) *
                Real.exp (EA.H n i - m_r) *
                (‖w‖ * Real.exp (-m_r - 19 * EA.κ * m_r) +
                  4 * A_maj * (2 + m_r) ^ A_maj * Real.exp (-m_r - 24 * EA.κ * m_r) * ‖w‖)) ∧
      (∀ j ≤ K_M, ∀ w ∈ ball (0 : ℂ) R_t,
        ‖u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w‖ ≤
          (Finset.range (K_M + 1)).sup' ⟨K_M, Finset.mem_range.mpr (Nat.lt_succ_self K_M)⟩ (fun K => R_out K j) +
            2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 *
              Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) * R_t) := by
    filter_upwards [hmo_ev, harm_gt, hKM, hterm_all, hks_nhds.eventually hgerms, EA.S.horb_good, EA.hT_arm] with
      n hne harm_n hKM_n hterm_n hg_n hgd_n hT_n
    let mo := Classical.choice hne
    let s_last := Fin.last mo.numBlocks
    let idx_last := mo.idx s_last
    have hidx_last_le : idx_last ≤ EA.armLen n := mo.idx_le s_last
    let k_last := EA.armLen n - idx_last
    have hu_last_eq := inwardDate_from_peak (EA.S.o_ext n) EA.S.inwardFwd hidx_last_le
    have hk_last_le : k_last ≤ K_M := by
      rcases mo.last_stop with hfull | hlow
      · have : k_last = 0 := by dsimp only [k_last, idx_last, s_last]; omega
        omega
      · exact hKM_n k_last (Nat.sub_le _ _) (by rwa [← hu_last_eq])
    have hL_pos : 0 < mo.numBlocks := by
      by_contra hL0
      have h0 : mo.numBlocks = 0 := by omega
      have hidx0 : idx_last = 0 := by
        dsimp only [idx_last, s_last]
        have : Fin.last mo.numBlocks = 0 := Fin.ext (by simp [h0])
        rw [this, mo.idx_zero]
      have : k_last = EA.armLen n := by dsimp only [k_last]; omega
      omega
    let r_last : Fin mo.numBlocks := ⟨mo.numBlocks - 1, by omega⟩
    have hr_succ : r_last.succ = s_last := Fin.ext (by dsimp [r_last, s_last]; omega)
    have hm_prev_gt := mo.boundary_deep r_last
    have hm_last_ge : M_cut / 2 ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) := by
      have hdrop := (mo.boundary_drop r_last).1
      rw [hr_succ] at hdrop
      have hdrop' : EA.H n (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n) - (mo.idx r_last.castSucc : ℤ)
            else inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n) + (mo.idx r_last.castSucc : ℤ)) - 2 -
          EA.C_adj * Real.log (2 + EA.H n (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n) - (mo.idx r_last.castSucc : ℤ)
            else inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n) + (mo.idx r_last.castSucc : ℤ))) ≤
          EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) := by rwa [← hu_last_eq]
      have hhalf := hMhalf_spec.2 _ (le_trans hM_half hm_prev_gt.le)
      linarith
    have hm_last_nn : 0 ≤ EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) := by
      linarith [hMhalf_spec.1, hM_half]
    have hRt_last : R_t ≤ Real.exp (8 * EA.κ * EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last)) :=
      hRt_le.trans (Real.exp_le_exp.mpr (by nlinarith [EA.hκ]))
    have hbd_last := mo.boundary_bounds s_last
    rw [show (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n) - (mo.idx s_last : ℤ)
        else inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n) + (mo.idx s_last : ℤ)) =
        inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last from hu_last_eq] at hbd_last
    have hlast_in_Rin : ∀ w ∈ ball (0 : ℂ) R_t,
        mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) w ∈ ball ((0 : ℂ), (0 : ℂ)) R_in := by
      intro w hw
      have hw_lt : ‖w‖ < R_t := by rwa [mem_ball, dist_zero_right] at hw
      have hw_rad : w ∈ ball (0 : ℂ) (Real.exp (8 * EA.κ * EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last))) := by
        rw [mem_ball, dist_zero_right]; exact hw_lt.trans_le hRt_last
      have h2c := (hbd_last.2.2.2.1 w hw_rad).2
      have hpoly := hCbd _ hm_last_nn
      rw [show -(1 : ℝ) * EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) =
          -EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) by ring] at hpoly
      show dist (mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) w) (0 : ℂ × ℂ) < R_in
      rw [dist_zero_right]
      calc ‖mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) w‖
          ≤ A_maj * (2 + EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last)) ^ A_maj *
              Real.exp (-EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last)) * ‖w‖ :=
            (norm_le_norm2C _).trans h2c
        _ = A_maj * ((2 + EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last)) ^ A_maj *
              Real.exp (-EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last))) * ‖w‖ := by ring
        _ ≤ A_maj * C_bd * R_t :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpoly hAmaj_pos.le) hw_lt.le (norm_nonneg w) (by positivity)
        _ < R_in := by dsimp [R_in]; linarith
    have hterm_k := hterm_n k_last (Finset.mem_range.mpr (by omega))
    have hucut_le : ∀ j ≤ k_last, ∀ w,
        u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w =
          Ψ k_last n j (mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) w) := by
      intro j hj w
      have hj_int : (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
          else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) = (j : ℤ) := by
        cases EA.S.inwardFwd <;> simp [inwardDate]
      dsimp only [u_cut]; simp only [hne, ↓reduceDIte]
      change (if 0 ≤ (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
            else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ∧
          (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
            else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j).toNat ≤ k_last
        then Ψ k_last n (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
            else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j).toNat
            (mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) w)
        else mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w) = _
      rw [hj_int]; simp [hj]
    have hucut_ge : ∀ j : ℕ, k_last ≤ j → ∀ w,
        u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w =
          mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w := by
      intro j hj w
      by_cases hjeq : j = k_last
      · subst hjeq; rw [hucut_le k_last le_rfl w]; dsimp only [Ψ]; rw [(hΨ_spec k_last).2.1 n]; rfl
      · have hj_int : (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
            else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) = (j : ℤ) := by
          cases EA.S.inwardFwd <;> simp [inwardDate]
        dsimp only [u_cut]; simp only [hne, ↓reduceDIte]
        change (if 0 ≤ (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
              else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ∧
            (if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) EA.S.inwardFwd j - EA.S.o_ext n
              else EA.S.o_ext n - inwardDate (EA.S.o_ext n) EA.S.inwardFwd j).toNat ≤ k_last
          then _ else mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w) = _
        rw [hj_int]; have hnot : ¬ (j ≤ k_last) := by omega
        simp [hnot]
    have hpeak_n : ∀ t ∈ ball (0 : ℂ) R_t,
        u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)) t =
          t • ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
            (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)) (EA.v_J n) (EA.d_J n)
            (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n))) := fun t _ => by
      rw [hucut_ge (EA.armLen n) (by omega) t]; exact mo.u_arm_peak t
    have hbasic_n : ∀ j ≤ EA.armLen n,
        let i := inwardDate (EA.S.o_ext n) EA.S.inwardFwd j
        DifferentiableOn ℂ (u_cut n i) (ball (0 : ℂ) R_t) ∧
        u_cut n i 0 = (0, 0) ∧
        (∀ x : ℝ, |x| < R_t → (u_cut n i x).1.im = 0 ∧ (u_cut n i x).2.im = 0) := by
      intro j hj; dsimp only
      by_cases hjk : j ≤ k_last
      · have hfn : u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) =
            Ψ k_last n j ∘ mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) :=
          funext (hucut_le j hjk)
        rw [hfn]
        refine ⟨(hterm_k.1 j hjk).comp (hbd_last.2.1.mono (ball_subset_ball hRt_last)) hlast_in_Rin,
          by simp [hbd_last.1, hterm_k.2.1 j hjk], fun x hx => ?_⟩
        have hre := hbd_last.2.2.1 x (hx.trans_le hRt_last)
        have hmem_x : mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) (x : ℂ) ∈
            closedBall ((0 : ℂ), (0 : ℂ)) R_in :=
          ball_subset_closedBall (hlast_in_Rin (x : ℂ) (by rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]))
        have heq_x : mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) (x : ℂ) =
            (((mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) (x : ℂ)).1.re : ℂ),
             ((mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd k_last) (x : ℂ)).2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl hre.1) (Complex.ext rfl hre.2)
        dsimp only [Function.comp_apply]
        rw [heq_x]; exact hterm_k.2.2.2.1 j hjk _ _ (heq_x ▸ hmem_x)
      · push Not at hjk
        obtain ⟨_, _, _, _, _, hdiff, h0, hre, _⟩ := deep_block_covering_estimate
          EA.hκ EA.hCtr1 EA.hCadj1 hM_half hRt_le mo hL_pos hT_n hjk.le hj
        have hfn : u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) =
            mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) := funext (hucut_ge j hjk.le)
        rw [hfn]; exact ⟨hdiff, h0, hre⟩
    have hrec_n : ∀ j < EA.armLen n, ∀ w ∈ ball (0 : ℂ) R_t,
        if EA.S.inwardFwd then
          centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) true j))
            (u_cut n (inwardDate (EA.S.o_ext n) true j) w) =
            u_cut n (inwardDate (EA.S.o_ext n) true (j + 1)) w
        else
          u_cut n (inwardDate (EA.S.o_ext n) false j) w =
            centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n (inwardDate (EA.S.o_ext n) false (j + 1)))
              (u_cut n (inwardDate (EA.S.o_ext n) false (j + 1)) w) := by
      intro j hj w hw
      by_cases hjk : j < k_last
      · have hstep := hterm_k.2.2.2.2 j hjk _ (ball_subset_closedBall (hlast_in_Rin w hw))
        cases hf : EA.S.inwardFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        · rw [show u_cut n (inwardDate (EA.S.o_ext n) false j) w =
              Ψ k_last n j (mo.u_arm (inwardDate (EA.S.o_ext n) false k_last) w) from by simpa [hf] using hucut_le j hjk.le w,
            show u_cut n (inwardDate (EA.S.o_ext n) false (j + 1)) w =
              Ψ k_last n (j + 1) (mo.u_arm (inwardDate (EA.S.o_ext n) false k_last) w) from by simpa [hf] using hucut_le (j + 1) hjk w]
          exact hstep
        · rw [show u_cut n (inwardDate (EA.S.o_ext n) true j) w =
              Ψ k_last n j (mo.u_arm (inwardDate (EA.S.o_ext n) true k_last) w) from by simpa [hf] using hucut_le j hjk.le w,
            show u_cut n (inwardDate (EA.S.o_ext n) true (j + 1)) w =
              Ψ k_last n (j + 1) (mo.u_arm (inwardDate (EA.S.o_ext n) true k_last) w) from by simpa [hf] using hucut_le (j + 1) hjk w]
          exact hstep
      · push Not at hjk
        have hblock_pair : ∃ r : Fin mo.numBlocks,
            EA.armLen n - mo.idx r.succ ≤ j ∧ j + 1 ≤ EA.armLen n - mo.idx r.castSucc := by
          have hcast0 : (⟨0, hL_pos⟩ : Fin mo.numBlocks).castSucc = 0 := Fin.ext rfl
          let S_p : Finset (Fin mo.numBlocks) := Finset.univ.filter fun r => mo.idx r.castSucc < EA.armLen n - j
          have hSne : S_p.Nonempty := ⟨⟨0, hL_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hcast0, mo.idx_zero]; omega⟩⟩
          let r0 := S_p.max' hSne
          have hr0_lt : mo.idx r0.castSucc < EA.armLen n - j := (Finset.mem_filter.mp (Finset.max'_mem S_p hSne)).2
          have hr0_ge : EA.armLen n - j ≤ mo.idx r0.succ := by
            by_cases hlast : r0.val + 1 = mo.numBlocks
            · have hreq : r0.succ = s_last := Fin.ext (by simp [s_last, hlast])
              rw [hreq]; dsimp only [k_last, idx_last] at hjk hidx_last_le; omega
            · by_contra hlt; push Not at hlt
              let r1 : Fin mo.numBlocks := ⟨r0.val + 1, by omega⟩
              have : r1 ∈ S_p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              have hle := Finset.le_max' S_p r1 this
              have : r0.val + 1 ≤ r0.val := hle; omega
          have := mo.idx_le r0.succ; have := mo.idx_le r0.castSucc
          exact ⟨r0, by omega, by omega⟩
        obtain ⟨r0, h1, h2⟩ := hblock_pair
        have hu_r_eq := inwardDate_from_peak (EA.S.o_ext n) EA.S.inwardFwd (mo.idx_le r0.castSucc)
        have hu_n_eq := inwardDate_from_peak (EA.S.o_ext n) EA.S.inwardFwd (mo.idx_le r0.succ)
        have hm_r_gt : M_cut < EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n - mo.idx r0.castSucc)) := by
          have := mo.boundary_deep r0; rwa [hu_r_eq] at this
        have hRt_r : R_t ≤ Real.exp (8 * EA.κ * EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n - mo.idx r0.castSucc))) :=
          hRt_le.trans (Real.exp_le_exp.mpr (by nlinarith [EA.hκ, hm_r_gt, hMhalf_spec.1, hM_half]))
        have hw_r : w ∈ ball (0 : ℂ) (Real.exp (8 * EA.κ * EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n - mo.idx r0.castSucc)))) :=
          ball_subset_ball hRt_r hw
        have hblk2 := (mo.block_bounds r0).2
        rw [hu_r_eq, hu_n_eq] at hblk2
        cases hf : EA.S.inwardFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hblk2 hw_r ⊢
        · rw [show u_cut n (inwardDate (EA.S.o_ext n) false j) w = mo.u_arm (inwardDate (EA.S.o_ext n) false j) w from by simpa [hf] using hucut_ge j hjk w,
            show u_cut n (inwardDate (EA.S.o_ext n) false (j + 1)) w = mo.u_arm (inwardDate (EA.S.o_ext n) false (j + 1)) w from by simpa [hf] using hucut_ge (j + 1) (by omega) w]
          have hstep := (hblk2 (inwardDate (EA.S.o_ext n) false (j + 1))
            (le_trans (min_le_left _ _) (by simp [inwardDate]; omega))
            (lt_of_lt_of_le (by simp [inwardDate]; omega) (le_max_right _ _)) w hw_r).2
          rw [inwardDate_succ_false] at hstep; exact hstep
        · rw [show u_cut n (inwardDate (EA.S.o_ext n) true j) w = mo.u_arm (inwardDate (EA.S.o_ext n) true j) w from by simpa [hf] using hucut_ge j hjk w,
            show u_cut n (inwardDate (EA.S.o_ext n) true (j + 1)) w = mo.u_arm (inwardDate (EA.S.o_ext n) true (j + 1)) w from by simpa [hf] using hucut_ge (j + 1) (by omega) w]
          have hstep := (hblk2 (inwardDate (EA.S.o_ext n) true j)
            (le_trans (min_le_right _ _) (by simp [inwardDate]; omega))
            (lt_of_lt_of_le (by simp [inwardDate]; omega) (le_max_left _ _)) w hw_r).2
          rw [← inwardDate_succ_true] at hstep; exact hstep.symm
    have hderiv0_n : ∀ j ≤ EA.armLen n,
        deriv (u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) 0 =
          ofReal2 (centralVel (F.sec (EA.S.ks n)).returnDeriv (EA.S.orb n) (EA.H n)
            (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n)) (EA.v_J n) (EA.d_J n)
            (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) := by
      refine deriv_zero_eq_centralVel_of_arm_recurrence F hRt_pos
        (fun t => (hg_n.2.2.2.2.2 (EA.S.orb n t) (hgd_n t)).2.2.2.2.1) ?_
        hpeak_n (fun j hj => (hbasic_n j hj).1) (fun j hj => (hbasic_n j hj).2.1) hrec_n
      intro j _
      set t := if EA.S.inwardFwd then inwardDate (EA.S.o_ext n) true j else inwardDate (EA.S.o_ext n) false (j + 1)
      have hgz := hg_n.2.2.2.2.2 (EA.S.orb n t) (hgd_n t)
      obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
      have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec (EA.S.ks n)).stepBound (EA.S.orb n t))⁻¹ ^ 2 } :=
        isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
          ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
      have h0_in : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec (EA.S.ks n)).stepBound (EA.S.orb n t))⁻¹ ^ 2 } := by
        simp; exact sq_pos_of_pos (by linarith [hgz.2.2.2.2.2.2.1])
      have hev : centeredSectionLiftStep F (EA.S.ks n) (EA.S.orb n t) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] germFwd :=
        Filter.eventually_of_mem (hU_open.mem_nhds h0_in) fun ζ hζ => (hg_eq ζ hζ).symm
      exact ⟨(hg_d.differentiableAt (hU_open.mem_nhds h0_in)).congr_of_eventuallyEq hev,
        fderiv_centeredSectionLiftStep_zero F ⟨hgz.2.2.2.2.2.2.1, germFwd, hg_d, hg_eq, hg_fd⟩⟩
    refine ⟨harm_n, hpeak_n, hbasic_n, hrec_n, hderiv0_n, fun j hjK hjarm => ?_, fun j hj w hw => ?_⟩
    · obtain ⟨r, h2, hkr_le, hm_r_gt, hHj_ge, _, _, _, hbd_r⟩ := deep_block_covering_estimate
        EA.hκ EA.hCtr1 EA.hCadj1 hM_half hRt_le mo hL_pos hT_n (by dsimp only [k_last, idx_last, s_last] at hk_last_le; omega) hjarm
      refine ⟨EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n - mo.idx r.castSucc)),
        hm_r_gt, ⟨EA.armLen n - mo.idx r.castSucc, h2, hkr_le, rfl⟩, hHj_ge, fun w hw => ?_⟩
      rw [hucut_ge j (by omega) w]; exact hbd_r w hw
    · by_cases hjk : j ≤ k_last
      · rw [hucut_le j hjk w]
        have hlt := hterm_k.2.2.1 j hjk _ (ball_subset_closedBall (hlast_in_Rin w hw))
        have hsup : R_out k_last j ≤
            (Finset.range (K_M + 1)).sup' ⟨K_M, Finset.mem_range.mpr (Nat.lt_succ_self K_M)⟩ (fun K => R_out K j) :=
          Finset.le_sup' (f := fun K => R_out K j) (Finset.mem_range.mpr (by omega))
        have h2nn : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 *
            Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) * R_t := by
          have := EA.hCtr1; positivity
        linarith
      · push Not at hjk
        obtain ⟨r, _, _, hm_r_gt, _, _, _, _, hbd_r⟩ := deep_block_covering_estimate
          EA.hκ EA.hCtr1 EA.hCadj1 hM_half hRt_le mo hL_pos hT_n hjk.le (by omega)
        set m_r := EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd (EA.armLen n - mo.idx r.castSucc))
        have hmr_pos : 0 < m_r := by linarith [hMhalf_spec.1, hM_half]
        have hw_le : ‖w‖ ≤ R_t := (mem_ball_zero_iff.mp hw).le
        have hsup_nn : 0 ≤ (Finset.range (K_M + 1)).sup' ⟨K_M, Finset.mem_range.mpr (Nat.lt_succ_self K_M)⟩ (fun K => R_out K j) :=
          le_trans ((hΨ_spec K_M).1 j hj).le
            (Finset.le_sup' (f := fun K => R_out K j) (Finset.mem_range.mpr (Nat.lt_succ_self K_M)))
        rw [hucut_ge j hjk.le w]
        have h1 : norm2C (mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w) ≤
            2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 *
              Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) * R_t := by
          refine (hbd_r w hw).1.trans ?_
          rw [show Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) - 2 * m_r) =
              Real.exp (-2 * m_r) * Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) by
              rw [← Real.exp_add]; congr 1; ring]
          have hfac : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 4 := by have := EA.hCtr1; positivity
          have ha := mul_le_mul_of_nonneg_left (hCp2 m_r hmr_pos.le) hfac
          have hb := mul_le_mul_of_nonneg_right ha (Real.exp_pos (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j))).le
          have hc := mul_le_mul hb hw_le (norm_nonneg w) (by positivity)
          linarith
        linarith [norm_le_norm2C (mo.u_arm (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w)]
  refine ⟨u_cut, K_M, hmain.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1⟩, ?_⟩
  intro j
  have hHj_ev : ∀ᶠ n in atTop, EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) ≤ EA.h_lim j + 1 :=
    (EA.hH_lim j).eventually (Iic_mem_nhds (by linarith))
  have harm_j : ∀ᶠ n in atTop, j ≤ EA.armLen n := EA.harmLen_top.eventually (eventually_ge_atTop j)
  by_cases hjK : j ≤ K_M
  · refine ⟨(Finset.range (K_M + 1)).sup' ⟨K_M, Finset.mem_range.mpr (Nat.lt_succ_self K_M)⟩ (fun K => R_out K j) +
        2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 * Real.exp (EA.h_lim j + 1) * R_t, ?_, ?_⟩
    · have hsup_nn : 0 ≤ (Finset.range (K_M + 1)).sup' ⟨K_M, Finset.mem_range.mpr (Nat.lt_succ_self K_M)⟩ (fun K => R_out K j) :=
        le_trans ((hΨ_spec K_M).1 j hjK).le
          (Finset.le_sup' (f := fun K => R_out K j) (Finset.mem_range.mpr (Nat.lt_succ_self K_M)))
      have := EA.hCtr1; positivity
    · filter_upwards [hmain, hHj_ev] with n hn hHj w hw
      have h1 := hn.2.2.2.2.2.2 j hjK w hw
      have hfac : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 := by have := EA.hCtr1; positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hHj) hfac) hRt_pos.le
      linarith
  · push Not at hjK
    refine ⟨2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 * Real.exp (EA.h_lim j + 1) * R_t,
      by have := EA.hCtr1; positivity, ?_⟩
    filter_upwards [hmain, hHj_ev, harm_j] with n hn hHj hjarm w hw
    obtain ⟨m_r, hm_r_gt, _, _, hbd_r⟩ := hn.2.2.2.2.2.1 j hjK hjarm
    have hmr_pos : 0 < m_r := by linarith [hMhalf_spec.1, hM_half]
    have hw_le : ‖w‖ ≤ R_t := (mem_ball_zero_iff.mp hw).le
    calc ‖u_cut n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) w‖
        ≤ 2 * A_maj * EA.C_tr * Real.exp 4 * (2 + m_r) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) *
            Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) - 2 * m_r) * ‖w‖ :=
          (norm_le_norm2C _).trans (hbd_r w hw).1
      _ = 2 * A_maj * EA.C_tr * Real.exp 4 *
            ((2 + m_r) ^ (A_maj + EA.C_tr + 2 * EA.C_adj) * Real.exp (-2 * m_r)) *
            Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) * ‖w‖ := by
          rw [show Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j) - 2 * m_r) =
              Real.exp (-2 * m_r) * Real.exp (EA.H n (inwardDate (EA.S.o_ext n) EA.S.inwardFwd j)) by
              rw [← Real.exp_add]; congr 1; ring]; ring
      _ ≤ 2 * A_maj * EA.C_tr * Real.exp 4 * C_p2 * Real.exp (EA.h_lim j + 1) * R_t := by
          have hfac : 0 ≤ 2 * A_maj * EA.C_tr * Real.exp 4 := by have := EA.hCtr1; positivity
          have h1 := mul_le_mul_of_nonneg_left (hCp2 m_r hmr_pos.le) hfac
          have h2 := mul_le_mul h1 (Real.exp_le_exp.mpr hHj) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul h2 hw_le (norm_nonneg w) (by positivity)

end

end SmallParameterStandardMap.R22.Step2b2
