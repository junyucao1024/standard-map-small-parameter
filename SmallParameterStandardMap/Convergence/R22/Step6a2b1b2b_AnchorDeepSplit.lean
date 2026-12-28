module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1b2a_OuterShearHelpers

@[expose] public section

/-!
# R22 Step 6a2b1b2b: Anchor Outer Deep-Subchain Splitting (`R22` L111–115)

Constructs a single cutoff-fixed `DeepArmMotionOutput` split at `a_n` (`ext*_X`) and extracts:
1. the baseline deep subchain `(K_0, U_deep_0, L_deep_0)` from `a_n` to the outermost deep
   boundary `s_last` (`K_0 ≤ K_max0`), with low-coefficient and degree-`q` remainder bounds, and
2. for every deeper cutoff `M_L ∈ [M_cut_0, x_n / 100 - C_all]`, the re-split deep subchain
   `(K_L, U_deep_L, L_deep_L)` on the SAME `DeepArmMotionOutput` with height in `[M_L, 2 M_L]`
   and exponentially decaying degree-`q` remainder bound, sharing the exact `forwardChainCLM`
   dynamical relation along `u_ext`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Single-array worker: given a `DeepArmMotionOutput` on `[J, o]` split at `s_a` (`u s_a = a`),
builds the subchain shear `(U_ch, L_ch)` on `[s_a, s_end]` for any boundary `s_end ≥ s_a` above
`M_base`, matching `u_ext` and `forwardChainCLM`. -/
private lemma subchain_on_boundary_of_out {d_plus d_minus h_mult b : ℝ → ℝ}
    {C C_all lam W_const C_tr C_adj M_sh_cut C_cnt C_tail M_cut_0 M_base R x : ℝ} {q : ℕ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {h_base : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {eP eQ J a o : ℤ} {goNeg : Bool} {v_J : ℝ × ℝ}
    (hκ : 0 < (2 - lam) / 1000) (hR : 0 < R) (hMbase_sh : M_sh_cut ≤ M_base)
    (hMbase_8 : Real.log 8 / (15 * ((2 - lam) / 1000)) + 1 ≤ M_base)
    (hMbase_R : Real.log (R + 2) / ((2 - lam) / 1000) + 1 ≤ M_base)
    (hCcnt1 : 1 ≤ C_cnt) (hCall1 : 1 ≤ C_all) (hMcut0_pos : 0 < M_cut_0)
    (out : DeepArmMotionOutput F k orb (fun t => h_base t + x) J goNeg
      (J - o).natAbs (J - a).natAbs v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr C_adj M_cut_0)
    (s_a s_end : Fin (out.numBlocks + 1)) (hs_le : s_a.val ≤ s_end.val)
    (hord : if goNeg then o < a ∧ a < J else J < a ∧ a < o)
    (hsa_idx : out.idx s_a = (J - a).natAbs)
    (hH_sa_ub : h_base (if goNeg then J - (out.idx s_a : ℤ) else J + (out.idx s_a : ℤ)) + x ≤ x / 100 + C_all)
    (hH_sa_lb : M_cut_0 < h_base (if goNeg then J - (out.idx s_a : ℤ) else J + (out.idx s_a : ℤ)) + x)
    (hMlo : M_base ≤ h_base (if goNeg then J - (out.idx s_end : ℤ) else J + (out.idx s_end : ℤ)) + x)
    (hd_pos : 0 < det2 (e J) v_J)
    (hcons : IsConsistentSectionOrbit F k orb h_base e)
    (hret_bd : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_all) * (2 + (min (t - eP).natAbs (t - eQ).natAbs : ℝ)) ^ (2 * C_all))
    (hend_bd : ∀ t ∈ Set.Icc (min J o) (max J o),
      ((min (t - eP).natAbs (t - eQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_all - C_all ≤ 1 * (h_base t + x))
    (hsh_bd : ∀ j ≤ (J - o).natAbs, ∀ l ≤ j,
      h_base (if goNeg then J - (j : ℤ) else J + (j : ℤ)) + x ≤
        (2 - (2 - lam) / 24) * (h_base (if goNeg then J - (l : ℤ) else J + (l : ℤ)) + x) + 2 * C_all)
    (hgerm : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧
      (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧
      (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1) ∧ 0 < Bz)
    (hdP : HasScaleTransferDisks F k orb eP W_const C_all)
    (hdQ : HasScaleTransferDisks F k orb eQ W_const C_all)
    {u_ext : ℕ → ℂ → ℂ × ℂ}
    (hu_eq : ∀ j, (J - o).natAbs - out.idx (Fin.last out.numBlocks) ≤ j → j ≤ (J - o).natAbs →
      ∀ w ∈ ball (0 : ℂ) (R + 1), out.u_arm (inwardDate o goNeg j) w = u_ext j w)
    (hsubchain : ∀ (D_end : ℂ → ℂ × ℂ),
      let u (s : Fin (out.numBlocks + 1)) : ℤ := if goNeg then J - (out.idx s : ℤ) else J + (out.idx s : ℤ)
      let M_lo := h_base (u s_end) + x
      let M_hi := h_base (u s_a) + x
      let κ := (2 - lam) / 1000
      DifferentiableOn ℂ D_end (ball (0 : ℂ) (Real.exp (4 * κ * M_lo))) →
      (∀ y : ℝ, |y| < Real.exp (4 * κ * M_lo) → (D_end y).1.im = 0 ∧ (D_end y).2.im = 0) →
      (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * M_lo)),
        Step3.det2C (D_end t) (deriv (out.u_arm (u s_end)) t) = 1 ∧ norm2C (D_end t) ≤ 4 * Real.exp M_lo) →
      ∃ (L_blk : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_chain : ℂ → ℂ),
        DifferentiableOn ℂ U_chain (ball (0 : ℂ) (Real.exp (2 * κ * M_lo))) ∧
        (∀ y : ℝ, |y| < Real.exp (2 * κ * M_lo) → (U_chain y).im = 0) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
          IsFrameShearC (blockCompCLM (fun r' => L_blk r' t) (s_end.val - s_a.val))
            (if s_a.val = s_end.val then D_end t else eucCompC (deriv (out.u_arm (u s_a)) t))
            (deriv (out.u_arm (u s_a)) t) (D_end t) (deriv (out.u_arm (u s_end)) t) (U_chain t)) ∧
        (∀ r' : Fin (s_end.val - s_a.val), ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
          let u_r := u ⟨s_a.val + r'.val, by omega⟩
          let u_next := u ⟨s_a.val + r'.val + 1, by omega⟩
          ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
            let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
            let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
            (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
            (∀ i ∈ I_seg, DifferentiableOn ℂ (Φ i) U_disk) ∧
            (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
              ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
              Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
            ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
            (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)), Φ u_next (out.u_arm u_r w) = out.u_arm u_next w) ∧
            L_blk r'.val t = fderiv ℂ (Φ u_next) (out.u_arm u_r t)) ∧
        (∀ k_deg : ℕ, ‖iteratedDslope U_chain k_deg 0‖ ≤ C_cnt * (2 + M_hi) ^ 2 * 2 ^ k_deg * Real.exp (3 * M_hi)) ∧
        (∀ z ∈ closedBall (0 : ℂ) (R + 1),
          ‖taylorRemZero U_chain q z‖ ≤
            C_tail * (2 + M_lo) ^ 2 * (2 * ((R + 1) + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo))) :
    let u (s : Fin (out.numBlocks + 1)) : ℤ := if goNeg then J - (out.idx s : ℤ) else J + (out.idx s : ℤ)
    let K_end := (J - o).natAbs - out.idx s_end
    let k_a := (a - o).natAbs
    let M_lo := h_base (u s_end) + x
    let κ := (2 - lam) / 1000
    ∃ (U_ch : ℂ → ℂ) (L_ch : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      DifferentiableOn ℂ U_ch (ball (0 : ℂ) (R + 1)) ∧
      (∀ y : ℝ, |y| < R + 1 → (U_ch y).im = 0) ∧
      (∀ w ∈ ball (0 : ℂ) (R + 1),
        IsFrameShearC (L_ch w)
          (eucCompC (deriv (u_ext k_a) w)) (deriv (u_ext k_a) w)
          (eucCompC (deriv (u_ext K_end) w)) (deriv (u_ext K_end) w) (U_ch w) ∧
        (if goNeg then
          (forwardChainCLM F k orb o true u_ext K_end k_a w).comp (L_ch w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_ch w = forwardChainCLM F k orb o false u_ext K_end k_a w)) ∧
      (∀ k_deg : ℕ, ‖iteratedDslope U_ch k_deg 0‖ ≤
        C_cnt * (2 + (x / 100 + C_all)) ^ 2 * 2 ^ k_deg * Real.exp (3 * (x / 100 + C_all))) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R + 1),
        ‖taylorRemZero U_ch q z‖ ≤
          C_tail * (2 + M_lo) ^ 2 * (2 * (R + 2)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo)) := by
  intro u K_end k_a M_lo κ
  have _ := hMbase_sh; have _ := hCall1; have _ := hret_bd; have _ := hend_bd; have _ := hsh_bd
  have _ := hdP; have _ := hdQ
  have hJ_eq : J = inwardDate o goNeg (J - o).natAbs := by
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
      simp only [hgn, Bool.false_eq_true, ↓reduceIte, inwardDate] at hord ⊢ <;> omega
  have hka_eq : (J - o).natAbs - out.idx s_a = k_a := by
    rw [hsa_idx]; dsimp only [k_a]
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
      simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hdate_s : ∀ s : Fin (out.numBlocks + 1), u s = inwardDate o goNeg ((J - o).natAbs - out.idx s) := fun s => by
    dsimp only [u]; rw [← inwardDate_from_peak o goNeg (out.idx_le s), ← hJ_eq]
  have hR1_exp : R + 1 ≤ Real.exp (2 * κ * M_lo) := by
    have h1 : Real.log (R + 2) ≤ κ * M_lo := by
      have hdiv := (div_le_iff₀ hκ).mp (le_trans (by dsimp only [κ]; linarith only [hMbase_R] : Real.log (R + 2) / κ ≤ M_base) hMlo)
      dsimp only [κ, M_lo, u] at hdiv ⊢
      linarith only [hdiv]
    calc R + 1 ≤ R + 2 := by linarith only []
      _ = Real.exp (Real.log (R + 2)) := (Real.exp_log (by linarith only [hR])).symm
      _ ≤ Real.exp (2 * κ * M_lo) := Real.exp_le_exp.mpr (by nlinarith only [h1, Real.log_pos (by linarith only [hR] : (1 : ℝ) < R + 2)])
  have hD_end := eucCompC_on_deep_boundary_of_out hκ hcons ⟨x, fun _ => rfl⟩ hd_pos out s_end (by linarith only [hMbase_8, hMlo])
  obtain ⟨L_blk, U_ch, hUd, hUr, hsh, hΦ, hlow, hrem⟩ :=
    hsubchain (fun t => eucCompC (deriv (out.u_arm (u s_end)) t)) hD_end.1 hD_end.2.1 hD_end.2.2
  have hball_sub : ball (0 : ℂ) (R + 1) ⊆ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)) := ball_subset_ball hR1_exp
  have hderiv_eq : ∀ s : Fin (out.numBlocks + 1), ∀ w ∈ ball (0 : ℂ) (R + 1),
      deriv (out.u_arm (u s)) w = deriv (u_ext ((J - o).natAbs - out.idx s)) w := fun s w hw => by
    have hle : out.idx s ≤ out.idx (Fin.last out.numBlocks) := out.idx_strictMono.monotone (Fin.le_last s)
    have hev : out.u_arm (u s) =ᶠ[𝓝 w] u_ext ((J - o).natAbs - out.idx s) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz => by
        rw [hdate_s s]; exact hu_eq _ (by omega) (Nat.sub_le _ _) z hz
    exact hev.deriv_eq
  have hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂ := fun t => by
    obtain ⟨gF, gI, _, hg_eq, hg_inv, _, hBp⟩ := hgerm t
    set Bz := (F.sec k).stepBound (orb t)
    refine ⟨min Bz⁻¹ (2 * Bz ^ 2)⁻¹, lt_min (inv_pos.mpr hBp) (inv_pos.mpr (by positivity)),
      fun ζ₁ ζ₂ h1 h2 hst => ?_⟩
    have hm1 : (min Bz⁻¹ (2 * Bz ^ 2)⁻¹) ^ 2 ≤ Bz⁻¹ ^ 2 :=
      pow_le_pow_left₀ (le_min (inv_pos.mpr hBp).le (inv_pos.mpr (by positivity)).le) (min_le_left _ _) 2
    have hm2 : (min Bz⁻¹ (2 * Bz ^ 2)⁻¹) ^ 2 ≤ (2 * Bz ^ 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (le_min (inv_pos.mpr hBp).le (inv_pos.mpr (by positivity)).le) (min_le_right _ _) 2
    have h1' := hg_inv ζ₁ (lt_of_lt_of_le h1 hm2)
    have h2' := hg_inv ζ₂ (lt_of_lt_of_le h2 hm2)
    rw [hg_eq ζ₁ (lt_of_lt_of_le h1 hm1), hst, ← hg_eq ζ₂ (lt_of_lt_of_le h2 hm1), h2'] at h1'
    exact h1'.symm
  refine ⟨U_ch, fun w => blockCompCLM (fun r' => L_blk r' w) (s_end.val - s_a.val),
    hUd.mono hball_sub, fun y hy => hUr y (lt_of_lt_of_le hy hR1_exp), fun w hw => ?_, fun k_deg => ?_,
    fun z hz => by have h := hrem z hz; rwa [show (R + 1) + 1 = R + 2 by ring] at h⟩
  · have hsh_w := hsh w (hball_sub hw)
    have hsh_w' : IsFrameShearC (blockCompCLM (fun r' => L_blk r' w) (s_end.val - s_a.val))
        (eucCompC (deriv (out.u_arm (u s_a)) w)) (deriv (out.u_arm (u s_a)) w)
        (eucCompC (deriv (out.u_arm (u s_end)) w)) (deriv (out.u_arm (u s_end)) w) (U_ch w) := by
      by_cases heq : s_a.val = s_end.val
      · have hs_eq : s_a = s_end := Fin.ext heq; rw [hs_eq] at hsh_w ⊢; simpa only [↓reduceIte] using hsh_w
      · simpa only [heq, ↓reduceIte] using hsh_w
    rw [hderiv_eq s_a w hw, hka_eq, hderiv_eq s_end w hw] at hsh_w'
    refine ⟨hsh_w', ?_⟩
    have hrel := subchain_forwardChain_rel (F := F) (k := k) (orb := orb)
      (o_ext := o) (inwardFwd := goNeg) (armLen := (J - o).natAbs)
      (idx := fun m => if hm : m < out.numBlocks + 1 then out.idx ⟨m, hm⟩ else (J - o).natAbs)
      (fun r₁ r₂ hr12 => by
        split_ifs with h1 h2 h2
        · exact out.idx_strictMono.monotone (show (⟨r₁, h1⟩ : Fin _) ≤ ⟨r₂, h2⟩ from hr12)
        · exact out.idx_le _
        · omega
        · exact le_rfl)
      (fun m => by split_ifs with hm; exact out.idx_le _; exact le_rfl)
      hs_le (L_blk := fun r' => L_blk r' w) (u_ext := u_ext) (w := w)
      (fun r' hr' => by
        set sf : Fin (out.numBlocks + 1) := ⟨s_a.val + r', by omega⟩
        set sf1 : Fin (out.numBlocks + 1) := ⟨s_a.val + r' + 1, by omega⟩
        have hsf_lt : s_a.val + r' < out.numBlocks + 1 := by omega
        have hsf1_lt : s_a.val + r' + 1 < out.numBlocks + 1 := by omega
        simp only [hsf_lt, hsf1_lt, ↓reduceDIte]
        obtain ⟨rad, Φ, hΦ_id, hΦ_diff, hΦ_step, hu_in, hΦ_end, hL_eq⟩ := hΦ ⟨r', hr'⟩ w (hball_sub hw)
        set k_src := (J - o).natAbs - out.idx sf
        set k_dst := (J - o).natAbs - out.idx sf1
        have hk_le : k_dst ≤ k_src := Nat.sub_le_sub_left
          (out.idx_strictMono.monotone (show sf ≤ sf1 by change s_a.val + r' ≤ s_a.val + r' + 1; omega)) _
        have hK0_dst : (J - o).natAbs - out.idx (Fin.last out.numBlocks) ≤ k_dst :=
          Nat.sub_le_sub_left (out.idx_strictMono.monotone (Fin.le_last sf1)) _
        have hK0_src : (J - o).natAbs - out.idx (Fin.last out.numBlocks) ≤ k_src := le_trans hK0_dst hk_le
        have hu_sf : u sf = inwardDate o goNeg k_src := hdate_s sf
        have hu_sf1 : u sf1 = inwardDate o goNeg k_dst := hdate_s sf1
        have hL_eq' : L_blk r' w = fderiv ℂ (Φ (u sf1)) (out.u_arm (u sf) w) := hL_eq
        have hΦ_id' : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → Φ (u sf) ζ = ζ := hΦ_id
        have hΦ_diff' : ∀ i ∈ Finset.Icc (min (u sf) (u sf1)) (max (u sf) (u sf1)),
            DifferentiableOn ℂ (Φ i) { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 } := hΦ_diff
        have hΦ_step' : ∀ i : ℤ, min (u sf) (u sf1) ≤ i → i < max (u sf) (u sf1) →
            ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
              ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
              Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ) := hΦ_step
        have hu_in' : ‖(out.u_arm (u sf) w).1‖ ^ 2 + ‖(out.u_arm (u sf) w).2‖ ^ 2 < rad ^ 2 := hu_in
        have hΦ_all : ∀ i ∈ Finset.Icc (min (u sf) (u sf1)) (max (u sf) (u sf1)),
            Φ i (out.u_arm (u sf) w) = out.u_arm i w := by
          have hmin_eq : Φ (min (u sf) (u sf1)) (out.u_arm (u sf) w) = out.u_arm (min (u sf) (u sf1)) w := by
            rcases le_total (u sf) (u sf1) with hle | hle
            · rw [min_eq_left hle]; exact hΦ_id' _ hu_in'
            · rw [min_eq_right hle]; exact hΦ_end w (hball_sub hw)
          have hind : ∀ d : ℕ, min (u sf) (u sf1) + (d : ℤ) ≤ max (u sf) (u sf1) →
              Φ (min (u sf) (u sf1) + (d : ℤ)) (out.u_arm (u sf) w) = out.u_arm (min (u sf) (u sf1) + (d : ℤ)) w := by
            intro d; induction d with
            | zero => intro _; simpa using hmin_eq
            | succ d ih =>
              intro hd
              set i := min (u sf) (u sf1) + (d : ℤ)
              have hi_lt : i < max (u sf) (u sf1) := by dsimp [i]; omega
              have hmin := out.boundary_running_min s_end (out.idx sf)
                (out.idx_strictMono.monotone (show sf ≤ s_end by change s_a.val + r' ≤ s_end.val; omega))
              have hlog_pos : 0 < Real.log (R + 2) := Real.log_pos (by linarith only [hR])
              have hdiv_pos : 0 < Real.log (R + 2) / ((2 - lam) / 1000) := div_pos hlog_pos hκ
              have hMlo_pos : 0 < M_lo := by linarith only [hMbase_R, hMlo, hdiv_pos]
              have hrad_le : 2 * κ * M_lo ≤ 8 * ((2 - lam) / 1000) * (h_base (u sf) + x) := by
                dsimp only [κ, M_lo, u] at hMlo_pos ⊢; nlinarith only [hκ, hmin, hMlo_pos]
              have h_br0 : ∀ j : ℤ, min (u sf) (u sf1) ≤ j → j < max (u sf) (u sf1) →
                  ∀ t ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (h_base (u sf) + x))),
                    ‖(out.u_arm j t).1‖ ^ 2 + ‖(out.u_arm j t).2‖ ^ 2 < ((F.sec k).stepBound (orb j))⁻¹ ^ 2 ∧
                    out.u_arm (j + 1) t = centeredSectionLiftStep F k (orb j) (out.u_arm j t) :=
                (out.block_bounds ⟨s_a.val + r', by omega⟩).2
              have h_br := h_br0 i (by dsimp [i]; omega) hi_lt w
                (ball_subset_ball (hR1_exp.trans (Real.exp_le_exp.mpr hrad_le)) hw)
              have hstep_Φ := (hΦ_step' i (by dsimp [i]; omega) hi_lt _ hu_in').2
              rw [show min (u sf) (u sf1) + ((d + 1 : ℕ) : ℤ) = i + 1 by dsimp [i]; omega,
                hstep_Φ, ih (by dsimp [i]; omega)]
              exact h_br.2.symm
          intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have h := hind (i - min (u sf) (u sf1)).toNat (by omega)
          rwa [show min (u sf) (u sf1) + ((i - min (u sf) (u sf1)).toNat : ℤ) = i by omega] at h
        have hL_rew : L_blk r' w = fderiv ℂ (Φ (inwardDate o goNeg k_dst)) (u_ext k_src w) := by
          rw [hL_eq', hu_sf1, hu_sf, hu_eq k_src hK0_src (Nat.sub_le _ _) w hw]
        have hblk := block_forwardChain_rel (u_ext := u_ext) (w := w) hk_le
          (fun i => let ⟨gF, _, hg_d, hg_eq, _, _, _⟩ := hgerm i; ⟨gF, hg_d, hg_eq⟩)
          (fun ζ hζ => hu_sf ▸ hΦ_id' ζ hζ)
          (fun i hi => by rw [← hu_sf, ← hu_sf1] at hi; exact hΦ_diff' i hi)
          (fun i hi1 hi2 ζ hζ => by rw [← hu_sf, ← hu_sf1] at hi1 hi2; exact hΦ_step' i hi1 hi2 ζ hζ)
          (by rwa [← hu_eq k_src hK0_src (Nat.sub_le _ _) w hw, ← hu_sf])
          (fun j hj1 hj2 => by
            have hmem : inwardDate o goNeg j ∈ Finset.Icc (min (u sf) (u sf1)) (max (u sf) (u sf1)) := by
              rw [hu_sf, hu_sf1, Finset.mem_Icc]
              cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
            rw [← hu_eq k_src hK0_src (Nat.sub_le _ _) w hw, ← hu_sf, hΦ_all _ hmem]
            exact hu_eq j (le_trans hK0_dst hj1) (le_trans hj2 (Nat.sub_le _ _)) w hw)
        rw [hL_rew]
        by_cases hg : goNeg = true
        · simpa only [hg, ↓reduceIte] using hblk
        · have hgf : goNeg = false := Bool.eq_false_iff.mpr hg
          simpa only [hgf, Bool.false_eq_true, ↓reduceIte] using hblk)
    simp only [s_a.isLt, s_end.isLt, ↓reduceDIte, hka_eq] at hrel
    exact hrel
  · refine (hlow k_deg).trans ?_
    have h1 : 0 ≤ 2 + (h_base (u s_a) + x) := by linarith only [hH_sa_lb, hMcut0_pos]
    have hsq : (2 + (h_base (u s_a) + x)) ^ 2 ≤ (2 + (x / 100 + C_all)) ^ 2 :=
      pow_le_pow_left₀ h1 (by linarith only [hH_sa_ub]) 2
    have hexp : Real.exp (3 * (h_base (u s_a) + x)) ≤ Real.exp (3 * (x / 100 + C_all)) :=
      Real.exp_le_exp.mpr (by linarith only [hH_sa_ub])
    exact mul_le_mul (by gcongr) hexp (Real.exp_pos _).le (by positivity)

/-- Bundled deep-subchain splitting data along an anchor outer arm `[a_n, o_n]` on a single
`DeepArmMotionOutput` at fixed cutoff `M_cut_0`. -/
theorem anchor_deep_split_data {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    (EA : ExteriorArmSeq F)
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
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ}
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
    {q : ℕ} (hqκ : 3 < ((q + 1 : ℕ) : ℝ) * ((2 - T.lam) / 1000))
    {R : ℝ} (hR : 0 < R) :
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let o_n : ℕ → ℤ := fun n => if isP then T.extP_x n r c ω else T.extQ_x n r c ω
    let k_a : ℕ → ℕ := fun n => (a_n n - o_n n).natAbs
    let κ : ℝ := (2 - T.lam) / 1000
    ∃ (M_cut_0 C_cnt C_tail C_all : ℝ) (K_max0 : ℕ),
      2 ≤ M_cut_0 ∧ 1 ≤ C_cnt ∧ 1 ≤ C_tail ∧ 1 ≤ C_all ∧
      ∀ᶠ n in atTop,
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
                    Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_L))) := by
  intro a_n o_n k_a κ
  set J_n : ℕ → ℤ := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
  set v_n : ℕ → ℝ × ℝ := fun n => if isP then T.axisP n ω else T.axisQ n ω
  set d_n : ℕ → ℝ := fun n => det2 (T.mainVec n r c ω (J_n n)) (v_n n)
  set goNeg : Bool := if isP then T.pOnLeft else !T.pOnLeft
  have hκ : 0 < κ := by dsimp [κ]; linarith [T.lam_lt_two]
  obtain ⟨C_tr, C_adj, M_arm, C_B, hCtr1, hCadj1, hMarm2, hCB_sp, hsplit⟩ :=
    split_outer_arm_motion T hω hr hc isP
  obtain ⟨C_B', _, n₀, hCB', _, hlaw⟩ := hω.array_laws
  set C_all := max C_B C_B'
  have hCall : 1 ≤ C_all := le_trans hCB_sp (le_max_left _ _)
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  obtain ⟨M_sh_cut, C_cnt, C_tail, hMsh4, hCcnt1, hCtail1, hsubchain⟩ :=
    deepArm_subchain_shear_data (C_s := 2 * C_all) (C_e := C_all) (K_end := 1) (C_sh := 2 * C_all)
      (lam := T.lam) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (m_disk_cut := C_all)
      (C_tr := C_tr) (C_adj := C_adj) (q := q)
      (by linarith) hCall le_rfl (by linarith) T.lam_ge_one T.lam_lt_two hW1 hCtr1 hCadj1 hqκ
  obtain ⟨M_half, hMhalf2, hhalf⟩ := exists_half_log_cutoff (C_adj := C_adj) (by linarith)
  set M_base : ℝ := max M_sh_cut (max (C_all + 1) (max (Real.log 8 / (15 * κ) + 1) (Real.log (R + 2) / κ + 1)))
  set M_cut_0 : ℝ := max M_arm (max M_half (2 * M_base))
  have hMcut0_arm : M_arm ≤ M_cut_0 := le_max_left _ _
  have hMcut0_half : M_half ≤ M_cut_0 := (le_max_left _ _).trans (le_max_right _ _)
  have hMcut0_base : 2 * M_base ≤ M_cut_0 := (le_max_right _ _).trans (le_max_right _ _)
  have hMbase_sh : M_sh_cut ≤ M_base := le_max_left _ _
  have hMbase_CB : C_all + 1 ≤ M_base := (le_max_left _ _).trans (le_max_right _ _)
  have hMbase_8 : Real.log 8 / (15 * κ) + 1 ≤ M_base :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMbase_R : Real.log (R + 2) / κ + 1 ≤ M_base :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨K_max0, hKend0⟩ := EA.hend M_cut_0
  have hks_nhds : Tendsto EA.S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ EA.S.hks_lim (Eventually.of_forall EA.S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  refine ⟨M_cut_0, C_cnt, C_tail, C_all, K_max0, le_trans hMarm2 hMcut0_arm, hCcnt1, hCtail1, hCall, ?_⟩
  filter_upwards [hsplit M_cut_0 hMcut0_arm, eventually_ge_atTop n₀,
    (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop (100 * (M_cut_0 + C_all + 1))),
    hks_nhds.eventually hgerms, hks_nhds.eventually F.sectionLiftStep_holo_det_one.1, hKend0,
    harm_full (R + 1) (by linarith)] with n hsp hn hx hg hdet1 hK0 ha
  obtain ⟨out, s_a, hsa_idx, hsa_date, hsa_H⟩ := hsp
  have hL := hlaw n hn
  have hrc := hL.2.2.2.2.2.2.2.2.2 r hr c hc
  have hcons := hrc.1; have hord := hrc.2.2.1
  have hord_arm : (if goNeg then o_n n < a_n n ∧ a_n n < J_n n else J_n n < a_n n ∧ a_n n < o_n n) ∧
      min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ min (J_n n) (o_n n) ∧
      max (J_n n) (o_n n) ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by
    dsimp only [J_n, a_n, o_n, goNeg]
    rcases Bool.eq_false_or_eq_true isP with hi | hi <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hi, hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hCB'_le : C_B' ≤ C_all := le_max_right _ _
  have hho_bd : |T.mainH n r c ω (o_n n) + T.x_off n ω| ≤ C_all := by
    have h1 : |T.mainH n r c ω (o_n n) + T.x_off n ω| ≤ C_B' := by
      dsimp only [o_n]; cases isP
      exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact h1.trans hCB'_le
  have hd_pos : 0 < d_n n := by
    have h1 : 1 / Real.sqrt 2 ≤ d_n n := by
      dsimp only [d_n, J_n, v_n]; cases isP; exact hrc.2.2.2.2.2.2.1; exact hrc.2.2.2.2.2.1
    linarith [div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)]
  have hmin_o : ∀ s : ℤ, min (J_n n) (o_n n) ≤ s → s ≤ max (J_n n) (o_n n) →
      T.mainH n r c ω (o_n n) ≤ T.mainH n r c ω s := by
    dsimp only [J_n, o_n]; cases isP
    exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgerm_n : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧
      (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧
      (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1) ∧ 0 < Bz := fun t => by
    rw [hEA_ks] at hg hdet1
    have hgz := hg.2.2.2.2.2 (T.mainOrb n r c ω t) (hcons.2 t).1
    obtain ⟨germFwd, germInv, hg_d, _, hg_eq, _, _, hg_inv, _, _, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hd_step := hdet1 (T.mainOrb n r c ω t) (hcons.2 t).1
    refine ⟨germFwd, germInv, hg_d, hg_eq, fun ζ hζ => (hg_inv ζ hζ).2.1, fun ζ hζ => ?_,
      lt_of_lt_of_le zero_lt_two hgz.2.2.2.2.2.2.1⟩
    set U_r : Set (ℂ × ℂ) := { η | ‖η.1‖ ^ 2 + ‖η.2‖ ^ 2 < ((F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t))⁻¹ ^ 2 }
    have hUr_open : IsOpen U_r :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hev : germFwd =ᶠ[𝓝 ζ] centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t) :=
      Filter.eventually_of_mem (hUr_open.mem_nhds hζ) fun η hη => hg_eq η hη
    have hfd_eq : fderiv ℂ germFwd ζ = fderiv ℂ (centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t)) ζ :=
      hev.fderiv_eq
    have h1 := hd_step ζ hζ
    dsimp only [cJacDet] at h1 ⊢
    rwa [hfd_eq]
  have hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t) ζ₁ =
        centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t) ζ₂ → ζ₁ = ζ₂ := fun t => by
    obtain ⟨gF, gI, _, hg_eq, hg_inv, _, hBp⟩ := hgerm_n t
    set Bz := (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t)
    refine ⟨min Bz⁻¹ (2 * Bz ^ 2)⁻¹, lt_min (inv_pos.mpr hBp) (inv_pos.mpr (by positivity)),
      fun ζ₁ ζ₂ h1 h2 hst => ?_⟩
    have hm1 : (min Bz⁻¹ (2 * Bz ^ 2)⁻¹) ^ 2 ≤ Bz⁻¹ ^ 2 :=
      pow_le_pow_left₀ (le_min (inv_pos.mpr hBp).le (inv_pos.mpr (by positivity)).le) (min_le_left _ _) 2
    have hm2 : (min Bz⁻¹ (2 * Bz ^ 2)⁻¹) ^ 2 ≤ (2 * Bz ^ 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (le_min (inv_pos.mpr hBp).le (inv_pos.mpr (by positivity)).le) (min_le_right _ _) 2
    have h1' := hg_inv ζ₁ (lt_of_lt_of_le h1 hm2)
    have h2' := hg_inv ζ₂ (lt_of_lt_of_le h2 hm2)
    rw [hg_eq ζ₁ (lt_of_lt_of_le h1 hm1), hst, ← hg_eq ζ₂ (lt_of_lt_of_le h2 hm1), h2'] at h1'
    exact h1'.symm
  have hret_bd : ∀ t : ℤ, eucOpNorm ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω t)) ≤
      (2 * C_all) * (2 + (min (t - T.extP_x n r c ω).natAbs (t - T.extQ_x n r c ω).natAbs : ℝ)) ^ (2 * C_all) := fun t => by
    refine (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans ?_
    have hs := (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).1
    have hmn : (0 : ℝ) ≤ min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) :=
      le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + min _ _) (by linarith only [hCB'_le, hCall] : C_B' ≤ 2 * C_all)
    calc 2 * (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t)
        ≤ (2 * C_all) * (2 + min _ _) ^ C_B' := by nlinarith only [hs, hCB'_le, Real.rpow_nonneg (by linarith only [hmn] : (0 : ℝ) ≤ 2 + min _ _) C_B']
      _ ≤ (2 * C_all) * (2 + min _ _) ^ (2 * C_all) := mul_le_mul_of_nonneg_left hpow (by linarith only [hCall])
  have hend_bd : ∀ t ∈ Set.Icc (min (J_n n) (o_n n)) (max (J_n n) (o_n n)),
      ((min (t - T.extP_x n r c ω).natAbs (t - T.extQ_x n r c ω).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_all - C_all ≤
        1 * (T.mainH n r c ω t + T.x_off n ω) := fun t ht => by
    simp only [Set.mem_Icc] at ht
    have hend := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
      (by omega) (by omega)
    have hdiv : ((min (t - T.extP_x n r c ω).natAbs (t - T.extQ_x n r c ω).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_all ≤
        ((min (t - T.extP_x n r c ω).natAbs (t - T.extQ_x n r c ω).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B' :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by linarith only [hCB']) hCB'_le
    linarith only [hend, hdiv, hCB'_le]
  have hsh_bd : ∀ j ≤ (J_n n - o_n n).natAbs, ∀ l ≤ j,
      T.mainH n r c ω (if goNeg then J_n n - (j : ℤ) else J_n n + (j : ℤ)) + T.x_off n ω ≤
        (2 - (2 - T.lam) / 24) * (T.mainH n r c ω (if goNeg then J_n n - (l : ℤ) else J_n n + (l : ℤ)) + T.x_off n ω) +
          2 * C_all := fun j hj l hl => by
    set dj := if goNeg then J_n n - (j : ℤ) else J_n n + (j : ℤ)
    set dl := if goNeg then J_n n - (l : ℤ) else J_n n + (l : ℤ)
    have hdj : min (J_n n) (o_n n) ≤ dj ∧ dj ≤ max (J_n n) (o_n n) := by
      dsimp only [dj]; rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
        simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
    have hdl : min (J_n n) dj ≤ dl ∧ dl ≤ max (J_n n) dj := by
      dsimp only [dj, dl]; rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
        simp only [hgn, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hdl_o : min (J_n n) (o_n n) ≤ dl ∧ dl ≤ max (J_n n) (o_n n) := by
      dsimp only [dl]; rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
        simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
    have hsh : T.x_off n ω + T.mainH n r c ω dj ≤ T.lam * (T.x_off n ω + T.mainH n r c ω dl) + C_B' := by
      dsimp only [J_n, o_n] at hdj hdl
      rcases Bool.eq_false_or_eq_true isP with hi | hi
      · simp only [hi, ↓reduceIte] at hdj hdl
        exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj (by omega) (by omega)).2 dl hdl.1 hdl.2
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hdj hdl
        exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj (by omega) (by omega)).2 dl hdl.1 hdl.2
    have hlb : -C_all ≤ T.mainH n r c ω dl + T.x_off n ω := by
      linarith only [hmin_o dl hdl_o.1 hdl_o.2, neg_abs_le (T.mainH n r c ω (o_n n) + T.x_off n ω), hho_bd]
    have hlam_lt : T.lam ≤ 2 - (2 - T.lam) / 24 := by linarith only [T.lam_lt_two]
    nlinarith only [hsh, hlb, hlam_lt, hCB'_le, hCall, T.lam_ge_one, T.lam_lt_two]
  have hdP : HasScaleTransferDisks F (ks (T.sub n)) (T.mainOrb n r c ω) (T.extP_x n r c ω) ((M_idx + 1 : ℕ) : ℝ) C_all :=
    fun k_m hk t => hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k_m (hCB'_le.trans hk) t
  have hdQ : HasScaleTransferDisks F (ks (T.sub n)) (T.mainOrb n r c ω) (T.extQ_x n r c ω) ((M_idx + 1 : ℕ) : ℝ) C_all :=
    fun k_m hk t => hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k_m (hCB'_le.trans hk) t
  set s_last := Fin.last out.numBlocks
  set u : Fin (out.numBlocks + 1) → ℤ := fun s => if goNeg then J_n n - (out.idx s : ℤ) else J_n n + (out.idx s : ℤ)
  have hJ_eq : J_n n = inwardDate (o_n n) goNeg (J_n n - o_n n).natAbs := by
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
      simp only [hgn, Bool.false_eq_true, ↓reduceIte, inwardDate] at hord_arm ⊢ <;> omega
  have ho_eq : (if goNeg then J_n n - ((J_n n - o_n n).natAbs : ℤ) else J_n n + ((J_n n - o_n n).natAbs : ℤ)) = o_n n := by
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
      simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
  have hH_sa_lb : T.x_off n ω / 100 - C_all ≤ T.mainH n r c ω (u s_a) + T.x_off n ω := by
    rw [show u s_a = a_n n from hsa_date]
    linarith only [neg_abs_le (T.mainH n r c ω (a_n n) + T.x_off n ω - T.x_off n ω / 100), hsa_H, le_max_left C_B C_B']
  have hH_sa_ub : T.mainH n r c ω (u s_a) + T.x_off n ω ≤ T.x_off n ω / 100 + C_all := by
    rw [show u s_a = a_n n from hsa_date]
    linarith only [le_abs_self (T.mainH n r c ω (a_n n) + T.x_off n ω - T.x_off n ω / 100), hsa_H, le_max_left C_B C_B']
  have hH_sa : M_cut_0 < T.mainH n r c ω (u s_a) + T.x_off n ω := by linarith only [hH_sa_lb, hx]
  have hH_last_le : T.mainH n r c ω (u s_last) + T.x_off n ω ≤ M_cut_0 := by
    rcases out.last_stop with hlast_arm | hlast_le
    · have hu_o : u s_last = o_n n := by dsimp only [u, s_last]; rw [hlast_arm]; exact ho_eq
      rw [hu_o]; linarith only [le_abs_self (T.mainH n r c ω (o_n n) + T.x_off n ω), hho_bd, hMbase_CB, hMcut0_base, hCall]
    · exact hlast_le
  have hnum_pos : 0 < out.numBlocks := by
    by_contra h0; push Not at h0
    have hsame : s_a = s_last := Fin.ext (by omega)
    rw [hsame] at hH_sa; linarith only [hH_sa, hH_last_le]
  have hH_last_ge : M_base ≤ T.mainH n r c ω (u s_last) + T.x_off n ω := by
    let br : Fin out.numBlocks := ⟨out.numBlocks - 1, by omega⟩
    have hbr_succ : br.succ = s_last := Fin.ext (by simp [br, s_last]; omega)
    have hdeep := out.boundary_deep br
    have hdrop := (out.boundary_drop br).1
    rw [hbr_succ] at hdrop
    have hh := hhalf _ (le_trans hMcut0_half hdeep.le)
    linarith only [hdeep, hdrop, hh, hMcut0_base]
  set K_0 := (J_n n - o_n n).natAbs - out.idx s_last
  have hdate_s : ∀ s : Fin (out.numBlocks + 1),
      u s = inwardDate (o_n n) goNeg ((J_n n - o_n n).natAbs - out.idx s) := fun s => by
    dsimp only [u]; rw [← inwardDate_from_peak (o_n n) goNeg (out.idx_le s), ← hJ_eq]
  have hka_sub : (J_n n - o_n n).natAbs - (J_n n - a_n n).natAbs = k_a n := by
    dsimp only [k_a]
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
      simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
  have hK0_le_ka : K_0 ≤ k_a n := by
    have hle : out.idx s_a ≤ out.idx s_last := out.idx_strictMono.monotone (Fin.le_last s_a)
    rw [hsa_idx] at hle; rw [← hka_sub]; exact Nat.sub_le_sub_left hle _
  have hK0_le_max : K_0 ≤ K_max0 := by
    have h1 := hK0 K_0 (by rw [hEA_arm]; exact Nat.sub_le _ _)
    rw [hEA_H, hEA_o, hEA_fwd, ← hdate_s s_last] at h1; exact h1 hH_last_le
  have hR4 : R + 1 ≤ Real.exp (4 * κ * (T.mainH n r c ω (u s_last) + T.x_off n ω)) := by
    have h1 : Real.log (R + 2) ≤ κ * (T.mainH n r c ω (u s_last) + T.x_off n ω) := by
      have hdiv := (div_le_iff₀ hκ).mp (le_trans (by linarith only [hMbase_R]) hH_last_ge)
      linarith only [hdiv]
    calc R + 1 ≤ R + 2 := by linarith
      _ = Real.exp (Real.log (R + 2)) := (Real.exp_log (by linarith only [hR])).symm
      _ ≤ Real.exp (4 * κ * (T.mainH n r c ω (u s_last) + T.x_off n ω)) :=
        Real.exp_le_exp.mpr (by nlinarith only [h1, Real.log_pos (by linarith only [hR] : (1 : ℝ) < R + 2)])
  have hu_eq : ∀ j, K_0 ≤ j → j ≤ (J_n n - o_n n).natAbs →
      ∀ w ∈ ball (0 : ℂ) (R + 1), out.u_arm (inwardDate (o_n n) goNeg j) w = u_ext n j w := by
    have hgen : ∀ (J' : ℤ) (d' : ℝ)
        (out' : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
          (fun t => T.mainH n r c ω t + T.x_off n ω) J' goNeg
          (J_n n - o_n n).natAbs (J_n n - a_n n).natAbs (v_n n) d' κ C_tr C_adj M_cut_0),
        J' = inwardDate (o_n n) goNeg (J_n n - o_n n).natAbs →
        d' = d_n n →
        0 < out'.numBlocks →
        0 ≤ T.mainH n r c ω (inwardDate (o_n n) goNeg ((J_n n - o_n n).natAbs - out'.idx (Fin.last out'.numBlocks))) + T.x_off n ω →
        R + 1 ≤ Real.exp (4 * κ * (T.mainH n r c ω (inwardDate (o_n n) goNeg ((J_n n - o_n n).natAbs - out'.idx (Fin.last out'.numBlocks))) + T.x_off n ω)) →
        ∀ j, (J_n n - o_n n).natAbs - out'.idx (Fin.last out'.numBlocks) ≤ j → j ≤ (J_n n - o_n n).natAbs →
          ∀ w ∈ ball (0 : ℂ) (R + 1), out'.u_arm (inwardDate (o_n n) goNeg j) w = u_ext n j w := by
      intro J' d' out' hJe hd' hnp hH0 hR4'
      subst hJe; subst hd'
      exact out_u_arm_eq_u_ext (R_arm := R + 1) hκ (by linarith only [hR]) out' hnp hH0 hR4' hstep_inj
        (by rw [hEA_ks, hEA_orb, hEA_o, hEA_fwd, hEA_H, hEA_arm, hEA_v, hEA_d] at ha; exact ha.1)
        (fun j hj => by rw [hEA_arm] at ha; exact ⟨(ha.2.1 j hj).1, (ha.2.1 j hj).2.1⟩)
        (fun j hj w hw => by rw [hEA_ks, hEA_orb, hEA_o, hEA_fwd, hEA_arm] at ha; exact ha.2.2 j hj w hw)
    exact hgen (J_n n) (d_n n) out hJ_eq rfl hnum_pos
      (by rw [← hdate_s s_last]; linarith only [hH_last_ge, hMbase_CB, hCall])
      (by rw [← hdate_s s_last]; exact hR4)
  have hmk_sub : ∀ s_end : Fin (out.numBlocks + 1), s_a.val ≤ s_end.val →
      M_base ≤ T.mainH n r c ω (u s_end) + T.x_off n ω → _ := fun s_end hs_le hMlo =>
    subchain_on_boundary_of_out hκ hR hMbase_sh hMbase_8 hMbase_R hCcnt1 hCall (by linarith only [hMarm2, hMcut0_arm])
      out s_a s_end hs_le hord_arm.1 hsa_idx hH_sa_ub hH_sa hMlo hd_pos hcons hret_bd hend_bd hsh_bd
      hgerm_n hdP hdQ hu_eq (fun D_end hDd hDr hDb => by
        have hR2_le : (R + 1) + 1 ≤ Real.exp (κ * (T.mainH n r c ω (u s_end) + T.x_off n ω)) := by
          have h1 : Real.log (R + 2) ≤ κ * (T.mainH n r c ω (u s_end) + T.x_off n ω) := by
            have hdiv := (div_le_iff₀ hκ).mp (le_trans (by linarith only [hMbase_R]) hMlo)
            linarith only [hdiv]
          rw [show (R + 1) + 1 = R + 2 by ring]
          simpa [Real.exp_log (by linarith only [hR] : (0 : ℝ) < R + 2)] using Real.exp_le_exp.mpr h1
        obtain ⟨L_blk, U_ch, h1, h2, h3, h4, h5, h6⟩ :=
          hsubchain F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainH n r c ω)
            (fun t => T.mainH n r c ω t + T.x_off n ω) (T.mainVec n r c ω) (T.extP_x n r c ω)
            (T.extQ_x n r c ω) (J_n n) goNeg (J_n n - o_n n).natAbs (J_n n - a_n n).natAbs (v_n n)
            M_cut_0 (R + 1) out s_a s_end hs_le (hMbase_sh.trans hMlo) (by linarith only [hR]) hR2_le
            hd_pos hcons ⟨T.x_off n ω, fun _ => rfl⟩ (fun t _ => hret_bd t)
            (fun t ht => by rw [ho_eq] at ht; exact hend_bd t ht) hsh_bd
            (fun t => let ⟨gF, gI, a1, a2, a3, a4, _⟩ := hgerm_n t; ⟨gF, gI, a1, a2, a3, a4⟩)
            hdP hdQ D_end hDd hDr hDb
        exact ⟨L_blk, U_ch, h1, h2, h3, h4, h5, fun z hz => (h6 z hz).1⟩)
  obtain ⟨U_deep_0, L_deep_0, hU0d, hU0r, hU0sh, hU0low, hU0rem⟩ :=
    hmk_sub s_last (Fin.le_last s_a) hH_last_ge
  refine ⟨K_0, U_deep_0, L_deep_0, hK0_le_max, hK0_le_ka, hU0d, hU0r,
    fun w hw => by rw [hEA_ks, hEA_orb, hEA_o, hEA_fwd]; exact hU0sh w hw, hU0low, fun z hz => ?_, ?_⟩
  · refine (hU0rem z hz).trans ?_
    have hsq : (2 + (T.mainH n r c ω (u s_last) + T.x_off n ω)) ^ 2 ≤ (2 + M_cut_0) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hH_last_ge, hMbase_CB, hCall]) (by linarith only [hH_last_le]) 2
    have hexp : Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * (T.mainH n r c ω (u s_last) + T.x_off n ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp only [κ]; linarith only [hqκ]) (by linarith only [hH_last_ge, hMbase_CB, hCall]))
    calc C_tail * (2 + (T.mainH n r c ω (u s_last) + T.x_off n ω)) ^ 2 * (2 * (R + 2)) ^ (q + 1) *
            Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * (T.mainH n r c ω (u s_last) + T.x_off n ω))
        ≤ C_tail * (2 + M_cut_0) ^ 2 * (2 * (R + 2)) ^ (q + 1) * 1 :=
          mul_le_mul (by gcongr) hexp (Real.exp_pos _).le (by positivity)
      _ = C_tail * (2 + M_cut_0) ^ 2 * (2 * (R + 2)) ^ (q + 1) := mul_one _
  · intro M_L hML_ge hML_le
    obtain ⟨s_L, hsa_sL, hsL_ge, hsL_le⟩ :=
      exists_split_boundary_at_height out s_a
        (fun m hm => by linarith only [hhalf m (le_trans hMcut0_half (hML_ge.trans hm))])
        (le_trans hML_le (by exact hH_sa_lb)) (by exact hH_last_le)
    have hsL_base : M_base ≤ T.mainH n r c ω (u s_L) + T.x_off n ω := le_trans (by linarith only [hMcut0_base, hMbase_CB, hCall]) (hML_ge.trans hsL_ge)
    obtain ⟨U_deep_L, L_deep_L, hULd, _, hULsh, _, hULrem⟩ := hmk_sub s_L hsa_sL hsL_base
    set K_L := (J_n n - o_n n).natAbs - out.idx s_L
    refine ⟨K_L, U_deep_L, L_deep_L, ?_, by rw [hEA_arm]; exact Nat.sub_le _ _,
      by rw [hEA_H, hEA_o, hEA_fwd, ← hdate_s s_L]; exact hsL_ge,
      by rw [hEA_H, hEA_o, hEA_fwd, ← hdate_s s_L]; exact hsL_le,
      hULd, fun w hw => by rw [hEA_ks, hEA_orb, hEA_o, hEA_fwd]; exact hULsh w hw, fun z hz => ?_⟩
    · have hle : out.idx s_a ≤ out.idx s_L := out.idx_strictMono.monotone hsa_sL
      rw [hsa_idx] at hle; rw [← hka_sub]; exact Nat.sub_le_sub_left hle _
    · refine (hULrem z hz).trans ?_
      have hsL_le2 : T.mainH n r c ω (u s_L) + T.x_off n ω ≤ 2 * M_L := by
        have : max M_cut_0 (2 * M_L) = 2 * M_L := max_eq_right (by linarith only [hML_ge, hMarm2, hMcut0_arm])
        rwa [this] at hsL_le
      have hsq : (2 + (T.mainH n r c ω (u s_L) + T.x_off n ω)) ^ 2 ≤ 4 * (2 + M_L) ^ 2 := by
        have h1 : (2 + (T.mainH n r c ω (u s_L) + T.x_off n ω)) ^ 2 ≤ (2 + 2 * M_L) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hsL_base, hMbase_CB, hCall]) (by linarith only [hsL_le2]) 2
        nlinarith only [h1, hML_ge, hMarm2, hMcut0_arm]
      have hexp : Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * (T.mainH n r c ω (u s_L) + T.x_off n ω)) ≤
          Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsL_ge (by dsimp only [κ]; linarith only [hqκ]))
      calc C_tail * (2 + (T.mainH n r c ω (u s_L) + T.x_off n ω)) ^ 2 * (2 * (R + 2)) ^ (q + 1) *
              Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * (T.mainH n r c ω (u s_L) + T.x_off n ω))
          ≤ C_tail * (4 * (2 + M_L) ^ 2) * (2 * (R + 2)) ^ (q + 1) *
              Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_L) :=
            mul_le_mul (by gcongr) hexp (Real.exp_pos _).le (by positivity)
        _ = 4 * C_tail * (2 + M_L) ^ 2 * (2 * (R + 2)) ^ (q + 1) *
              Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_L) := by ring

end

end SmallParameterStandardMap.R22.Step6
