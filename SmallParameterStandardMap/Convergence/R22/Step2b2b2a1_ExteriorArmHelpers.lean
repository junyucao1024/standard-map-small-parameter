module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b2b1b_CanonicalMatch

@[expose] public section

/-!
# R22 Step 2b2b2a1: Exterior Arm Sequence & Analytic Helpers (`R22` L99)

Defines the bundled exterior arm sequence `ExteriorArmSeq` and foundational helpers for cutoff
gluing and full-sequence convergence:
1. `norm_le_norm2C`, `matAppComplex_ofReal2`, `centeredSectionLiftStep_inj_of_good`.
2. `deriv_zero_eq_centralVel_of_arm_recurrence`: exact initial derivative along any holomorphic
   arm family satisfying the `centeredSectionLiftStep` recurrence from `J_peak`.
3. `exists_poly_exp_bound` & `exists_half_log_cutoff`: polynomial-exponential and log cutoffs.
4. `inwardDate_from_peak` & `exists_covering_block`: arm indexing helpers.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

lemma norm_le_norm2C (z : ℂ × ℂ) : ‖z‖ ≤ norm2C z := by
  rw [Prod.norm_def, norm2C]
  refine max_le ?_ ?_
  · calc ‖z.1‖ = Real.sqrt (‖z.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z.2‖])
  · calc ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z.1‖])

lemma matAppComplex_ofReal2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppComplex M (ofReal2 v) = ofReal2 (matApp M v) := by
  unfold matAppComplex matApp ofReal2; ext <;> simp

/-- Local injectivity of `centeredSectionLiftStep` from `F.analytic_germs` (`germInv ∘ germFwd = id`). -/
lemma centeredSectionLiftStep_inj_of_good {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {z : Torus}
    (hstep : 2 ≤ (F.sec k).stepBound z)
    (hgerm : ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 →
        germFwd ζ = centeredSectionLiftStep F k z ζ) ∧
      (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * (F.sec k).stepBound z ^ 2)⁻¹ ^ 2 →
        germInv (germFwd ζ) = ζ)) :
    ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
      ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k z ζ₁ = centeredSectionLiftStep F k z ζ₂ → ζ₁ = ζ₂ := by
  obtain ⟨germFwd, germInv, hfwd, hinv⟩ := hgerm
  set Bz := (F.sec k).stepBound z
  have hBz : 0 < Bz := by linarith
  have hr2_pos : 0 < (2 * Bz ^ 2)⁻¹ := by positivity
  have hr2_le : (2 * Bz ^ 2)⁻¹ ≤ Bz⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hBz]; nlinarith
  refine ⟨(2 * Bz ^ 2)⁻¹, hr2_pos, fun ζ₁ ζ₂ h1 h2 heq => ?_⟩
  have h1r : ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < Bz⁻¹ ^ 2 :=
    h1.trans_le (pow_le_pow_left₀ hr2_pos.le hr2_le 2)
  have h2r : ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < Bz⁻¹ ^ 2 :=
    h2.trans_le (pow_le_pow_left₀ hr2_pos.le hr2_le 2)
  rw [← hinv ζ₁ h1, ← hinv ζ₂ h2, hfwd ζ₁ h1r, hfwd ζ₂ h2r, heq]

/-- Exact initial derivative `deriv (u (inwardDate j)) 0 = ofReal2 (V₀ (inwardDate j))` along any
holomorphic arm family satisfying the exact `centeredSectionLiftStep` recurrence from `J_peak`. -/
lemma deriv_zero_eq_centralVel_of_arm_recurrence {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {o_ext : ℤ} {inwardFwd : Bool} {armLen : ℕ} {v_J : ℝ × ℝ} {d_J R : ℝ}
    (hR : 0 < R)
    (hdet : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1)
    (hdiff_step : ∀ j < armLen,
      let t := if inwardFwd then inwardDate o_ext true j else inwardDate o_ext false (j + 1)
      DifferentiableAt ℂ (centeredSectionLiftStep F k (orb t)) (0, 0) ∧
      ∀ w : ℂ × ℂ, fderiv ℂ (centeredSectionLiftStep F k (orb t)) (0, 0) w =
        matAppComplex ((F.sec k).returnDeriv (orb t)) w)
    {u : ℤ → ℂ → ℂ × ℂ}
    (hu_peak : ∀ t ∈ ball (0 : ℂ) R,
      let J_peak := inwardDate o_ext inwardFwd armLen
      u J_peak t = t • ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J J_peak))
    (hu_diff : ∀ j ≤ armLen, DifferentiableOn ℂ (u (inwardDate o_ext inwardFwd j)) (ball (0 : ℂ) R))
    (hu0 : ∀ j ≤ armLen, u (inwardDate o_ext inwardFwd j) 0 = (0, 0))
    (hu_rec : ∀ j < armLen, ∀ w ∈ ball (0 : ℂ) R,
      if inwardFwd then
        centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (u (inwardDate o_ext true j) w) =
          u (inwardDate o_ext true (j + 1)) w
      else
        u (inwardDate o_ext false j) w =
          centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))) (u (inwardDate o_ext false (j + 1)) w)) :
    ∀ j ≤ armLen,
      let J_peak := inwardDate o_ext inwardFwd armLen
      deriv (u (inwardDate o_ext inwardFwd j)) 0 =
        ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J (inwardDate o_ext inwardFwd j)) := by
  let J_peak := inwardDate o_ext inwardFwd armLen
  let V₀ := centralVel (F.sec k).returnDeriv orb H J_peak v_J d_J
  have hind : ∀ d ≤ armLen,
      deriv (u (inwardDate o_ext inwardFwd (armLen - d))) 0 =
        ofReal2 (V₀ (inwardDate o_ext inwardFwd (armLen - d))) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hev : u J_peak =ᶠ[𝓝 (0 : ℂ)] fun t => t • ofReal2 (V₀ J_peak) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) hu_peak
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun t : ℂ => t • ofReal2 (V₀ J_peak)) (ofReal2 (V₀ J_peak)) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (ofReal2 (V₀ J_peak))
      exact hlin.deriv
    | succ d ih =>
      intro hd
      set j := armLen - (d + 1)
      have hj : j < armLen := by omega
      have hj1 : j + 1 = armLen - d := by omega
      have hnext : deriv (u (inwardDate o_ext inwardFwd (j + 1))) 0 =
          ofReal2 (V₀ (inwardDate o_ext inwardFwd (j + 1))) := by
        rw [hj1]; exact ih (by omega)
      cases inwardFwd
      · have hds_pair := hdiff_step j hj
        simp only [Bool.false_eq_true, ↓reduceIte] at hds_pair
        have hd_j1 : HasDerivAt (u (inwardDate o_ext false (j + 1)))
            (deriv (u (inwardDate o_ext false (j + 1))) 0) 0 :=
          ((hu_diff (j + 1) hj).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
        have h0 : u (inwardDate o_ext false (j + 1)) 0 = (0, 0) := hu0 (j + 1) hj
        have hcomp : HasDerivAt (fun w => centeredSectionLiftStep F k
              (orb (inwardDate o_ext false (j + 1))) (u (inwardDate o_ext false (j + 1)) w))
            (fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1)))) (0, 0)
              (deriv (u (inwardDate o_ext false (j + 1))) 0)) 0 := by
          have hfd_at : HasFDerivAt (centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))))
              (fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1)))) (0, 0))
              (u (inwardDate o_ext false (j + 1)) 0) := by
            rw [h0]; exact hds_pair.1.hasFDerivAt
          simpa only [Function.comp_def] using hfd_at.comp_hasDerivAt 0 hd_j1
        have hev : u (inwardDate o_ext false j) =ᶠ[𝓝 (0 : ℂ)]
            fun w => centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1)))
              (u (inwardDate o_ext false (j + 1)) w) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) fun w hw => by
            have := hu_rec j hj w hw; simpa only [Bool.false_eq_true, ↓reduceIte] using this
        rw [hev.deriv_eq, hcomp.deriv, hds_pair.2, hnext, matAppComplex_ofReal2]
        congr 1
        have htr : transferMat (F.sec k).returnDeriv orb (inwardDate o_ext false (j + 1))
              (inwardDate o_ext false j) =
            (F.sec k).returnDeriv (orb (inwardDate o_ext false (j + 1))) := by
          rw [← inwardDate_succ_false o_ext j]; simp [transferMat, forwardTransfer]
        rw [← htr]; exact centralVel_transport hdet _ _
      · have hds_pair := hdiff_step j hj
        simp only [↓reduceIte] at hds_pair
        have hd_j : HasDerivAt (u (inwardDate o_ext true j))
            (deriv (u (inwardDate o_ext true j)) 0) 0 :=
          ((hu_diff j hj.le).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
        have h0 : u (inwardDate o_ext true j) 0 = (0, 0) := hu0 j hj.le
        have hcomp : HasDerivAt (fun w => centeredSectionLiftStep F k
              (orb (inwardDate o_ext true j)) (u (inwardDate o_ext true j) w))
            (fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true j))) (0, 0)
              (deriv (u (inwardDate o_ext true j)) 0)) 0 := by
          have hfd_at : HasFDerivAt (centeredSectionLiftStep F k (orb (inwardDate o_ext true j)))
              (fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true j))) (0, 0))
              (u (inwardDate o_ext true j) 0) := by
            rw [h0]; exact hds_pair.1.hasFDerivAt
          simpa only [Function.comp_def] using hfd_at.comp_hasDerivAt 0 hd_j
        have hev : (fun w => centeredSectionLiftStep F k (orb (inwardDate o_ext true j))
              (u (inwardDate o_ext true j) w)) =ᶠ[𝓝 (0 : ℂ)] u (inwardDate o_ext true (j + 1)) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) fun w hw => by
            have := hu_rec j hj w hw; simpa only [↓reduceIte] using this
        have hrel : matAppComplex ((F.sec k).returnDeriv (orb (inwardDate o_ext true j)))
              (deriv (u (inwardDate o_ext true j)) 0) =
            ofReal2 (V₀ (inwardDate o_ext true (j + 1))) := by
          rw [← hds_pair.2, ← hcomp.deriv, hev.deriv_eq]; exact hnext
        set A := (F.sec k).returnDeriv (orb (inwardDate o_ext true j))
        have hinvA : A⁻¹ * A = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num))
        calc deriv (u (inwardDate o_ext true j)) 0
            = matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) (deriv (u (inwardDate o_ext true j)) 0) :=
              (matAppComplex_one _).symm
          _ = matAppComplex (A⁻¹ * A) (deriv (u (inwardDate o_ext true j)) 0) := by rw [hinvA]
          _ = matAppComplex A⁻¹ (matAppComplex A (deriv (u (inwardDate o_ext true j)) 0)) :=
              matAppComplex_mul _ _ _
          _ = matAppComplex A⁻¹ (ofReal2 (V₀ (inwardDate o_ext true (j + 1)))) := by rw [hrel]
          _ = ofReal2 (matApp A⁻¹ (V₀ (inwardDate o_ext true (j + 1)))) := matAppComplex_ofReal2 _ _
          _ = ofReal2 (V₀ (inwardDate o_ext true j)) := by
              congr 1
              have htr : transferMat (F.sec k).returnDeriv orb (inwardDate o_ext true (j + 1))
                    (inwardDate o_ext true j) = A⁻¹ := by
                rw [inwardDate_succ_true o_ext j]; simp [transferMat, forwardTransfer, A]
              rw [← htr]; exact centralVel_transport hdet _ _
  intro j hj
  have h := hind (armLen - j) (Nat.sub_le armLen j)
  rwa [Nat.sub_sub_self hj] at h

/-- Universal bound on `(2 + m)^P * exp (-c * m)` for `m ≥ 0` (`c > 0`, `P ≥ 0`). -/
lemma exists_poly_exp_bound {P c : ℝ} (_hP : 0 ≤ P) (hc : 0 < c) :
    ∃ C_p > 0, ∀ m : ℝ, 0 ≤ m → (2 + m) ^ P * Real.exp (-c * m) ≤ C_p := by
  have hlim : Tendsto (fun m : ℝ => (2 + m) ^ P * Real.exp (-c * m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ P * Real.exp (-x)) atTop (𝓝 0) :=
      (isLittleO_rpow_exp_atTop (s := P)).tendsto_div_nhds_zero.congr fun x => by
        rw [div_eq_mul_inv, Real.exp_neg]
    have h1 : Tendsto (fun u : ℝ => u ^ P * Real.exp (-c * u)) atTop (𝓝 0) := by
      have hsc : Tendsto (fun u : ℝ => (c * u) ^ P * Real.exp (-(c * u))) atTop (𝓝 0) :=
        h0.comp (Tendsto.const_mul_atTop hc tendsto_id)
      have hrew : (fun u : ℝ => u ^ P * Real.exp (-c * u)) =ᶠ[atTop]
          (fun u : ℝ => c ^ (-P) * ((c * u) ^ P * Real.exp (-(c * u)))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [Real.mul_rpow hc.le hu.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel,
          Real.rpow_zero, one_mul, neg_mul]
      simpa using (hsc.const_mul (c ^ (-P))).congr' hrew.symm
    have hcomp := h1.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    have hrew : (fun m : ℝ => (2 + m) ^ P * Real.exp (-c * m)) =
        fun m : ℝ => Real.exp (2 * c) * ((2 + m) ^ P * Real.exp (-c * (2 + m))) := by
      funext m; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hrew]; simpa using hcomp.const_mul (Real.exp (2 * c))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  set M := max M₀ 0
  have hcont : ContinuousOn (fun m : ℝ => (2 + m) ^ P * Real.exp (-c * m)) (Icc 0 M) :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun m hm => Or.inl (by dsimp; linarith [hm.1])).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B 1 + 1, by linarith [le_max_right B 1], fun m hm => ?_⟩
  by_cases hle : m ≤ M
  · have h := hB m ⟨hm, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    linarith [le_max_left B 1]
  · have hlt : M₀ ≤ m := le_trans (le_max_left _ _) (le_of_not_ge hle)
    linarith [hM₀ m hlt, le_max_right B 1]

/-- Threshold `M_half ≥ 2` above which `2 + C_adj * log (2 + m) ≤ m / 2`. -/
lemma exists_half_log_cutoff {C_adj : ℝ} (_hCadj : 0 ≤ C_adj) :
    ∃ M_half : ℝ, 2 ≤ M_half ∧ ∀ m : ℝ, M_half ≤ m → 2 + C_adj * Real.log (2 + m) ≤ m / 2 := by
  have hlim : Tendsto (fun m : ℝ => (2 + C_adj * Real.log (2 + m)) / m) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog2 : Tendsto (fun m : ℝ => Real.log (2 + m) / m) atTop (𝓝 0) := by
      have hcomp := hlog.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
      have hrat : Tendsto (fun m : ℝ => (2 + m) / m) atTop (𝓝 1) := by
        have : (fun m : ℝ => (2 + m) / m) =ᶠ[atTop] fun m : ℝ => 2 / m + 1 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; field_simp [hm.ne']
        simpa using (tendsto_const_nhds.div_atTop tendsto_id |>.add tendsto_const_nhds).congr' this.symm
      have hmul := hcomp.mul hrat
      simp only [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      dsimp only [Function.comp_apply, id_eq]; field_simp [hm.ne', (show (2 : ℝ) + m ≠ 0 by linarith)]
    have h2 : Tendsto (fun m : ℝ => 2 / m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hsum := h2.add (hlog2.const_mul C_adj)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; field_simp [hm.ne']
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max M₀ 2, le_max_right _ _, fun m hm => ?_⟩
  have hm_pos : 0 < m := by linarith [le_max_right M₀ 2]
  have h1 := hM₀ m (le_trans (le_max_left _ _) hm)
  exact ((div_lt_iff₀ hm_pos).mp h1).le.trans (by linarith)

/-- Bundled exterior converging arm sequence with limiting canonical stable curve data and
deep-arm holomorphic motions (`R22` L99–107). -/
structure ExteriorArmSeq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) where
  S : ConvergingExteriorSeq F
  A : ℝ
  χ : ℝ
  hχ : 0 < χ
  d : SineSchedule
  i_sched : Fin d.period
  hK : ∀ j : ℕ, A * d.entry ((i_sched.val : ℤ) + j).natAbs =
    2 * Real.pi * (sheetD S.D_plus S.D_minus
      (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀
        (if S.inwardFwd then j else j + 1)).1 / |S.s₀|)
  E_ang : ℝ × ℝ
  Y_ang : ℝ × ℝ
  hreg : let z_lift := if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀)
    IsScheduleRegular A d (i_sched, radianLiftProj z_lift) E_ang Y_ang χ
  hbr : (inwardFrame S.s₀ S.inwardFwd).det * det2 E_ang Y_ang = 1
  C_canon : CanonicalStableCurve A d (i_sched.val : ℤ)
    (if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀))
    E_ang Y_ang (inwardFrame S.s₀ S.inwardFwd).det
  huniq_canon : ∀ C' : CanonicalStableCurve A d (i_sched.val : ℤ)
    (if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀))
    E_ang Y_ang (inwardFrame S.s₀ S.inwardFwd).det,
    ∀ (i : ℤ) (t : ℝ), C'.Γ i t = C_canon.Γ i t
  himm : ∀ t : ℝ, deriv (C_canon.Γ 0) t ≠ (0, 0)
  armLen : ℕ → ℕ
  harmLen_top : Tendsto armLen atTop atTop
  H : ℕ → ℤ → ℝ
  h_lim : ℕ → ℝ
  hH_lim : ∀ j : ℕ, Tendsto (fun n => H n (inwardDate (S.o_ext n) S.inwardFwd j)) atTop (𝓝 (h_lim j))
  hχ_lim : Tendsto (fun j : ℕ => h_lim j / (j : ℝ)) atTop (𝓝 χ)
  hE_norm_lim : ∃ C_E > 0, ∀ j : ℕ,
    norm2 (matApp (inwardFrame S.s₀ S.inwardFwd)
      (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j
        (if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀))) E_ang)) ≤
      C_E * Real.exp (h_lim j)
  hend : ∀ M : ℝ, ∃ K_M : ℕ, ∀ᶠ n in atTop, ∀ k ≤ armLen n,
    H n (inwardDate (S.o_ext n) S.inwardFwd k) ≤ M → k ≤ K_M
  v_J : ℕ → ℝ × ℝ
  d_J : ℕ → ℝ
  κ : ℝ
  C_tr : ℝ
  C_adj : ℝ
  M_arm_cut : ℝ
  hκ : 0 < κ
  hCtr1 : 1 ≤ C_tr
  hCadj1 : 1 ≤ C_adj
  hdet_V0 : Tendsto (fun n =>
    let J_peak := inwardDate (S.o_ext n) S.inwardFwd (armLen n)
    det2 (matApp (inwardFrame S.s₀ S.inwardFwd) E_ang)
      (centralVel (F.sec (S.ks n)).returnDeriv (S.orb n) (H n) J_peak (v_J n) (d_J n) (S.o_ext n)))
    atTop (𝓝 1)
  hT_arm : ∀ᶠ n in atTop, ∀ (j₁ j₂ : ℕ) (m : ℝ), j₁ ≤ j₂ → j₂ ≤ armLen n →
    (∀ k, j₁ ≤ k → k ≤ j₂ → m ≤ H n (inwardDate (S.o_ext n) S.inwardFwd k)) →
    ∀ a b : ℕ, j₁ ≤ a → a ≤ j₂ → j₁ ≤ b → b ≤ j₂ →
      eucOpNorm (transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
        (inwardDate (S.o_ext n) S.inwardFwd a) (inwardDate (S.o_ext n) S.inwardFwd b)) ≤
        C_tr * (2 + |m|) ^ C_tr *
          Real.exp (H n (inwardDate (S.o_ext n) S.inwardFwd a) +
            H n (inwardDate (S.o_ext n) S.inwardFwd b) - 2 * m)
  harm_motion : ∀ M_cut ≥ M_arm_cut, ∀ᶠ n in atTop,
    Nonempty (DeepArmMotionOutput F (S.ks n) (S.orb n) (H n)
      (inwardDate (S.o_ext n) S.inwardFwd (armLen n)) S.inwardFwd (armLen n) 0
      (v_J n) (d_J n) κ C_tr C_adj M_cut)

lemma inwardDate_from_peak (o_ext : ℤ) (inwardFwd : Bool) {armLen idx : ℕ}
    (hidx : idx ≤ armLen) :
    (if inwardFwd then inwardDate o_ext inwardFwd armLen - (idx : ℤ)
      else inwardDate o_ext inwardFwd armLen + (idx : ℤ)) =
      inwardDate o_ext inwardFwd (armLen - idx) := by
  cases inwardFwd <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma exists_covering_block {L : ℕ} {idx : Fin (L + 1) → ℕ}
    (h0 : idx 0 = 0) (_hsmono : StrictMono idx) {p : ℕ} (hp : p ≤ idx (Fin.last L)) (hL : 0 < L) :
    ∃ r : Fin L, idx r.castSucc ≤ p ∧ p ≤ idx r.succ := by
  have hcast0 : (⟨0, hL⟩ : Fin L).castSucc = 0 := Fin.ext rfl
  by_cases hp0 : p = 0
  · subst hp0; exact ⟨⟨0, hL⟩, by rw [hcast0, h0], Nat.zero_le _⟩
  let S : Finset (Fin L) := Finset.univ.filter fun r => idx r.castSucc ≤ p
  have hSne : S.Nonempty := ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hcast0, h0]; exact Nat.zero_le _⟩⟩
  let r := S.max' hSne
  have hr_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  refine ⟨r, hr_mem.2, ?_⟩
  by_cases hlast : r.val + 1 = L
  · have hreq : r.succ = Fin.last L := Fin.ext (by simp [hlast])
    rwa [hreq]
  · by_contra hgt; push Not at hgt
    let r' : Fin L := ⟨r.val + 1, by omega⟩
    have hr'_mem : r' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change idx r.succ ≤ p; exact hgt.le⟩
    have hle := Finset.le_max' S r' hr'_mem
    have : r.val + 1 ≤ r.val := hle
    omega

end

end SmallParameterStandardMap.R22.Step2b2
