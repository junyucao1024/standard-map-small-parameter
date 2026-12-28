module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a2a_RefArmCurve
public import SmallParameterStandardMap.TwoPeak.R18.Step9a2b1_BanachInvAndDetLevel

@[expose] public section

/-!
# `R18` Step 9a2b: `Q`-Arm Analytic Disk & Rounded-Column Midline Lift (`R15` L131–161)

Applies `HasScaleTransferDisks` across the lower-peak (`Q`) arm `[Q, 0]` of any
`x ∈ R15ValleySelection` together with `F.sectionLiftStep_holo_det_one`, `holo_real_deriv_and_lip_rem`,
`det_one_level_curve_horiz_bound`, and `R15.rounded_column_Q_lift_error` to prove:
1. `hasScaleTransferDisks_det_one`: unit Jacobian determinant `(DΦ i ζ).det = 1` along any
   `HasScaleTransferDisks` family when `F.sectionLiftStep_holo_det_one` holds at stage `k_s`.
2. `qDiskDepthThresh`: explicit stage-independent dyadic-band threshold for the `Q`-arm disk.
3. `r15_Q_disk_and_column_lift` (`R15` L131–161): constructs the `Q`-to-valley holomorphic
   real-preserving map `G_Q` on `norm2 y ≤ 50 * d_tile * exp (-b₀)` with `det DG_Q = 1`,
   `eucOpNorm (DG_Q y), eucOpNorm (adj2 (DG_Q y)) ≤ exp (3 * D_band)`, velocity bound
   `norm2 (U⁻¹ DG_Q(y) w_Q - (0, 1)) ≤ η_bin + exp (-(1 / 2000) * D_band)`, real orbit matching,
   and the rounded-column midline lift + `≤ exp (-196 * D_band)` common-height `Q`-input discrepancy.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Unit Jacobian Determinant Along `HasScaleTransferDisks` -/

/-- If the centered `sectionLiftStep` at stage `k_s` has complex Jacobian determinant `1` on
`cBall (stepBound z)⁻¹` for every `z ∈ F.goodCarrier k_s`, then every holomorphic transfer family
`(Φ, DΦ)` satisfying the `HasScaleTransferDisks` recursion on `Icc a b` anchored at `z_anc ∈ Icc a b`
has `(DΦ i ζ).det = 1` for all `i ∈ Icc a b` and `ζ ∈ cBall rad`. -/
lemma hasScaleTransferDisks_det_one {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_torus : Set Torus}
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀ : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀ + ζ.1, w₀ + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r,
        let d1 := fderiv ℂ g ζ (1, 0)
        let d2 := fderiv ℂ g ζ (0, 1)
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {orb : ℤ → Torus} (horb : ∀ i : ℤ, orb i ∈ F.goodCarrier k_s)
    (horb_nb : ∀ i : ℤ, orb i ∉ B_torus)
    {a b_end z_anc : ℤ} (haz : a ≤ z_anc) (hzb : z_anc ≤ b_end)
    {rad : ℝ} (_hrad : 0 < rad)
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ_anc : ∀ ζ ∈ cBall rad, Φ z_anc ζ = ζ)
    (hΦ_reg : ∀ i ∈ Finset.Icc a b_end, DifferentiableOn ℂ (Φ i) (cBall rad) ∧
      ∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w)
    (hΦ_step : ∀ i : ℤ, a ≤ i → i < b_end → ∀ ζ ∈ cBall rad,
      ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 ∧
      let x₀c : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀c + (Φ i ζ).1, w₀c + (Φ i ζ).2)
      Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) :
    ∀ i ∈ Finset.Icc a b_end, ∀ ζ ∈ cBall rad, (DΦ i ζ).det = 1 := by
  have hstep_det : ∀ i : ℤ, a ≤ i → i < b_end → ∀ ζ ∈ cBall rad,
      (DΦ (i + 1) ζ).det = (DΦ i ζ).det := fun i hi1 hi2 ζ hζ => by
    have hi_mem : i ∈ Finset.Icc a b_end := Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩
    have hi1_mem : i + 1 ∈ Finset.Icc a b_end := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let z := orb i
    have hz : z ∈ F.goodCarrier k_s := horb i
    let r_z := ((F.sec k_s).stepBound z)⁻¹
    let g_z : ℂ × ℂ → ℂ × ℂ := fun ξ =>
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ξ.1, w₀c + ξ.2)
      (shifted.1 - base.1, shifted.2 - base.2)
    have hΦi_in : Φ i ζ ∈ cBall r_z := (hΦ_step i hi1 hi2 ζ hζ).1
    have hg_eq_germ : ∀ ξ ∈ cBall r_z, g_z ξ = SD.germFwd z ξ := fun ξ hξ =>
      ((SD.germ_spec hz).2.2.2.1 ξ hξ).symm
    have hg_fd : HasFDerivAt g_z (fderiv ℂ g_z (Φ i ζ)) (Φ i ζ) := by
      have hda := ((SD.germ_spec hz).2.1.differentiableAt ((isOpen_cBall r_z).mem_nhds hΦi_in)).hasFDerivAt
      have hev : g_z =ᶠ[𝓝 (Φ i ζ)] SD.germFwd z :=
        Filter.eventually_of_mem ((isOpen_cBall r_z).mem_nhds hΦi_in) hg_eq_germ
      rw [hev.fderiv_eq]; exact hda.congr_of_eventuallyEq hev
    have hΦi_fd : HasFDerivAt (Φ i) (fderiv ℂ (Φ i) ζ) ζ :=
      ((hΦ_reg i hi_mem).1.differentiableAt ((isOpen_cBall rad).mem_nhds hζ)).hasFDerivAt
    have hcomp_eq : Φ (i + 1) =ᶠ[𝓝 ζ] g_z ∘ Φ i :=
      Filter.eventually_of_mem ((isOpen_cBall rad).mem_nhds hζ) fun ξ hξ => (hΦ_step i hi1 hi2 ξ hξ).2
    have hcomp_fd := hg_fd.comp ζ hΦi_fd
    have hfderiv_eq : fderiv ℂ (Φ (i + 1)) ζ = (fderiv ℂ g_z (Φ i ζ)).comp (fderiv ℂ (Φ i) ζ) := by
      rw [hcomp_eq.fderiv_eq, hcomp_fd.fderiv]
    let M_g : Matrix (Fin 2) (Fin 2) ℂ := cLinMat (fderiv ℂ g_z (Φ i ζ))
    have hD_mul : DΦ (i + 1) ζ = M_g * DΦ i ζ := by
      have hmat : ∀ w : ℂ × ℂ, cMatApp (DΦ (i + 1) ζ) w = cMatApp (M_g * DΦ i ζ) w := fun w => by
        rw [← (hΦ_reg (i + 1) hi1_mem).2 ζ hζ w, hfderiv_eq, ContinuousLinearMap.comp_apply,
          (hΦ_reg i hi_mem).2 ζ hζ w, cMatApp_mul]
        exact cLinMat_apply (fderiv ℂ g_z (Φ i ζ)) (cMatApp (DΦ i ζ) w)
      have h0 := hmat (1, 0); have h1 := hmat (0, 1)
      ext p q; fin_cases p <;> fin_cases q
      · simpa [cMatApp] using congrArg Prod.fst h0
      · simpa [cMatApp] using congrArg Prod.fst h1
      · simpa [cMatApp] using congrArg Prod.snd h0
      · simpa [cMatApp] using congrArg Prod.snd h1
    have hMg_det : M_g.det = 1 := by
      rw [Matrix.det_fin_two]
      have hd := hdet_step z hz (horb_nb i) (Φ i ζ) hΦi_in
      simpa [M_g, cLinMat] using hd
    rw [hD_mul, Matrix.det_mul, hMg_det, one_mul]
  have hanc_det : ∀ ζ ∈ cBall rad, (DΦ z_anc ζ).det = 1 := fun ζ hζ => by
    have hev : Φ z_anc =ᶠ[𝓝 ζ] id := Filter.eventually_of_mem ((isOpen_cBall rad).mem_nhds hζ) hΦ_anc
    have hfd : fderiv ℂ (Φ z_anc) ζ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      rw [hev.fderiv_eq]; exact fderiv_fun_id
    have hD1 : DΦ z_anc ζ = 1 := by
      have hmat : ∀ w : ℂ × ℂ, cMatApp (DΦ z_anc ζ) w = w := fun w => by
        rw [← (hΦ_reg z_anc (Finset.mem_Icc.mpr ⟨haz, hzb⟩)).2 ζ hζ w, hfd]; rfl
      have h0 := hmat (1, 0); have h1 := hmat (0, 1)
      ext p q; fin_cases p <;> fin_cases q
      · simpa [cMatApp] using congrArg Prod.fst h0
      · simpa [cMatApp] using congrArg Prod.fst h1
      · simpa [cMatApp] using congrArg Prod.snd h0
      · simpa [cMatApp] using congrArg Prod.snd h1
    rw [hD1, Matrix.det_one]
  -- Induction forward and backward from `z_anc`
  intro i hi ζ hζ
  obtain ⟨hia, hib⟩ := Finset.mem_Icc.mp hi
  rcases le_total z_anc i with hzi | hiz
  · have hfwd : ∀ d : ℕ, z_anc + (d : ℤ) ≤ b_end → (DΦ (z_anc + (d : ℤ)) ζ).det = 1 := fun d => by
      induction d with
      | zero => intro _; simpa using hanc_det ζ hζ
      | succ n ih =>
        intro hn
        rw [show z_anc + ((n + 1 : ℕ) : ℤ) = (z_anc + (n : ℤ)) + 1 by omega,
          hstep_det (z_anc + (n : ℤ)) (by omega) (by omega) ζ hζ]
        exact ih (by omega)
    have h1 := hfwd (i - z_anc).toNat (by omega)
    rwa [show z_anc + ((i - z_anc).toNat : ℤ) = i by omega] at h1
  · have hbwd : ∀ d : ℕ, a ≤ z_anc - (d : ℤ) → (DΦ (z_anc - (d : ℤ)) ζ).det = 1 := fun d => by
      induction d with
      | zero => intro _; simpa using hanc_det ζ hζ
      | succ n ih =>
        intro hn
        have hst := hstep_det (z_anc - ((n + 1 : ℕ) : ℤ)) hn (by omega) ζ hζ
        rw [show z_anc - ((n + 1 : ℕ) : ℤ) + 1 = z_anc - (n : ℤ) by omega, ih (by omega)] at hst
        exact hst.symm
    have h1 := hbwd (z_anc - i).toNat (by omega)
    rwa [show z_anc - ((z_anc - i).toNat : ℤ) = i by omega] at h1

/-! ## 2. Explicit `Q`-Arm Disk Threshold & Main Theorem (`R15` L131–161) -/

/-- Explicit stage-independent dyadic-band threshold `qDiskDepthThresh` above which the single
`HasScaleTransferDisks` `Q`-arm disk covers `cBall (100 * d_tile * exp (-b₀))` with
`‖DG_Q‖, ‖(DG_Q)⁻¹‖ ≤ exp (3 * D_band)`, velocity deviation `≤ exp (-(1 / 2000) * D_band)`,
and Banach contraction inverse radius `R_mid = exp (-190 * D_band)`. -/
def qDiskDepthThresh (C_B C_T d_shape : ℝ) (L_cut : ℕ) : ℝ :=
  max (max (max (max (L_cut : ℝ) (blockWinThreshold C_B)) (10000 * (d_shape + 10)))
           (max (60000 ^ (10 : ℕ) : ℝ) (polyExpThresh (C_T * 3 ^ C_T) C_T (1 / 10000 : ℝ))))
      (max (polyExpThresh (800 * C_T ^ 2 * 9 ^ C_T) (2 * C_T) (1 / 10000 : ℝ))
           (polyExpThresh (C_B * (9 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B)) ((5 / 4 : ℝ) * C_B) (1 / 10000 : ℝ)))

private lemma cNorm_ofReal_pair (y : ℝ × ℝ) : cNorm ((y.1 : ℂ), (y.2 : ℂ)) = norm2 y := by
  unfold cNorm cNormSq norm2 normSq2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring_nf

private lemma entry_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2) :
    |M p q| ≤ eucOpNorm M := by
  let e_q : ℝ × ℝ := if q = 0 then (1, 0) else (0, 1)
  have he : norm2 e_q = 1 := by fin_cases q <;> simp [e_q, norm2, normSq2]
  have h1 := norm2_matApp_le_eucOpNorm M e_q
  rw [he, mul_one] at h1
  have h2 : |M p q| ≤ norm2 (matApp M e_q) := by
    have hle := norm_le_norm2' (matApp M e_q)
    fin_cases p <;> fin_cases q
    · exact le_trans (by simp [e_q, matApp]) hle
    · exact le_trans (by simp [e_q, matApp]) hle
    · exact le_trans (by simp [e_q, matApp]) hle
    · exact le_trans (by simp [e_q, matApp]) hle
  exact h2.trans h1

private lemma eucOpNorm_le_two_mul_max_entry {M : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p q : Fin 2, |M p q| ≤ B) : eucOpNorm M ≤ 2 * B := by
  have h1 : ∀ u : ℝ × ℝ, norm2 (matApp M u) ≤ 2 * B * norm2 u := fun u => by
    have hsq : normSq2 (matApp M u) ≤ (2 * B * norm2 u) ^ 2 := by
      -- Actually `|M 0 0 u₁ + M 0 1 u₂|² ≤ (M₀₀² + M₀₁²)(u₁² + u₂²) ≤ 2 B² normSq2 u` by Cauchy-Schwarz!
      have hcs0 : (M 0 0 * u.1 + M 0 1 * u.2) ^ 2 ≤ (M 0 0 ^ 2 + M 0 1 ^ 2) * normSq2 u := by
        unfold normSq2; nlinarith [sq_nonneg (M 0 0 * u.2 - M 0 1 * u.1)]
      have hcs1 : (M 1 0 * u.1 + M 1 1 * u.2) ^ 2 ≤ (M 1 0 ^ 2 + M 1 1 ^ 2) * normSq2 u := by
        unfold normSq2; nlinarith [sq_nonneg (M 1 0 * u.2 - M 1 1 * u.1)]
      have hBsq : ∀ p q : Fin 2, M p q ^ 2 ≤ B ^ 2 := fun p q => by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (M p q), h p q]) (h p q)
      have hnsq : norm2 u ^ 2 = normSq2 u := by unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
      unfold normSq2 at hcs0 hcs1 ⊢
      have hsum : M 0 0 ^ 2 + M 0 1 ^ 2 + (M 1 0 ^ 2 + M 1 1 ^ 2) ≤ 4 * B ^ 2 := by
        linarith [hBsq 0 0, hBsq 0 1, hBsq 1 0, hBsq 1 1]
      calc (matApp M u).1 ^ 2 + (matApp M u).2 ^ 2
          ≤ (M 0 0 ^ 2 + M 0 1 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) + (M 1 0 ^ 2 + M 1 1 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) :=
            add_le_add hcs0 hcs1
        _ = (M 0 0 ^ 2 + M 0 1 ^ 2 + (M 1 0 ^ 2 + M 1 1 ^ 2)) * (u.1 ^ 2 + u.2 ^ 2) := by ring
        _ ≤ (4 * B ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = (2 * B * norm2 u) ^ 2 := by rw [mul_pow, mul_pow, hnsq]; unfold normSq2; ring
    unfold norm2
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hB) (norm2_nonneg' u)))
  unfold eucOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : norm2 (x.ofLp 0, x.ofLp 1) = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hmx : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖ = norm2 (matApp M (x.ofLp 0, x.ofLp 1)) := by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2 matApp
    congr 1; rw [Fin.sum_univ_two]
    have h0 : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x).ofLp 0 =
        M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1 := by simp [Matrix.toEuclideanLin]
    have h1 : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x).ofLp 1 =
        M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1 := by simp [Matrix.toEuclideanLin]
    simp only [h0, h1, Real.norm_eq_abs, sq_abs]
  rw [hmx, ← hx]; exact h1 (x.ofLp 0, x.ofLp 1)

private lemma qDisk_vel_rem_bound {D_band b₀ x₀ d_shape a₀ C_T M_Q m910 d_tile U_inv_norm : ℝ}
    (hDb_ge20k : 100000 ≤ D_band) (hCT2 : 2 ≤ C_T) (hMQ_ge1 : 1 ≤ M_Q)
    (hd_tile_pos : 0 < d_tile) (_hUin : 0 < U_inv_norm)
    (hMQ_le : M_Q ≤ C_T * (2 + 3 * D_band) ^ C_T * Real.exp (b₀ + x₀ + d_shape))
    (hpoly2 : 800 * C_T ^ 2 * (2 + 3 * D_band) ^ (2 * C_T) ≤ Real.exp ((1 / 10000 : ℝ) * D_band))
    (hm910 : m910 ≤ (1 / 10000 : ℝ) * D_band)
    (hd_tile_le : d_tile ≤ Real.exp (-a₀ * D_band))
    (hUi_exp : U_inv_norm ≤ Real.exp ((1 / 10000 : ℝ) * D_band))
    (hds_small : d_shape + 10 ≤ (1 / 10000 : ℝ) * D_band)
    (h2x : 2 * x₀ ≤ (a₀ - 1 / 512) * D_band) :
    U_inv_norm * ((2 * M_Q * (Real.exp m910 * M_Q * (50 * d_tile * Real.exp (-b₀)))) *
      (2 * Real.exp (-b₀))) ≤ Real.exp (-(1 / 2000 : ℝ) * D_band) := by
  have hMQ2 : 200 * M_Q ^ 2 ≤
      (800 * C_T ^ 2 * (2 + 3 * D_band) ^ (2 * C_T)) * Real.exp (2 * b₀ + 2 * x₀ + 2 * d_shape) := by
    have h1 := pow_le_pow_left₀ (by linarith only [hMQ_ge1]) hMQ_le 2
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 + 3 * D_band) ^ C_T) 2,
      ← Real.rpow_mul (by linarith only [hDb_ge20k]), ← Real.exp_natCast_mul] at h1
    have h2 : (800 * C_T ^ 2 * (2 + 3 * D_band) ^ (2 * C_T)) * Real.exp (2 * b₀ + 2 * x₀ + 2 * d_shape) =
        4 * (200 * (C_T ^ 2 * (2 + 3 * D_band) ^ (C_T * ↑(2 : ℕ)) * Real.exp (↑(2 : ℕ) * (b₀ + x₀ + d_shape)))) := by
      push_cast; rw [mul_comm C_T 2, show (2 : ℝ) * (b₀ + x₀ + d_shape) = 2 * b₀ + 2 * x₀ + 2 * d_shape by ring]; ring
    have hnn : 0 ≤ 200 * (C_T ^ 2 * (2 + 3 * D_band) ^ (C_T * ↑(2 : ℕ)) * Real.exp (↑(2 : ℕ) * (b₀ + x₀ + d_shape))) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 200), h2, hnn]
  calc U_inv_norm * ((2 * M_Q * (Real.exp m910 * M_Q * (50 * d_tile * Real.exp (-b₀)))) * (2 * Real.exp (-b₀)))
      = U_inv_norm * (200 * M_Q ^ 2 * Real.exp m910 * d_tile * Real.exp (-2 * b₀)) := by
          rw [show -2 * b₀ = -b₀ + -b₀ by ring, Real.exp_add]; ring
    _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) *
          ((800 * C_T ^ 2 * (2 + 3 * D_band) ^ (2 * C_T)) *
           Real.exp (2 * b₀ + 2 * x₀ + 2 * d_shape) *
           Real.exp ((1 / 10000 : ℝ) * D_band) * Real.exp (-a₀ * D_band) * Real.exp (-2 * b₀)) := by
        refine mul_le_mul hUi_exp ?_ (by have := hMQ_ge1; positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hMQ2 (Real.exp_le_exp.mpr hm910) (Real.exp_pos _).le (by positivity))
            hd_tile_le hd_tile_pos.le (by positivity))
          (Real.exp_pos _).le
    _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) *
          (Real.exp ((1 / 10000 : ℝ) * D_band) * Real.exp (2 * b₀ + 2 * x₀ + 2 * d_shape) *
           Real.exp ((1 / 10000 : ℝ) * D_band) * Real.exp (-a₀ * D_band) * Real.exp (-2 * b₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpoly2 (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le)
          (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (((3 / 10000 : ℝ) - a₀) * D_band + 2 * x₀ + 2 * d_shape) := by
        repeat rw [← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-(1 / 2000 : ℝ) * D_band) := Real.exp_le_exp.mpr (by linarith only [h2x, hds_small, hDb_ge20k])

private lemma qDisk_column_lift_tail {D_band b₀ a₀ d_tile U_norm η_bin : ℝ}
    {U U_inv : Matrix (Fin 2) (Fin 2) ℝ} {w_Q : ℝ × ℝ}
    {G_Q : ℝ × ℝ → ℝ × ℝ} {DG_Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hDb_ge20k : 100000 ≤ D_band) (hb₀_lt_2D : b₀ < 2 * D_band) (ha₀_hi : a₀ ≤ 1 / 16)
    (hd_tile_pos : 0 < d_tile) (hd_tile_ge : (1 / 2 : ℝ) * Real.exp (-a₀ * D_band) ≤ d_tile)
    (hUn : 0 < U_norm) (hUU : U_inv * U = 1) (hUU' : U * U_inv = 1)
    (hU_bd : eucOpNorm U ≤ U_norm) (hU_exp : 2 * U_norm ≤ Real.exp D_band)
    (hη_nn : 0 ≤ η_bin) (hη_le : η_bin ≤ 1 / 8)
    (hwQ_norm : norm2 w_Q ≤ 2 * Real.exp (-b₀))
    (hG_props : ∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      HasFDerivAt G_Q (matCLM (DG_Q y)) y ∧
      (DG_Q y).det = 1 ∧
      eucOpNorm (DG_Q y) ≤ Real.exp (3 * D_band) ∧
      eucOpNorm (adj2 (DG_Q y)) ≤ Real.exp (3 * D_band) ∧
      norm2 (matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1)) ≤
        η_bin + Real.exp (-(1 / 2000 : ℝ) * D_band))
    (hG_lip : ∀ (y₀ : ℝ × ℝ), norm2 y₀ < (100 * d_tile * Real.exp (-b₀)) / 2 →
      ∀ (R : ℝ), 0 < R → R ≤ (100 * d_tile * Real.exp (-b₀)) / 8 →
        ∀ (y₁ y₂ : ℝ × ℝ), norm2 (y₁ - y₀) ≤ R → norm2 (y₂ - y₀) ≤ R →
          norm2 (G_Q y₂ - G_Q y₁ - matApp (DG_Q y₀) (y₂ - y₁)) ≤
            32 * ((1 / 2 : ℝ) * Real.exp (3 * D_band)) / (100 * d_tile * Real.exp (-b₀)) * R * norm2 (y₂ - y₁))
    {y₁ : ℝ × ℝ} {h₁ h₂ v₀ : ℝ}
    (hy₁ : norm2 y₁ ≤ 10 * d_tile * Real.exp (-b₀))
    (hGy₁ : G_Q y₁ = matApp U (h₁, v₀))
    (hh12 : |h₂ - h₁| ≤ Real.exp (-200 * D_band)) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ h₁ = y₁ ∧
      (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂),
        G_Q (γ h) = matApp U (h, v₀) ∧
        norm2 (γ h - y₁) ≤ Real.exp (-196 * D_band)) ∧
      ∀ v : ℝ, |v - v₀| ≤ 2 * d_tile →
        ∃ s : ℝ → ℝ,
          (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂),
            |s h| ≤ 4 * d_tile ∧
            (matApp U_inv (G_Q (γ h + s h • w_Q))).2 = v ∧
            ∀ s' : ℝ, |s'| ≤ 4 * d_tile → (matApp U_inv (G_Q (γ h + s' • w_Q))).2 = v → s' = s h) ∧
          |(matApp U_inv (G_Q (γ h₂ + s h₂ • w_Q))).1 - (matApp U_inv (G_Q (γ h₁ + s h₁ • w_Q))).1| ≤
            2 * Real.exp (-200 * D_band) ∧
          norm2 ((γ h₂ + s h₂ • w_Q) - (γ h₁ + s h₁ • w_Q)) ≤
            Real.exp (-196 * D_band) := by
  let r_disk : ℝ := 100 * d_tile * Real.exp (-b₀)
  have hr_disk_pos : 0 < r_disk := by positivity
  let R_mid : ℝ := Real.exp (-190 * D_band)
  let R_disk : ℝ := 40 * d_tile * Real.exp (-b₀)
  let K_inv : ℝ := Real.exp (3 * D_band)
  let η_tot : ℝ := η_bin + Real.exp (-(1 / 2000 : ℝ) * D_band)
  have hR_mid_pos : 0 < R_mid := Real.exp_pos _
  have hR_mid_small : R_mid ≤ r_disk / 8 := by
    dsimp only [R_mid, r_disk]
    calc Real.exp (-190 * D_band) ≤ Real.exp (-3 * D_band) := Real.exp_le_exp.mpr (by linarith only [hDb_ge20k])
      _ ≤ (100 / 8 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-a₀ * D_band)) * Real.exp (-b₀) := by
          have heq : (100 / 8 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-a₀ * D_band)) * Real.exp (-b₀) =
              (25 / 4 : ℝ) * Real.exp (-a₀ * D_band + -b₀) := by rw [Real.exp_add]; ring
          rw [heq]
          have h2 : Real.exp (-3 * D_band) ≤ Real.exp (-a₀ * D_band + -b₀) :=
            Real.exp_le_exp.mpr (by nlinarith only [ha₀_hi, hb₀_lt_2D, hDb_ge20k])
          nlinarith only [h2, Real.exp_pos (-a₀ * D_band + -b₀)]
      _ ≤ 100 * d_tile * Real.exp (-b₀) / 8 := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_tile_ge (by norm_num : (0 : ℝ) ≤ 100 / 8))
            (Real.exp_pos (-b₀)).le
          linarith only [this]
  have hR_disk_gt : 4 * d_tile * norm2 w_Q + R_mid < R_disk := by
    have h1 : 4 * d_tile * norm2 w_Q ≤ 8 * d_tile * Real.exp (-b₀) := by
      calc 4 * d_tile * norm2 w_Q ≤ 4 * d_tile * (2 * Real.exp (-b₀)) :=
            mul_le_mul_of_nonneg_left hwQ_norm (by positivity)
        _ = 8 * d_tile * Real.exp (-b₀) := by ring
    have h2 : R_mid ≤ 100 * d_tile * Real.exp (-b₀) / 8 := hR_mid_small
    dsimp only [R_disk]; linarith [mul_pos hd_tile_pos (Real.exp_pos (-b₀))]
  have hball_in_50 : ∀ y : ℝ × ℝ, norm2 (y - y₁) ≤ R_disk → norm2 y ≤ 50 * d_tile * Real.exp (-b₀) := fun y hy => by
    have : y = y₁ + (y - y₁) := by abel
    rw [this]; calc norm2 (y₁ + (y - y₁)) ≤ norm2 y₁ + norm2 (y - y₁) := norm2_add_le' _ _
      _ ≤ 10 * d_tile * Real.exp (-b₀) + 40 * d_tile * Real.exp (-b₀) := add_le_add hy₁ hy
      _ = 50 * d_tile * Real.exp (-b₀) := by ring
  have hG_rem : ∀ y_a y_b : ℝ × ℝ, norm2 (y_a - y₁) ≤ R_mid → norm2 (y_b - y₁) ≤ R_mid →
      norm2 ((G_Q y_b - G_Q y_a) - matApp (DG_Q y₁) (y_b - y_a)) ≤ (1 / (2 * K_inv)) * norm2 (y_b - y_a) := fun y_a y_b hya hyb => by
    have hy₁_half : norm2 y₁ < r_disk / 2 := by dsimp only [r_disk]; linarith [mul_pos hd_tile_pos (Real.exp_pos (-b₀))]
    have hlip := hG_lip y₁ hy₁_half R_mid hR_mid_pos hR_mid_small y_a y_b hya hyb
    have hcoeff : (32 * ((1 / 2 : ℝ) * Real.exp (3 * D_band)) / r_disk) * R_mid ≤ 1 / (2 * K_inv) := by
      have hr_lo : Real.exp (-3 * D_band) ≤ r_disk := by
        dsimp only [r_disk]
        have h1 : Real.exp (-3 * D_band) ≤ 50 * Real.exp (-a₀ * D_band) * Real.exp (-b₀) := by
          rw [mul_assoc, ← Real.exp_add]
          have h2 : Real.exp (-3 * D_band) ≤ Real.exp (-a₀ * D_band + -b₀) :=
            Real.exp_le_exp.mpr (by nlinarith only [ha₀_hi, hb₀_lt_2D, hDb_ge20k])
          linarith [Real.exp_pos (-a₀ * D_band + -b₀)]
        have h2 : 50 * Real.exp (-a₀ * D_band) * Real.exp (-b₀) ≤ 100 * d_tile * Real.exp (-b₀) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_tile_ge (by norm_num : (0 : ℝ) ≤ 100))
            (Real.exp_pos (-b₀)).le
          linarith only [this]
        exact h1.trans h2
      have h32 : (32 : ℝ) ≤ Real.exp 4 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h4]; have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith only [he]
        nlinarith only [h2]
      dsimp only [R_mid, K_inv]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hr_disk_pos (by positivity)]
      calc 32 * (1 / 2 * Real.exp (3 * D_band)) * Real.exp (-190 * D_band) * (2 * Real.exp (3 * D_band))
          = 32 * (Real.exp (3 * D_band) * Real.exp (-190 * D_band) * Real.exp (3 * D_band)) := by ring
        _ ≤ Real.exp 4 * Real.exp (-184 * D_band) := by
            rw [← Real.exp_add, ← Real.exp_add, show 3 * D_band + -190 * D_band + 3 * D_band = -184 * D_band by ring]
            exact mul_le_mul_of_nonneg_right h32 (Real.exp_pos _).le
        _ = Real.exp (4 - 184 * D_band) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-3 * D_band) := Real.exp_le_exp.mpr (by linarith only [hDb_ge20k])
        _ ≤ 1 * r_disk := by rw [one_mul]; exact hr_lo
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoeff (norm2_nonneg' _))
  have hh_in : U_norm * |h₂ - h₁| < R_mid / (2 * K_inv) := by
    dsimp only [R_mid, K_inv]
    rw [lt_div_iff₀ (by positivity)]
    calc U_norm * |h₂ - h₁| * (2 * Real.exp (3 * D_band))
        = (2 * U_norm) * |h₂ - h₁| * Real.exp (3 * D_band) := by ring
      _ ≤ Real.exp D_band * Real.exp (-200 * D_band) * Real.exp (3 * D_band) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hU_exp hh12 (abs_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-196 * D_band) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ < Real.exp (-190 * D_band) := Real.exp_lt_exp.mpr (by linarith only [hDb_ge20k])
  have hη_tot4 : η_tot ≤ 1 / 4 := by
    dsimp only [η_tot]
    have h8 : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ 1 / 8 := by
      have h10 : (8 : ℝ) ≤ Real.exp 10 := by
        have := Real.add_one_le_exp (10 : ℝ); linarith
      calc Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ Real.exp (-10 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hDb_ge20k])
        _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
        _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h10
    linarith only [hη_le, h8]
  obtain ⟨γ, hγ1, hγ_seg, hlevel⟩ := det_one_level_curve_horiz_bound hR_mid_pos hR_disk_gt
    (Real.exp_pos _) hUn hd_tile_pos (by positivity) hη_tot4 hUU hUU' hU_bd
    (fun y hy => ⟨(hG_props y (hball_in_50 y hy)).1, (hG_props y (hball_in_50 y hy)).2.1, (hG_props y (hball_in_50 y hy)).2.2.1⟩)
    hG_rem hGy₁ hh_in (fun y hy => (hG_props y (hball_in_50 y hy)).2.2.2.2)
  have hlift_err := (rounded_column_Q_lift_error (D := D_band) (h₁ := h₁) (h₂ := h₂) (speed_ratio := 2)
    (dg_inv_norm := K_inv) (U_norm := U_norm) (U_max := U_norm) hh12 ⟨by norm_num, le_rfl⟩
    ⟨(Real.exp_pos _).le, le_rfl⟩ ⟨hUn.le, le_rfl⟩ hU_exp)
  refine ⟨γ, hγ1, fun h hh => ⟨(hγ_seg h hh).2.1, (hγ_seg h hh).2.2.trans ?_⟩, fun v hv => ?_⟩
  · have habs : |h - h₁| ≤ |h₂ - h₁| := by
      rcases hh with ⟨hlo, hhi⟩; rcases le_total h₁ h₂ with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    calc 2 * K_inv * U_norm * |h - h₁| ≤ K_inv * U_norm * (2 * |h₂ - h₁|) := by
          have := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * K_inv * U_norm); linarith only [this]
      _ ≤ Real.exp (-196 * D_band) := hlift_err.2
  · obtain ⟨s, hs_spec, hL_bd, hY_bd⟩ := hlevel v hv
    refine ⟨s, hs_spec, hL_bd.trans hlift_err.1, hY_bd.trans (by
      calc 2 * K_inv * U_norm * |h₂ - h₁| = K_inv * U_norm * (2 * |h₂ - h₁|) := by ring
        _ ≤ Real.exp (-196 * D_band) := hlift_err.2)⟩

private lemma qDisk_stepBound_exp_le {C_B D_band Δ_b sb : ℝ} {b_Q j : ℕ}
    (hCB6 : 6 ≤ C_B) (hDb_ge20k : 100000 ≤ D_band) (hb_le_j : b_Q ≤ j)
    (hDb_ge_step : polyExpThresh (C_B * (9 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B)) ((5 / 4 : ℝ) * C_B) (1 / 10000 : ℝ) ≤ D_band)
    (hΔ_b : Δ_b ≤ 6 * D_band)
    (hd_b : ((min b_Q (j - b_Q) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ Δ_b)
    (hstep : sb ≤ C_B * (2 + (min ((b_Q : ℤ).natAbs : ℝ) (((b_Q : ℤ) - (j : ℤ)).natAbs : ℝ))) ^ C_B) :
    sb ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := by
  let d_b : ℕ := min b_Q (j - b_Q)
  have hd_rpow : (d_b : ℝ) ^ (4 / 5 : ℝ) ≤ C_B * (6 * D_band + C_B) := by
    have hdiv : (d_b : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 6 * D_band + C_B := by
      rw [← Nat.cast_sub hb_le_j, ← Nat.cast_min] at hd_b; linarith only [hd_b, hΔ_b]
    exact ((div_le_iff₀ (by linarith only [hCB6] : 0 < C_B)).mp hdiv).trans_eq (by ring)
  have hlin : C_B * (6 * D_band + C_B) ≤ C_B ^ 2 * (2 + 3 * D_band) := by
    nlinarith only [hCB6, hDb_ge20k, mul_nonneg (by linarith only [hCB6] : (0 : ℝ) ≤ C_B - 2) (by linarith only [hDb_ge20k] : (0 : ℝ) ≤ 3 * D_band)]
  have hd_le : (d_b : ℝ) ≤ (C_B ^ 2 * (2 + 3 * D_band)) ^ (5 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d_b) _) (hd_rpow.trans hlin) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rwa [← Real.rpow_mul (Nat.cast_nonneg d_b), show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have hpow1 : (1 : ℝ) ≤ (C_B ^ 2 * (2 + 3 * D_band)) ^ (5 / 4 : ℝ) :=
    Real.one_le_rpow (by nlinarith only [hCB6, hDb_ge20k]) (by norm_num)
  have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ (5 / 4 : ℝ) :=
    (Real.rpow_one 3).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h2d : 2 + (d_b : ℝ) ≤ (3 * C_B ^ 2 * (2 + 3 * D_band)) ^ (5 / 4 : ℝ) := by
    rw [show 3 * C_B ^ 2 * (2 + 3 * D_band) = 3 * (C_B ^ 2 * (2 + 3 * D_band)) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    nlinarith only [hd_le, hpow1, h3ge]
  have hnat_eq : min ((b_Q : ℤ).natAbs : ℝ) (((b_Q : ℤ) - (j : ℤ)).natAbs : ℝ) = (d_b : ℝ) := by
    rw [Int.natAbs_natCast, show ((b_Q : ℤ) - (j : ℤ)).natAbs = j - b_Q by omega, ← Nat.cast_min]
  have h3D : (2 + 3 * D_band) ^ ((5 / 4 : ℝ) * C_B) ≤ 3 ^ ((5 / 4 : ℝ) * C_B) * (2 + D_band) ^ ((5 / 4 : ℝ) * C_B) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith only [hDb_ge20k])]
    exact Real.rpow_le_rpow (by linarith only [hDb_ge20k]) (by linarith only [hDb_ge20k]) (by positivity)
  have hsb1 : sb ≤ C_B * (9 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + D_band) ^ ((5 / 4 : ℝ) * C_B) := by
    rw [hnat_eq] at hstep
    calc sb ≤ C_B * (2 + (d_b : ℝ)) ^ C_B := hstep
      _ ≤ C_B * ((3 * C_B ^ 2 * (2 + 3 * D_band)) ^ (5 / 4 : ℝ)) ^ C_B :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2d (by linarith only [hCB6])) (by linarith only [hCB6])
      _ = C_B * (3 * C_B ^ 2 * (2 + 3 * D_band)) ^ ((5 / 4 : ℝ) * C_B) := by rw [← Real.rpow_mul (by positivity)]
      _ = C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + 3 * D_band) ^ ((5 / 4 : ℝ) * C_B) := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      _ ≤ C_B * (3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (3 ^ ((5 / 4 : ℝ) * C_B) * (2 + D_band) ^ ((5 / 4 : ℝ) * C_B)) :=
          mul_le_mul_of_nonneg_left h3D (by positivity)
      _ = C_B * ((3 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * 3 ^ ((5 / 4 : ℝ) * C_B)) * (2 + D_band) ^ ((5 / 4 : ℝ) * C_B) := by ring
      _ = C_B * (9 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B) * (2 + D_band) ^ ((5 / 4 : ℝ) * C_B) := by
          rw [← Real.mul_rpow (by positivity) (by norm_num), show 3 * C_B ^ 2 * 3 = 9 * C_B ^ 2 by ring]
  exact hsb1.trans (poly_le_exp_of_ge (by positivity) (by positivity) (by norm_num) hDb_ge_step)

/-- MVT bound `cNorm (Φ (y.1, y.2)) ≤ 16 * M_Q * norm2 y` on `cBall r_disk`. -/
private lemma qDisk_cNorm_le_of_fderiv {Φ : ℂ × ℂ → ℂ × ℂ} {DΦ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {r_disk rad_Q M_Q : ℝ} (hr_pos : 0 < r_disk) (hr_le : r_disk ≤ rad_Q) (hMQ : 1 ≤ M_Q)
    (h0 : Φ (0, 0) = (0, 0)) (hdiff : DifferentiableOn ℂ Φ (cBall rad_Q))
    (hder : ∀ ζ ∈ cBall rad_Q, ∀ w, fderiv ℂ Φ ζ w = cMatApp (DΦ ζ) w)
    (hM : ∀ ζ ∈ cBall r_disk, ∀ p q : Fin 2, ‖DΦ ζ p q‖ ≤ 2 * M_Q)
    {y : ℝ × ℝ} (hy : norm2 y < r_disk) :
    cNorm (Φ ((y.1 : ℂ), (y.2 : ℂ))) ≤ 16 * M_Q * norm2 y := by
  let yc : ℂ × ℂ := ((y.1 : ℂ), (y.2 : ℂ))
  let ψ : ℝ → ℂ × ℂ := fun t => Φ ((t : ℂ) • yc)
  have hψ_der : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (cMatApp (DΦ ((t : ℂ) • yc)) yc) (Icc 0 1) t ∧
      ‖cMatApp (DΦ ((t : ℂ) • yc)) yc‖ ≤ 8 * M_Q * norm2 y := fun t ht => by
    have ht_cBall : (t : ℂ) • yc ∈ cBall r_disk := by
      rw [mem_cBall_iff hr_pos]
      have hsc : (t : ℂ) • yc = (((t • y).1 : ℂ), ((t • y).2 : ℂ)) := by ext <;> simp [yc]
      rw [hsc, cNorm_ofReal_pair (t • y), norm2_smul_eq', abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm2_nonneg' _)).trans_lt (by simpa using hy)
    have ht_rad : (t : ℂ) • yc ∈ cBall rad_Q := cBall_mono hr_pos.le hr_le ht_cBall
    have hda_c : DifferentiableAt ℂ Φ ((t : ℂ) • yc) := hdiff.differentiableAt ((isOpen_cBall _).mem_nhds ht_rad)
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) • yc) yc t := by
      simpa only [Function.comp_def, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).smul_const yc
    have hcomp := (hda_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    refine ⟨((hder _ ht_rad yc) ▸ hcomp).hasDerivWithinAt, ?_⟩
    have hny1 : ‖yc.1‖ ≤ norm2 y := by dsimp only [yc]; rw [Complex.norm_real]; exact (norm_fst_le y).trans (norm_le_norm2' y)
    have hny2 : ‖yc.2‖ ≤ norm2 y := by dsimp only [yc]; rw [Complex.norm_real]; exact (norm_snd_le y).trans (norm_le_norm2' y)
    have hrow : ∀ r : Fin 2, ‖DΦ ((t : ℂ) • yc) r 0 * yc.1 + DΦ ((t : ℂ) • yc) r 1 * yc.2‖ ≤ 8 * M_Q * norm2 y := fun r => by
      have h1 : ‖DΦ ((t : ℂ) • yc) r 0 * yc.1‖ ≤ 2 * M_Q * norm2 y := by
        rw [norm_mul]; exact mul_le_mul (hM _ ht_cBall r 0) hny1 (norm_nonneg _) (by linarith only [hMQ])
      have h2 : ‖DΦ ((t : ℂ) • yc) r 1 * yc.2‖ ≤ 2 * M_Q * norm2 y := by
        rw [norm_mul]; exact mul_le_mul (hM _ ht_cBall r 1) hny2 (norm_nonneg _) (by linarith only [hMQ])
      have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
      nlinarith only [h3, hMQ, norm2_nonneg' y]
    rw [Prod.norm_def]; exact max_le (hrow 0) (hrow 1)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
    (f' := fun t => cMatApp (DΦ ((t : ℂ) • yc)) yc) (s := Icc (0 : ℝ) 1) (C := 8 * M_Q * norm2 y)
    (fun t ht => (hψ_der t ht).1) (fun t ht => (hψ_der t ht).2) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hψ1 : ψ 1 = Φ ((y.1 : ℂ), (y.2 : ℂ)) := by dsimp only [ψ, yc]; simp
  have hψ0 : ψ 0 = (0, 0) := by dsimp only [ψ]; simp [zero_smul]; exact h0
  rw [hψ1, hψ0, show Φ ((y.1 : ℂ), (y.2 : ℂ)) - (0, 0) = Φ ((y.1 : ℂ), (y.2 : ℂ)) by ext <;> simp, sub_zero, norm_one, mul_one] at hmvt
  have hsq : cNormSq (Φ ((y.1 : ℂ), (y.2 : ℂ))) ≤ (2 * ‖Φ ((y.1 : ℂ), (y.2 : ℂ))‖) ^ 2 := by
    unfold cNormSq
    have s1 : ‖(Φ ((y.1 : ℂ), (y.2 : ℂ))).1‖ ^ 2 ≤ ‖Φ ((y.1 : ℂ), (y.2 : ℂ))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
    have s2 : ‖(Φ ((y.1 : ℂ), (y.2 : ℂ))).2‖ ^ 2 ≤ ‖Φ ((y.1 : ℂ), (y.2 : ℂ))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
    nlinarith only [s1, s2, norm_nonneg (Φ ((y.1 : ℂ), (y.2 : ℂ)))]
  have hn : cNorm (Φ ((y.1 : ℂ), (y.2 : ℂ))) ≤ 2 * ‖Φ ((y.1 : ℂ), (y.2 : ℂ))‖ := by
    unfold cNorm; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  linarith only [hn, hmvt]

/-- **Main `R15` `Q`-Arm Analytic Disk & Rounded-Column Midline Lift Theorem (`R15` L131–161)**:
For any `x ∈ R15ValleySelection` with dyadic band `D_band = dyadicBand b₀ ≥ qDiskDepthThresh ...`,
lower peak `Q = sidePeakDate (SL.H x) x.2.2 dir_Q` (`SL.H x Q = b₀`), tile scale
`d_tile = 2 ^ (-⌈a₀ * D_band / log 2⌉)` (`2 * ρ + 1 / 512 ≤ a₀ ≤ 1 / 16`), and rounded valley frame
`(U, U_inv)` with `2 * U_norm ≤ exp D_band`, `U_inv_norm ≤ exp ((1 / 2000) * D_band)`, and
`norm2 (U⁻¹ W_Q - (0, 1)) ≤ η_bin ≤ 1 / 8`:
1. Constructs the holomorphic real-preserving `Q`-arm passage `Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ` and its
   real valley map `G_Q (y) = Re (Φ_Q 0 (y.1, y.2))` on `norm2 y ≤ 50 * d_tile * exp (-b₀)` with
   `G_Q (0, 0) = (0, 0)`, `HasFDerivAt G_Q (matCLM (DG_Q y)) y`, `(DG_Q y).det = 1`,
   `eucOpNorm (DG_Q y) ≤ exp (3 * D_band)`, `eucOpNorm (adj2 (DG_Q y)) ≤ exp (3 * D_band)`, and
   `norm2 (U⁻¹ DG_Q(y) w_Q - (0, 1)) ≤ η_bin + exp (-(1 / 2000) * D_band)`.
2. Real orbit matching: any `goodCarrier` orbit `orb'` (`orb' Q ∉ B_torus`) displaced from `x.1 Q`
   by `y` (`norm2 y ≤ 50 * d_tile * exp (-b₀)`, same sheet) matches `Φ_Q i (y.1, y.2)` at every
   `i ∈ [min Q 0, max Q 0]`, and in particular has valley displacement `G_Q y`.
3. Rounded-column midline lift (`R15` L147–161): for any `y₁` (`norm2 y₁ ≤ 10 * d_tile * exp (-b₀)`)
   with `G_Q y₁ = U (h₁, v₀)` and any `h₂` with `|h₂ - h₁| ≤ exp (-200 * D_band)`, there is a midline
   lift `γ` (`γ h₁ = y₁`, `G_Q (γ h) = U (h, v₀)`) such that at EVERY common height `v` with
   `|v - v₀| ≤ 2 * d_tile`, there is a unique `s h` (`|s h| ≤ 4 * d_tile`) with
   `(U⁻¹ G_Q (γ h + s h • w_Q)).2 = v`, horizontal separation `|L h₂ - L h₁| ≤ 2 * exp (-200 * D_band)`,
   and common-height `Q`-input distance
   `norm2 ((γ h₂ + s h₂ • w_Q) - (γ h₁ + s h₁ • w_Q)) ≤ exp (-196 * D_band)`. -/
theorem r15_Q_disk_and_column_lift {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r,
        let d1 := fderiv ℂ g ζ (1, 0)
        let d2 := fderiv ℂ g ζ (0, 1)
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    {dir_Q : ℤ} (hdir : dir_Q = -1 ∨ dir_Q = 1)
    (hHQ_eq : SL.H x (sidePeakDate (SL.H x) x.2.2 dir_Q) = (valleySmallerRise (SL.H x) x.2.2).toReal)
    {v_Q : ℝ × ℝ} (hv_norm : norm2 v_Q ≤ 1)
    (hd_ge : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (sidePeakDate (SL.H x) x.2.2 dir_Q)) v_Q)
    {a₀ : ℝ} (ha₀_lo : 2 * ρ + 1 / 512 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {U U_inv : Matrix (Fin 2) (Fin 2) ℝ} {U_norm U_inv_norm η_bin : ℝ}
    (hUn : 0 < U_norm) (hUin : 0 < U_inv_norm) (hUU : U_inv * U = 1) (hUU' : U * U_inv = 1)
    (hU_bd : eucOpNorm U ≤ U_norm) (hUi_bd : eucOpNorm U_inv ≤ U_inv_norm)
    (hU_exp : 2 * U_norm ≤ Real.exp (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal))
    (hUi_exp : U_inv_norm ≤ Real.exp ((1 / 10000 : ℝ) * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal))
    (hη_nn : 0 ≤ η_bin) (hη_le : η_bin ≤ 1 / 8)
    (hW_close :
      let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
      let Q := sidePeakDate (SL.H x) x.2.2 dir_Q
      let d_Q := det2 (x.2.1 Q) v_Q
      let W_Q := matApp (transferMat (F.sec k_s).returnDeriv x.1 Q 0) ((Real.exp (-b₀) / d_Q) • v_Q)
      norm2 (matApp U_inv W_Q - (0, 1)) ≤ η_bin)
    (hDb_big : qDiskDepthThresh C_B C_T d_shape L_cut ≤
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let D_band := dyadicBand b₀
    let d_tile : ℝ := (2 : ℝ) ^ (-(Nat.ceil (a₀ * D_band / Real.log 2) : ℤ))
    let Q := sidePeakDate (SL.H x) x.2.2 dir_Q
    let d_Q := det2 (x.2.1 Q) v_Q
    let w_Q : ℝ × ℝ := (Real.exp (-b₀) / d_Q) • v_Q
    ∃ (Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ) (DG_Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      let G_Q : ℝ × ℝ → ℝ × ℝ := fun y => ((Φ_Q 0 (y.1, y.2)).1.re, (Φ_Q 0 (y.1, y.2)).2.re)
      G_Q (0, 0) = (0, 0) ∧
      (∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
        HasFDerivAt G_Q (matCLM (DG_Q y)) y ∧
        (DG_Q y).det = 1 ∧
        eucOpNorm (DG_Q y) ≤ Real.exp (3 * D_band) ∧
        eucOpNorm (adj2 (DG_Q y)) ≤ Real.exp (3 * D_band) ∧
        norm2 (matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1)) ≤
          η_bin + Real.exp (-(1 / 2000 : ℝ) * D_band)) ∧
      (∀ {orb' : ℤ → Torus} {y : ℝ × ℝ},
        norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        orb' Q ∉ B_torus →
        (F.sec k_s).sheet (orb' Q) = (F.sec k_s).sheet (x.1 Q) →
        (F.sec k_s).energy (orb' Q) - (F.sec k_s).energy (x.1 Q) = y.2 →
        (∃ m₀ : ℤ, F.phaseLift k_s (orb' Q) + (m₀ : ℝ) - F.phaseLift k_s (x.1 Q) = y.1) →
        ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
          (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (x.1 i) ∧
          (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (x.1 i) = (Φ_Q i (y.1, y.2)).2.re ∧
          ∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (x.1 i) = (Φ_Q i (y.1, y.2)).1.re) ∧
      (∀ {y₁ : ℝ × ℝ} {h₁ h₂ v₀ : ℝ},
        norm2 y₁ ≤ 10 * d_tile * Real.exp (-b₀) →
        G_Q y₁ = matApp U (h₁, v₀) →
        |h₂ - h₁| ≤ Real.exp (-200 * D_band) →
        ∃ γ : ℝ → ℝ × ℝ,
          γ h₁ = y₁ ∧
          (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂),
            G_Q (γ h) = matApp U (h, v₀) ∧
            norm2 (γ h - y₁) ≤ Real.exp (-196 * D_band)) ∧
          ∀ v : ℝ, |v - v₀| ≤ 2 * d_tile →
            ∃ s : ℝ → ℝ,
              (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂),
                |s h| ≤ 4 * d_tile ∧
                (matApp U_inv (G_Q (γ h + s h • w_Q))).2 = v ∧
                ∀ s' : ℝ, |s'| ≤ 4 * d_tile → (matApp U_inv (G_Q (γ h + s' • w_Q))).2 = v → s' = s h) ∧
              |(matApp U_inv (G_Q (γ h₂ + s h₂ • w_Q))).1 - (matApp U_inv (G_Q (γ h₁ + s h₁ • w_Q))).1| ≤
                2 * Real.exp (-200 * D_band) ∧
              norm2 ((γ h₂ + s h₂ • w_Q) - (γ h₁ + s h₁ • w_Q)) ≤
                Real.exp (-196 * D_band)) ∧
      (∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
        Φ_Q Q ((y.1 : ℂ), (y.2 : ℂ)) = ((y.1 : ℂ), (y.2 : ℂ)) ∧
        ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
          (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).1.im = 0 ∧ (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).2.im = 0 ∧
          cNorm (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
          (F.sec k_s).stepBound (x.1 i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
          (i < max Q 0 → Φ_Q (i + 1) ((y.1 : ℂ), (y.2 : ℂ)) = SD.germFwd (x.1 i) (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))))) := by
  intro b₀ D_band d_tile Q d_Q w_Q
  have hsh := r15Valley_ref_shape hD ha hd_nn hd_le hρ hx
  dsimp only at hsh
  have hdir_sh := hsh.2.2.2.2 dir_Q hdir
  obtain ⟨ctx, hctx_orb, hctx_H, _hctx_e, _hctx_j, hctx_p, hctx_u, _hctx_v, _hctx_d, _hctx_dmin,
      hctx_CB, hctx_CT, _hctx_κ, _hctx_W, _hctx_mcut, hl_le_j, hstep_all, _hblk⟩ :=
    r15Valley_ref_armCtx hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx hdir hv_norm hd_ge
  let x₀ : ℝ := ρ * D_band
  let l_ref : ℕ := firstDropSide (SL.H x) (-1) x₀
  let p_Q : ℕ := (Q + (l_ref : ℤ)).toNat
  let lam₀ : ℝ := 1 + 1 / a_ref
  have hctx_p' : ctx.p = p_Q := hctx_p
  have hpQ_cast : (p_Q : ℤ) = Q + (l_ref : ℤ) := hdir_sh.1
  have hlam₀_lt2 : lam₀ < 2 := by
    dsimp only [lam₀]; have : 1 / a_ref < 1 := (div_lt_one (by linarith)).mpr ha; linarith
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  -- Dyadic band inequalities `D_band ≤ b₀ < 2 * D_band` and threshold bounds
  have hDb_ge_L : (L_cut : ℝ) ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hDb_big)
  have hDb_ge_win : blockWinThreshold C_B ≤ D_band :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hDb_big)
  have hDb_ge_ds : 10000 * (d_shape + 10) ≤ D_band :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hDb_big)
  have hDb_ge_pow : (60000 : ℝ) ^ (10 : ℕ) ≤ D_band :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hDb_big)
  have hDb_ge_p1 : polyExpThresh (C_T * 3 ^ C_T) C_T (1 / 10000 : ℝ) ≤ D_band :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hDb_big)
  have hDb_ge_p2 : polyExpThresh (800 * C_T ^ 2 * 9 ^ C_T) (2 * C_T) (1 / 10000 : ℝ) ≤ D_band :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hDb_big)
  have hDb_ge_step : polyExpThresh (C_B * (9 * C_B ^ 2) ^ ((5 / 4 : ℝ) * C_B)) ((5 / 4 : ℝ) * C_B) (1 / 10000 : ℝ) ≤ D_band :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hDb_big)
  have hDb_ge20k : 100000 ≤ D_band := by linarith only [hDb_ge_ds, hd_nn]
  have hb_gt : max D 100 < b₀ := by
    have := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
    rwa [ENNReal.toReal_ofReal (by linarith [le_max_left D 100])] at this
  have hDb_sp := dyadicBand_spec (by linarith [le_max_left D 100] : 1 ≤ b₀)
  have hb₀_ge_D : D_band ≤ b₀ := hDb_sp.2.1
  have hb₀_lt_2D : b₀ < 2 * D_band := hDb_sp.2.2.1
  have hd_tile_pos : 0 < d_tile := by dsimp only [d_tile]; positivity
  have hd_tile_bds : (1 / 2 : ℝ) * Real.exp (-a₀ * D_band) ≤ d_tile ∧ d_tile ≤ Real.exp (-a₀ * D_band) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha₀_pos : 0 < a₀ := by linarith only [hρ.1, ha₀_lo]
    set kc : ℕ := Nat.ceil (a₀ * D_band / Real.log 2)
    have h1 : a₀ * D_band ≤ (kc : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
    have h2 : (kc : ℝ) * Real.log 2 < a₀ * D_band + Real.log 2 := by
      have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ha₀_pos.le (by linarith only [hDb_ge20k])) hlog2.le)) hlog2
      rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this; exact this
    have hd_eq : d_tile = Real.exp (-(kc : ℝ) * Real.log 2) := by
      rw [← Real.exp_log hd_tile_pos]; dsimp only [d_tile]; rw [Real.log_zpow]; congr 1; push_cast; ring
    have hhalf : (1 / 2 : ℝ) * Real.exp (-a₀ * D_band) = Real.exp (-a₀ * D_band - Real.log 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), one_div, mul_comm]
    rw [hd_eq, hhalf]; exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hd_tile_ge : (1 / 2 : ℝ) * Real.exp (-a₀ * D_band) ≤ d_tile := hd_tile_bds.1
  have hd_tile_le : d_tile ≤ Real.exp (-a₀ * D_band) := hd_tile_bds.2
  -- Depth and transfer bounds along `[min p_Q l_ref, max p_Q l_ref]`
  have hΔpQ_eq : ctx.Δ p_Q = b₀ + x₀ := by
    change ctx.H (p_Q : ℤ) - ctx.u = b₀ + x₀
    rw [hctx_H, hctx_u]
    have hsub := lowerPairMap_H_sub SL (x, x₀) (p_Q : ℤ)
    rw [show (p_Q : ℤ) - (l_ref : ℤ) = Q by omega, hHQ_eq] at hsub; exact hsub
  have hΔ_ge_x₀ : ∀ i : ℕ, inSeg p_Q l_ref i → x₀ ≤ ctx.Δ i := fun i hi => by
    change x₀ ≤ ctx.H (i : ℤ) - ctx.u; rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.1 i hi
  have hΔ_le_6D : ∀ i : ℕ, inSeg p_Q l_ref i → ctx.Δ i ≤ 6 * D_band := fun i hi => by
    have hi_piece : if dir_Q = -1 then 1 ≤ i ∧ i ≤ l_ref else l_ref ≤ i ∧ i < l_ref + firstDropSide (SL.H x) 1 x₀ := by
      have hpQ_side := hdir_sh.2.2.2.1; have hpQ_1 := hdir_sh.2.1; have hpQ_2 := hdir_sh.2.2.1
      dsimp only [inSeg] at hi
      rcases hdir with rfl | rfl
      · simp only [↓reduceIte] at hpQ_side ⊢; change p_Q < l_ref at hpQ_side; change 1 ≤ p_Q at hpQ_1; omega
      · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpQ_side ⊢
        change l_ref < p_Q at hpQ_side; change p_Q < l_ref + firstDropSide (SL.H x) 1 x₀ at hpQ_2; omega
    have hsh_i : ctx.Δ i ≤ lam₀ * ctx.Δ p_Q + d_shape := by
      change ctx.H (i : ℤ) - ctx.u ≤ lam₀ * (ctx.H (p_Q : ℤ) - ctx.u) + d_shape
      rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.2 i hi_piece p_Q ⟨min_le_left _ _, le_max_left _ _⟩
    rw [hΔpQ_eq] at hsh_i
    have hx₀_le : x₀ ≤ D_band / 384 := (mul_le_mul_of_nonneg_right hρ.2 (by linarith only [hDb_ge20k])).trans_eq (by ring)
    have hmul : lam₀ * (b₀ + x₀) ≤ 2 * (b₀ + x₀) := by
      have hx₀_nn : 0 ≤ x₀ := mul_nonneg (by linarith only [hρ.1]) (by linarith only [hDb_ge20k])
      have : 0 ≤ b₀ + x₀ := by linarith only [hb₀_ge_D, hDb_ge20k, hx₀_nn]
      nlinarith only [hlam₀_lt2, this]
    linarith only [hsh_i, hmul, hb₀_lt_2D, hx₀_le, hDb_ge_ds, hd_nn]
  have hT_arm_bd : ∀ i : ℕ, inSeg p_Q l_ref i →
      eucOpNorm (ctx.T p_Q i) ≤ C_T * (2 + 3 * D_band) ^ C_T * Real.exp (b₀ + x₀ + d_shape) := fun i hi => by
    let S_i : Finset ℕ := Finset.Icc (min p_Q i) (max p_Q i)
    have hS_ne : S_i.Nonempty := ⟨p_Q, Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩⟩
    obtain ⟨s_min, hs_mem, hs_le⟩ := Finset.exists_min_image S_i ctx.Δ hS_ne
    have hs_seg : inSeg p_Q i s_min := Finset.mem_Icc.mp hs_mem
    have hs_arm : inSeg p_Q l_ref s_min := by dsimp only [inSeg] at hi hs_seg ⊢; omega
    have hm_ge_x₀ : x₀ ≤ ctx.Δ s_min := hΔ_ge_x₀ s_min hs_arm
    have hm_le_pQ : ctx.Δ s_min ≤ b₀ + x₀ := by
      have := hs_le p_Q (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
      rwa [hΔpQ_eq] at this
    have hi_piece : if dir_Q = -1 then 1 ≤ i ∧ i ≤ l_ref else l_ref ≤ i ∧ i < l_ref + firstDropSide (SL.H x) 1 x₀ := by
      have hpQ_side := hdir_sh.2.2.2.1; have hpQ_1 := hdir_sh.2.1; have hpQ_2 := hdir_sh.2.2.1
      dsimp only [inSeg] at hi
      rcases hdir with rfl | rfl
      · simp only [↓reduceIte] at hpQ_side ⊢; change p_Q < l_ref at hpQ_side; change 1 ≤ p_Q at hpQ_1; omega
      · simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpQ_side ⊢
        change l_ref < p_Q at hpQ_side; change p_Q < l_ref + firstDropSide (SL.H x) 1 x₀ at hpQ_2; omega
    have hsh_s : ctx.Δ i ≤ lam₀ * ctx.Δ s_min + d_shape := by
      change ctx.H (i : ℤ) - ctx.u ≤ lam₀ * (ctx.H (s_min : ℤ) - ctx.u) + d_shape
      rw [hctx_H, hctx_u]; exact hdir_sh.2.2.2.2.2 i hi_piece s_min hs_seg
    have hij : i ≤ ctx.j := hi.2.trans (max_le (hctx_p' ▸ ctx.hpj) hl_le_j)
    have htr := ctx.htri (hctx_p' ▸ ctx.hpj) hij
      (fun u hu1 hu2 => hs_le u (Finset.mem_Icc.mpr ⟨hu1, hu2⟩))
    change eucOpNorm (ctx.T p_Q i) ≤
      ctx.C_T * (2 + |ctx.Δ s_min|) ^ ctx.C_T * Real.exp (ctx.Δ p_Q + ctx.Δ i - 2 * ctx.Δ s_min) at htr
    rw [hctx_CT, hΔpQ_eq] at htr
    have hm_nn : 0 ≤ ctx.Δ s_min := by
      have : 0 ≤ x₀ := mul_nonneg (by linarith [hρ.1]) (by linarith only [hDb_ge20k])
      linarith only [hm_ge_x₀, this]
    have hm_le_3D : |ctx.Δ s_min| ≤ 3 * D_band := by
      rw [abs_of_nonneg hm_nn]
      have hx₀_le : x₀ ≤ D_band / 384 := (mul_le_mul_of_nonneg_right hρ.2 (by linarith only [hDb_ge20k])).trans_eq (by ring)
      linarith only [hm_le_pQ, hb₀_lt_2D, hx₀_le, hDb_ge20k]
    have hexp_le : b₀ + x₀ + ctx.Δ i - 2 * ctx.Δ s_min ≤ b₀ + x₀ + d_shape := by
      nlinarith only [hsh_s, hlam₀_lt2, hm_nn]
    exact htr.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith only [hm_le_3D]) (by linarith only [hCT2]))
        (by linarith only [hCT2]))
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity))
  -- Apply `HasScaleTransferDisks` at scale `m_Q := 6 * D_band` on `[min p_Q l_ref, max p_Q l_ref]`
  set m_Q : ℝ := 6 * D_band
  let a_Q : ℕ := min p_Q l_ref
  let b_Q : ℕ := max p_Q l_ref
  have hwin := block_within_end_window ctx.hCB (a := a_Q) (b := b_Q) (m := m_Q) min_le_max
    (max_le (hctx_p' ▸ ctx.hpj) hl_le_j) ctx.hdepth (by rw [hctx_CB]; linarith only [hDb_ge_win, hDb_ge20k])
    (fun i hi1 hi2 => (hΔ_le_6D i ⟨hi1, hi2⟩).trans (by linarith only [hDb_ge20k]))
  -- Obtain `HasScaleTransferDisks` directly from `hGD` at `0` or `ctx.j` (using `m_Q ≥ L_cut`)!
  have hBGP := hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hdisk0_Q : HasScaleTransferDisks F k_s ctx.orb 0 W_const (L_cut : ℝ) :=
    hasScaleTransferDisks_of_mem_goodDisk SD ctx.hcons hGD (by rw [hctx_orb]; exact hBGP.2.2.2.2.1)
  have hdiskj_Q : HasScaleTransferDisks F k_s ctx.orb (ctx.j : ℤ) W_const (L_cut : ℝ) :=
    hasScaleTransferDisks_of_mem_goodDisk SD ctx.hcons hGD (by rw [hctx_orb, _hctx_j]; exact hBGP.2.2.2.2.2.1)
  have hdisk_Q : ∃ (Φ_raw : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ_raw : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      let I_Q : Finset ℤ := Finset.Icc (a_Q : ℤ) (b_Q : ℤ)
      let M_Q : ℝ := Finset.sup' I_Q ⟨(p_Q : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩⟩
        (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i))
      let rad_Q : ℝ := Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q
      (∀ ζ ∈ cBall rad_Q, Φ_raw (p_Q : ℤ) ζ = ζ) ∧
      (∀ i ∈ I_Q, Φ_raw i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ_raw i) (cBall rad_Q) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad_Q → (Φ_raw i (u, v)).1.im = 0 ∧ (Φ_raw i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ cBall rad_Q, ∀ w : ℂ × ℂ, fderiv ℂ (Φ_raw i) ζ w = cMatApp (DΦ_raw i ζ) w)) ∧
      (∀ i : ℤ, (a_Q : ℤ) ≤ i → i < (b_Q : ℤ) → ∀ ζ ∈ cBall rad_Q,
        ‖(Φ_raw i ζ).1‖ ^ 2 + ‖(Φ_raw i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
        let x₀c : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
        let w₀c : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + (Φ_raw i ζ).1, w₀c + (Φ_raw i ζ).2)
        Φ_raw (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i ∈ I_Q, ∀ ζ ∈ cBall rad_Q,
        let T_ai := transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i
        ∀ p q : Fin 2, ‖DΦ_raw i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * cNorm ζ)) := by
    have h1 : (a_Q : ℤ) ≤ (p_Q : ℤ) := by exact_mod_cast min_le_left p_Q l_ref
    have h2 : (p_Q : ℤ) ≤ (b_Q : ℤ) := by exact_mod_cast le_max_left p_Q l_ref
    have hm_ge_L : (L_cut : ℝ) ≤ m_Q := by linarith only [hDb_ge_L, hDb_ge20k]
    rcases hwin with hL | hR
    · have ha_w : (((a_Q : ℤ) - 0).natAbs : ℝ) ≤ W_const * m_Q ^ (4 / 3 : ℝ) := by
        rw [sub_zero, Int.natAbs_natCast]
        exact (hL a_Q le_rfl min_le_max).trans (le_mul_of_one_le_left (by positivity) hW1)
      have hb_w : (((b_Q : ℤ) - 0).natAbs : ℝ) ≤ W_const * m_Q ^ (4 / 3 : ℝ) := by
        rw [sub_zero, Int.natAbs_natCast]
        exact (hL b_Q min_le_max le_rfl).trans (le_mul_of_one_le_left (by positivity) hW1)
      exact hdisk0_Q m_Q hm_ge_L (a_Q : ℤ) (b_Q : ℤ) (p_Q : ℤ) h1 h2 ha_w hb_w
    · have ha_w : (((a_Q : ℤ) - (ctx.j : ℤ)).natAbs : ℝ) ≤ W_const * m_Q ^ (4 / 3 : ℝ) := by
        have heq : ((a_Q : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - a_Q := by
          have := (min_le_max : a_Q ≤ b_Q).trans (max_le (hctx_p' ▸ ctx.hpj) hl_le_j); omega
        rw [heq]; exact (hR a_Q le_rfl min_le_max).trans (le_mul_of_one_le_left (by positivity) hW1)
      have hb_w : (((b_Q : ℤ) - (ctx.j : ℤ)).natAbs : ℝ) ≤ W_const * m_Q ^ (4 / 3 : ℝ) := by
        have heq : ((b_Q : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - b_Q := by
          have := max_le (hctx_p' ▸ ctx.hpj) hl_le_j; omega
        rw [heq]; exact (hR b_Q min_le_max le_rfl).trans (le_mul_of_one_le_left (by positivity) hW1)
      exact hdiskj_Q m_Q hm_ge_L (a_Q : ℤ) (b_Q : ℤ) (p_Q : ℤ) h1 h2 ha_w hb_w
  obtain ⟨Φ_raw, DΦ_raw, hΦ_a, hΦ_reg, hΦ_step, hΦ_der⟩ := hdisk_Q
  let I_Q : Finset ℤ := Finset.Icc (a_Q : ℤ) (b_Q : ℤ)
  change (∀ ζ ∈ cBall (Real.exp (-(m_Q ^ (9 / 10 : ℝ))) /
      I_Q.sup' ⟨(p_Q : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩⟩
        (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i))),
      Φ_raw (p_Q : ℤ) ζ = ζ) at hΦ_a
  generalize hMQ_def : I_Q.sup'
      ⟨(p_Q : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩⟩
      (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i)) = M_Q
      at hΦ_a hΦ_reg hΦ_step hΦ_der
  generalize hrad_def : Real.exp (-(m_Q ^ (9 / 10 : ℝ))) / M_Q = rad_Q at hΦ_a hΦ_reg hΦ_step hΦ_der
  have hMQ_ge1 : 1 ≤ M_Q := by
    rw [← hMQ_def]
    have h1 := Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i))
      (Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_left _ _, by exact_mod_cast le_max_left _ _⟩ : (p_Q : ℤ) ∈ I_Q)
    rw [show transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) (p_Q : ℤ) = 1 by simp [transferMat, forwardTransfer]] at h1
    have hone : (1 : ℝ) ≤ eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0)
      have hn : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
      rwa [show matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) (1, 0) = (1, 0) by simp [matApp], hn, mul_one] at h
    exact hone.trans h1
  have hMQ_le : M_Q ≤ C_T * (2 + 3 * D_band) ^ C_T * Real.exp (b₀ + x₀ + d_shape) := by
    rw [← hMQ_def]
    exact Finset.sup'_le _ _ fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      let n_i : ℕ := i.toNat
      have hn_eq : (n_i : ℤ) = i := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) hi1)
      rw [← hn_eq]; exact hT_arm_bd n_i ⟨by omega, by omega⟩
  have hrad_Q_pos : 0 < rad_Q := by rw [← hrad_def]; exact div_pos (Real.exp_pos _) (by linarith only [hMQ_ge1])
  -- Quantitative estimates comparing `m_Q^(9/10)`, `M_Q`, and `rad_Q` against `100 * d_tile * exp (-b₀)`!
  have hm910 : m_Q ^ (9 / 10 : ℝ) ≤ (1 / 10000 : ℝ) * D_band := by
    have h1 : ((1 / 60000 : ℝ))⁻¹ ^ (10 : ℕ) ≤ m_Q := by
      rw [one_div, inv_inv]; linarith only [hDb_ge_pow, hDb_ge20k]
    have h2 := rpow_nine_tenths_le_mul (by norm_num : (0 : ℝ) < 1 / 60000) (by linarith only [hDb_ge20k] : 1 ≤ m_Q) h1
    exact h2.trans_eq (by ring)
  have hpoly1 : C_T * (2 + 3 * D_band) ^ C_T ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := by
    have h1 : (2 + 3 * D_band) ^ C_T ≤ 3 ^ C_T * (2 + D_band) ^ C_T := by
      rw [← Real.mul_rpow (by norm_num) (by linarith only [hDb_ge20k])]
      exact Real.rpow_le_rpow (by linarith only [hDb_ge20k]) (by linarith only [hDb_ge20k]) (by linarith only [hCT2])
    have h2 := poly_le_exp_of_ge (by positivity : 0 ≤ C_T * 3 ^ C_T) (by linarith only [hCT2])
      (by norm_num : (0 : ℝ) < 1 / 10000) hDb_ge_p1
    calc C_T * (2 + 3 * D_band) ^ C_T ≤ C_T * (3 ^ C_T * (2 + D_band) ^ C_T) :=
          mul_le_mul_of_nonneg_left h1 (by linarith only [hCT2])
      _ = C_T * 3 ^ C_T * (2 + D_band) ^ C_T := by ring
      _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := h2
  have hpoly2 : 800 * C_T ^ 2 * (2 + 3 * D_band) ^ (2 * C_T) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := by
    have h1 : (2 + 3 * D_band) ^ (2 * C_T) ≤ 9 ^ C_T * (2 + D_band) ^ (2 * C_T) := by
      have h9 : (9 : ℝ) ^ C_T = (3 : ℝ) ^ (2 * C_T) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [h9, ← Real.mul_rpow (by norm_num) (by linarith only [hDb_ge20k])]
      exact Real.rpow_le_rpow (by linarith only [hDb_ge20k]) (by linarith only [hDb_ge20k]) (by linarith only [hCT2])
    have h2 := poly_le_exp_of_ge (by positivity : 0 ≤ 800 * C_T ^ 2 * 9 ^ C_T) (by linarith only [hCT2])
      (by norm_num : (0 : ℝ) < 1 / 10000) hDb_ge_p2
    calc 800 * C_T ^ 2 * (2 + 3 * D_band) ^ (2 * C_T)
        ≤ 800 * C_T ^ 2 * (9 ^ C_T * (2 + D_band) ^ (2 * C_T)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 800 * C_T ^ 2 * 9 ^ C_T * (2 + D_band) ^ (2 * C_T) := by ring
      _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := h2
  have hMQ_exp : M_Q ≤ Real.exp (b₀ + x₀ + d_shape + (1 / 10000 : ℝ) * D_band) := by
    calc M_Q ≤ C_T * (2 + 3 * D_band) ^ C_T * Real.exp (b₀ + x₀ + d_shape) := hMQ_le
      _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) * Real.exp (b₀ + x₀ + d_shape) :=
          mul_le_mul_of_nonneg_right hpoly1 (Real.exp_pos _).le
      _ = Real.exp (b₀ + x₀ + d_shape + (1 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 1; ring
  have hds_small : d_shape + 10 ≤ (1 / 10000 : ℝ) * D_band := by linarith only [hDb_ge_ds]
  -- Show `100 * d_tile * exp (-b₀) < rad_Q / 2`!
  have hdisk_in_rad : 100 * d_tile * Real.exp (-b₀) < rad_Q / 2 := by
    rw [← hrad_def, lt_div_iff₀ two_pos, lt_div_iff₀ (by linarith only [hMQ_ge1] : 0 < M_Q),
      ← mul_lt_mul_iff_right₀ (Real.exp_pos (m_Q ^ (9 / 10 : ℝ))), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h200 : (200 : ℝ) ≤ Real.exp 6 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
      have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith only [he]
      have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by nlinarith only [h2]
      rw [h6]; nlinarith only [h2, h4]
    calc Real.exp (m_Q ^ (9 / 10 : ℝ)) * (100 * d_tile * Real.exp (-b₀) * 2 * M_Q)
        = 200 * d_tile * Real.exp (-b₀) * M_Q * Real.exp (m_Q ^ (9 / 10 : ℝ)) := by ring
      _ ≤ Real.exp 6 * Real.exp (-a₀ * D_band) * Real.exp (-b₀) *
            Real.exp (b₀ + x₀ + d_shape + (1 / 10000 : ℝ) * D_band) * Real.exp ((1 / 10000 : ℝ) * D_band) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h200 hd_tile_le hd_tile_pos.le (Real.exp_pos _).le)
              le_rfl (Real.exp_pos _).le (by positivity)) hMQ_exp (by linarith only [hMQ_ge1]) (by positivity))
              (Real.exp_le_exp.mpr hm910) (Real.exp_pos _).le (by positivity)
      _ = Real.exp (6 - a₀ * D_band + x₀ + d_shape + (2 / 10000 : ℝ) * D_band) := by
            repeat rw [← Real.exp_add]
            congr 1; ring
      _ < 1 := Real.exp_lt_one_iff.mpr (by
            have h1 : x₀ ≤ (a₀ - 1 / 512) * D_band := by
              have hρa : ρ ≤ a₀ - 1 / 512 := by linarith only [ha₀_lo, hρ.1]
              exact mul_le_mul_of_nonneg_right hρa (by linarith only [hDb_ge20k])
            linarith only [h1, hds_small, hDb_ge20k])
  -- Shift `Φ_raw` to `x`'s coordinates: `Φ_Q i ζ := Φ_raw (i + l_ref) ζ`
  let Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ := fun i ζ => Φ_raw (i + (l_ref : ℤ)) ζ
  let G_Q : ℝ × ℝ → ℝ × ℝ := fun y => ((Φ_Q 0 (y.1, y.2)).1.re, (Φ_Q 0 (y.1, y.2)).2.re)
  let DG_Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun y p q => (DΦ_raw (l_ref : ℤ) (y.1, y.2) p q).re
  have hl_mem : (l_ref : ℤ) ∈ I_Q :=
    Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩
  have hΦ0_eq : Φ_Q 0 = Φ_raw (l_ref : ℤ) := by funext ζ; dsimp only [Φ_Q]; rw [zero_add]
  have hG0 : G_Q (0, 0) = (0, 0) := by
    dsimp only [G_Q]; rw [hΦ0_eq]
    have h0 := (hΦ_reg (l_ref : ℤ) hl_mem).1
    simp only [Complex.ofReal_zero, h0, Complex.zero_re]
  -- Entrywise bound on `DΦ_raw k` for all `k ∈ I_Q` on `cBall (100 * d_tile * exp (-b₀))`
  let r_disk : ℝ := 100 * d_tile * Real.exp (-b₀)
  have hr_disk_pos : 0 < r_disk := by positivity
  have hM_ent_2MQ_all : ∀ k ∈ I_Q, ∀ ζ ∈ cBall r_disk, ∀ p q : Fin 2, ‖DΦ_raw k ζ p q‖ ≤ 2 * M_Q := fun k hk ζ hζ p q => by
    have hζ_rad : ζ ∈ cBall rad_Q := cBall_mono hr_disk_pos.le (by linarith [hdisk_in_rad, hrad_Q_pos]) hζ
    have hd_err := hΦ_der k hk ζ hζ_rad p q
    set T_Qk := transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) k
    have hT_le : eucOpNorm T_Qk ≤ M_Q := hMQ_def ▸ Finset.le_sup'
      (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i)) hk
    have hratio : Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * cNorm ζ ≤ 1 := by
      have hlt : cNorm ζ < rad_Q := (mem_cBall_iff hrad_Q_pos).mp hζ_rad
      rw [← hrad_def, lt_div_iff₀ (by linarith only [hMQ_ge1] : 0 < M_Q),
        ← mul_lt_mul_iff_right₀ (Real.exp_pos (m_Q ^ (9 / 10 : ℝ))), ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hlt
      have hrew : Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * cNorm ζ = Real.exp (m_Q ^ (9 / 10 : ℝ)) * (cNorm ζ * M_Q) := by ring
      linarith only [hlt, hrew]
    have hT_ent : ‖(T_Qk p q : ℂ)‖ ≤ eucOpNorm T_Qk := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact entry_le_eucOpNorm T_Qk p q
    calc ‖DΦ_raw k ζ p q‖
        = ‖(DΦ_raw k ζ p q - (T_Qk p q : ℂ)) + (T_Qk p q : ℂ)‖ := by abel_nf
      _ ≤ ‖DΦ_raw k ζ p q - (T_Qk p q : ℂ)‖ + ‖(T_Qk p q : ℂ)‖ := norm_add_le _ _
      _ ≤ eucOpNorm T_Qk * 1 + eucOpNorm T_Qk :=
          add_le_add (hd_err.trans (mul_le_mul_of_nonneg_left hratio (ContinuousLinearMap.opNorm_nonneg _))) hT_ent
      _ = 2 * eucOpNorm T_Qk := by ring
      _ ≤ 2 * M_Q := mul_le_mul_of_nonneg_left hT_le zero_le_two
  have hM_ent_2MQ : ∀ ζ ∈ cBall r_disk, ∀ p q : Fin 2, ‖DΦ_raw (l_ref : ℤ) ζ p q‖ ≤ 2 * M_Q := hM_ent_2MQ_all (l_ref : ℤ) hl_mem
  have hM_ent : ∀ ζ ∈ cBall r_disk, ∀ p q : Fin 2, ‖DΦ_raw (l_ref : ℤ) ζ p q‖ ≤ (1 / 2 : ℝ) * Real.exp (3 * D_band) := fun ζ hζ p q => by
    have hMQ_small : 2 * M_Q ≤ (1 / 2 : ℝ) * Real.exp (3 * D_band) := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith only [Real.exp_one_gt_d9]
      have hx₀_le : x₀ ≤ D_band / 384 := (mul_le_mul_of_nonneg_right hρ.2 (by linarith only [hDb_ge20k])).trans_eq (by ring)
      calc 2 * M_Q ≤ (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (b₀ + x₀ + d_shape + (1 / 10000 : ℝ) * D_band)) := by
            have := mul_le_mul h4 hMQ_exp (by linarith only [hMQ_ge1]) (Real.exp_pos 2).le
            linarith only [this]
        _ = (1 / 2 : ℝ) * Real.exp (2 + b₀ + x₀ + d_shape + (1 / 10000 : ℝ) * D_band) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (3 * D_band) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hb₀_lt_2D, hx₀_le, hds_small, hDb_ge20k])) (by norm_num)
    exact (hM_ent_2MQ ζ hζ p q).trans hMQ_small
  -- Apply `holo_real_deriv_and_lip_rem` on `cBall r_disk` and `hasScaleTransferDisks_det_one`!
  have hreal_holo := holo_real_deriv_and_lip_rem hr_disk_pos (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (3 * D_band))
    ((hΦ_reg (l_ref : ℤ) hl_mem).2.1.mono (cBall_mono hr_disk_pos.le (by linarith [hdisk_in_rad, hrad_Q_pos])))
    (fun u v huv => (hΦ_reg (l_ref : ℤ) hl_mem).2.2.1 u v (cBall_mono hr_disk_pos.le (by linarith [hdisk_in_rad, hrad_Q_pos]) huv))
    (fun ζ hζ w => (hΦ_reg (l_ref : ℤ) hl_mem).2.2.2 ζ (cBall_mono hr_disk_pos.le (by linarith [hdisk_in_rad, hrad_Q_pos]) hζ) w)
    hM_ent
  have hdet_c : ∀ ζ ∈ cBall rad_Q, (DΦ_raw (l_ref : ℤ) ζ).det = 1 := fun ζ hζ =>
    hasScaleTransferDisks_det_one SD hdet_step (fun i => (ctx.hcons.2 i).1)
      (fun i => by rw [hctx_orb]; exact hx.2.1 _)
      (by exact_mod_cast min_le_left p_Q l_ref) (by exact_mod_cast le_max_left p_Q l_ref) hrad_Q_pos
      hΦ_a (fun i hi => ⟨(hΦ_reg i hi).2.1, (hΦ_reg i hi).2.2.2⟩) hΦ_step (l_ref : ℤ) hl_mem ζ hζ
  -- Identify `transferMat ctx.orb p_Q l_ref = transferMat x.1 Q 0`
  have htr_sh : transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) (l_ref : ℤ) =
      transferMat (F.sec k_s).returnDeriv x.1 Q 0 := by
    rw [hctx_orb]
    have hsh_orb : (lowerPairMap SL (x, x₀)).1.1 = fun s : ℤ => x.1 (-(l_ref : ℤ) + s) :=
      funext fun s => by change x.1 (s + -(l_ref : ℤ)) = _; rw [add_comm]
    rw [hsh_orb, transferMat_shift (F.sec k_s).returnDeriv x.1 (-(l_ref : ℤ)) (p_Q : ℤ) (l_ref : ℤ)]
    congr 1 <;> omega
  have hwQ_norm : norm2 w_Q ≤ 2 * Real.exp (-b₀) := by
    have hd_pos : 0 < d_Q := lt_of_lt_of_le (by positivity) hd_ge
    dsimp only [w_Q]; rw [norm2_smul_eq', abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos]
    have hd_inv : d_Q⁻¹ ≤ Real.sqrt 2 := by simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hd_ge
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc Real.exp (-b₀) / d_Q * norm2 v_Q = Real.exp (-b₀) * (d_Q⁻¹ * norm2 v_Q) := by rw [div_eq_mul_inv]; ring
      _ ≤ Real.exp (-b₀) * (2 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul (hd_inv.trans hsqrt2) hv_norm (norm2_nonneg' _) zero_le_two) (Real.exp_pos _).le
      _ = 2 * Real.exp (-b₀) := by ring
  -- Derivative, det=1, operator norm, and velocity bounds on `norm2 y ≤ 50 * d_tile * exp (-b₀)`!
  have hG_props : ∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      HasFDerivAt G_Q (matCLM (DG_Q y)) y ∧
      (DG_Q y).det = 1 ∧
      eucOpNorm (DG_Q y) ≤ Real.exp (3 * D_band) ∧
      eucOpNorm (adj2 (DG_Q y)) ≤ Real.exp (3 * D_band) ∧
      norm2 (matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1)) ≤
        η_bin + Real.exp (-(1 / 2000 : ℝ) * D_band) := fun y hy => by
    have hy_lt : norm2 y < r_disk := by dsimp only [r_disk]; linarith [hr_disk_pos]
    have hfd_y := hreal_holo.1 y hy_lt
    have hy_cBall : ((y.1 : ℂ), (y.2 : ℂ)) ∈ cBall r_disk := by
      rw [mem_cBall_iff hr_disk_pos, cNorm_ofReal_pair]; exact hy_lt
    have hy_rad : ((y.1 : ℂ), (y.2 : ℂ)) ∈ cBall rad_Q :=
      cBall_mono hr_disk_pos.le (by linarith [hdisk_in_rad, hrad_Q_pos]) hy_cBall
    have hdet1 : (DG_Q y).det = 1 := by
      have hdc := hdet_c _ hy_rad
      have hre := congrArg Complex.re hdc
      rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, Complex.mul_re,
        hfd_y.2 0 0, hfd_y.2 1 1, hfd_y.2 0 1, hfd_y.2 1 0] at hre
      rw [Matrix.det_fin_two]; simpa [DG_Q] using hre
    have hop_le : eucOpNorm (DG_Q y) ≤ Real.exp (3 * D_band) := by
      have hent : ∀ p q : Fin 2, |DG_Q y p q| ≤ (1 / 2 : ℝ) * Real.exp (3 * D_band) := fun p q =>
        (Complex.abs_re_le_norm _).trans (hM_ent _ hy_cBall p q)
      exact (eucOpNorm_le_two_mul_max_entry (by positivity) hent).trans_eq (by ring)
    have hadj_le : eucOpNorm (adj2 (DG_Q y)) ≤ Real.exp (3 * D_band) := by
      rw [eucOpNorm_adj2_eq]; exact hop_le
    -- Velocity estimate (`R15` L138 & L142)
    have hvel_y : norm2 (matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1)) ≤
        η_bin + Real.exp (-(1 / 2000 : ℝ) * D_band) := by
      let T_Ql := transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) (l_ref : ℤ)
      have hdecomp : matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1) =
          (matApp U_inv (matApp T_Ql w_Q) - (0, 1)) + matApp U_inv (matApp (DG_Q y - T_Ql) w_Q) := by
        ext <;> simp [matApp] <;> ring
      have htri := (congrArg norm2 hdecomp).trans_le (norm2_add_le' _ _)
      have hW_term : norm2 (matApp U_inv (matApp T_Ql w_Q) - (0, 1)) ≤ η_bin := by
        dsimp only [T_Ql]; rw [htr_sh]; exact hW_close
      have hdiff_ent : ∀ p q : Fin 2, |(DG_Q y - T_Ql) p q| ≤
          M_Q * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * (50 * d_tile * Real.exp (-b₀))) := fun p q => by
        have hd := hΦ_der (l_ref : ℤ) hl_mem ((y.1 : ℂ), (y.2 : ℂ)) hy_rad p q
        have hT_le : eucOpNorm T_Ql ≤ M_Q := hMQ_def ▸ Finset.le_sup'
          (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (p_Q : ℤ) i)) hl_mem
        have hc : cNorm ((y.1 : ℂ), (y.2 : ℂ)) = norm2 y := cNorm_ofReal_pair y
        have hre : |(DG_Q y - T_Ql) p q| ≤ ‖DΦ_raw (l_ref : ℤ) (y.1, y.2) p q - (T_Ql p q : ℂ)‖ := by
          change |(DΦ_raw (l_ref : ℤ) (y.1, y.2) p q).re - T_Ql p q| ≤ _
          simpa using Complex.abs_re_le_norm (DΦ_raw (l_ref : ℤ) (y.1, y.2) p q - (T_Ql p q : ℂ))
        have hMQ_pos : 0 ≤ M_Q := by linarith only [hMQ_ge1]
        have hcoeff_nn : 0 ≤ Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q := mul_nonneg (Real.exp_pos _).le hMQ_pos
        calc |(DG_Q y - T_Ql) p q| ≤ eucOpNorm T_Ql * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * cNorm ((y.1 : ℂ), (y.2 : ℂ))) := hre.trans hd
          _ ≤ M_Q * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * (50 * d_tile * Real.exp (-b₀))) := by
              rw [hc]
              exact mul_le_mul hT_le (mul_le_mul_of_nonneg_left hy hcoeff_nn)
                (mul_nonneg hcoeff_nn (norm2_nonneg' _)) hMQ_pos
      have hdiff_op : eucOpNorm (DG_Q y - T_Ql) ≤
          2 * M_Q * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * (50 * d_tile * Real.exp (-b₀))) :=
        (eucOpNorm_le_two_mul_max_entry (by have := hMQ_ge1; positivity) hdiff_ent).trans_eq (by ring)
      have hrem_bd : norm2 (matApp U_inv (matApp (DG_Q y - T_Ql) w_Q)) ≤ Real.exp (-(1 / 2000 : ℝ) * D_band) := by
        have h2x : 2 * x₀ ≤ (a₀ - 1 / 512) * D_band := by
          have : 2 * ρ ≤ a₀ - 1 / 512 := by linarith only [ha₀_lo]
          calc 2 * x₀ = (2 * ρ) * D_band := by ring
            _ ≤ (a₀ - 1 / 512) * D_band := mul_le_mul_of_nonneg_right this (by linarith only [hDb_ge20k])
        calc norm2 (matApp U_inv (matApp (DG_Q y - T_Ql) w_Q))
            ≤ U_inv_norm * (eucOpNorm (DG_Q y - T_Ql) * norm2 w_Q) := by
              calc norm2 (matApp U_inv (matApp (DG_Q y - T_Ql) w_Q))
                  ≤ eucOpNorm U_inv * norm2 (matApp (DG_Q y - T_Ql) w_Q) := norm2_matApp_le_eucOpNorm _ _
                _ ≤ U_inv_norm * (eucOpNorm (DG_Q y - T_Ql) * norm2 w_Q) :=
                    mul_le_mul hUi_bd (norm2_matApp_le_eucOpNorm _ _) (norm2_nonneg' _) hUin.le
          _ ≤ U_inv_norm * ((2 * M_Q * (Real.exp (m_Q ^ (9 / 10 : ℝ)) * M_Q * (50 * d_tile * Real.exp (-b₀)))) *
                (2 * Real.exp (-b₀))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hdiff_op hwQ_norm (norm2_nonneg' _) (by have := hMQ_ge1; positivity)) hUin.le
          _ ≤ Real.exp (-(1 / 2000 : ℝ) * D_band) :=
              qDisk_vel_rem_bound hDb_ge20k hCT2 hMQ_ge1 hd_tile_pos hUin hMQ_le hpoly2 hm910 hd_tile_le hUi_exp hds_small h2x
      linarith only [htri, hW_term, hrem_bd]
    exact ⟨by simpa only [G_Q, hΦ0_eq] using hfd_y.1, hdet1, hop_le, hadj_le, hvel_y⟩
  -- Uniform smallness `cNorm (Φ_raw k y) ≤ exp (-(5/10000) D_band)` & `stepBound ≤ exp ((1/10000) D_band)` on `I_Q`
  have hΦ_small_all : ∀ {y : ℝ × ℝ}, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      ∀ k ∈ I_Q, cNorm (Φ_raw k ((y.1 : ℂ), (y.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
        (F.sec k_s).stepBound (ctx.orb k) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := by
    intro y hy k hk
    have hk_bds := Finset.mem_Icc.mp hk
    set kn : ℕ := k.toNat
    have hkn_eq : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hkn_in : inSeg p_Q l_ref kn := by dsimp only [inSeg]; rw [← hkn_eq] at hk_bds; dsimp only [a_Q, b_Q] at hk_bds; omega
    have hkn_le_j : kn ≤ ctx.j := hkn_in.2.trans (max_le (hctx_p' ▸ ctx.hpj) hl_le_j)
    have hdepth_CB : ∀ i : ℕ, i ≤ ctx.j → ((min i (ctx.j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ ctx.H (i : ℤ) - ctx.u := by
      have := ctx.hdepth; rwa [hctx_CB] at this
    have hsb_k : (F.sec k_s).stepBound (ctx.orb k) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) := by
      rw [← hkn_eq]
      exact qDisk_stepBound_exp_le hCB6 hDb_ge20k hkn_le_j hDb_ge_step (hΔ_le_6D kn hkn_in)
        (by have h := hdepth_CB kn hkn_le_j; change _ ≤ ctx.Δ kn at h; exact h) (hstep_all (kn : ℤ))
    have he7 : (800 : ℝ) ≤ Real.exp 7 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith only [he]
      have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by nlinarith only [h2]
      have h6 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by nlinarith only [h2, h4]
      rw [h7]; nlinarith only [he, h6]
    have hcN_le : cNorm (Φ_raw k ((y.1 : ℂ), (y.2 : ℂ))) ≤ 16 * M_Q * norm2 y :=
      qDisk_cNorm_le_of_fderiv hr_disk_pos (by linarith only [hdisk_in_rad, hrad_Q_pos]) hMQ_ge1
        (hΦ_reg k hk).1 (hΦ_reg k hk).2.1 (hΦ_reg k hk).2.2.2 (hM_ent_2MQ_all k hk)
        (by dsimp only [r_disk]; linarith only [hy, hr_disk_pos])
    refine ⟨?_, hsb_k⟩
    calc cNorm (Φ_raw k ((y.1 : ℂ), (y.2 : ℂ))) ≤ 16 * M_Q * (50 * d_tile * Real.exp (-b₀)) :=
          hcN_le.trans (mul_le_mul_of_nonneg_left hy (by linarith only [hMQ_ge1]))
      _ = 800 * M_Q * d_tile * Real.exp (-b₀) := by ring
      _ ≤ Real.exp 7 * Real.exp (b₀ + x₀ + d_shape + (1 / 10000 : ℝ) * D_band) *
            Real.exp (-a₀ * D_band) * Real.exp (-b₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul he7 hMQ_exp (by linarith only [hMQ_ge1]) (Real.exp_pos _).le)
            hd_tile_le hd_tile_pos.le (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (7 + x₀ + d_shape + (1 / 10000 : ℝ) * D_band - a₀ * D_band) := by
          repeat rw [← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) := Real.exp_le_exp.mpr (by
          have h1 : x₀ ≤ (a₀ - 1 / 512) * D_band :=
            mul_le_mul_of_nonneg_right (by linarith only [ha₀_lo, hρ.1]) (by linarith only [hDb_ge20k])
          linarith only [h1, hds_small, hDb_ge20k])
  have hi_shift : ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 → (a_Q : ℤ) ≤ i + (l_ref : ℤ) ∧ i + (l_ref : ℤ) ≤ (b_Q : ℤ) := fun i hi1 hi2 => by
    dsimp only [a_Q, b_Q]; rw [Nat.cast_min, Nat.cast_max, hpQ_cast]
    rcases le_total Q 0 with hQ | hQ
    · rw [min_eq_left hQ] at hi1; rw [max_eq_right hQ] at hi2
      exact ⟨(min_le_left _ _).trans (by omega), (by omega : i + (l_ref : ℤ) ≤ (l_ref : ℤ)).trans (le_max_right _ _)⟩
    · rw [min_eq_right hQ] at hi1; rw [max_eq_left hQ] at hi2
      exact ⟨(min_le_right _ _).trans (by omega), (by omega : i + (l_ref : ℤ) ≤ Q + (l_ref : ℤ)).trans (le_max_left _ _)⟩
  have hctx_orb_eq : ∀ k : ℤ, ctx.orb k = x.1 (k - (l_ref : ℤ)) := fun k => by
    rw [hctx_orb]; change x.1 (k + -(l_ref : ℤ)) = x.1 (k - (l_ref : ℤ)); rw [sub_eq_add_neg]
  -- Real orbit matching along `[min Q 0, max Q 0]`
  have hmatch_all : ∀ {orb' : ℤ → Torus} {y : ℝ × ℝ},
      norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
      orb' Q ∉ B_torus →
      (F.sec k_s).sheet (orb' Q) = (F.sec k_s).sheet (x.1 Q) →
      (F.sec k_s).energy (orb' Q) - (F.sec k_s).energy (x.1 Q) = y.2 →
      (∃ m₀ : ℤ, F.phaseLift k_s (orb' Q) + (m₀ : ℝ) - F.phaseLift k_s (x.1 Q) = y.1) →
      ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
        (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (x.1 i) ∧
        (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (x.1 i) = (Φ_Q i (y.1, y.2)).2.re ∧
        ∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (x.1 i) = (Φ_Q i (y.1, y.2)).1.re := by
    intro orb' y hy horb' hnotB hshQ henQ hphQ
    have hy_rad : ((y.1 : ℂ), (y.2 : ℂ)) ∈ cBall rad_Q :=
      cBall_mono hr_disk_pos.le (by linarith only [hdisk_in_rad, hrad_Q_pos])
        (by rw [mem_cBall_iff hr_disk_pos, cNorm_ofReal_pair]; dsimp only [r_disk]; linarith only [hy, hr_disk_pos])
    let orb'_sh : ℤ → Torus := fun k => orb' (k - (l_ref : ℤ))
    have horb'_sh : ∀ k : ℤ, orb'_sh k ∈ F.goodCarrier k_s ∧ orb'_sh (k + 1) = (F.sec k_s).returnMap (orb'_sh k) := fun k => by
      dsimp only [orb'_sh]; rw [show k + 1 - (l_ref : ℤ) = (k - (l_ref : ℤ)) + 1 by omega]; exact horb' _
    have horb_gc : ∀ k : ℤ, ctx.orb k ∈ F.goodCarrier k_s ∧ ctx.orb (k + 1) = (F.sec k_s).returnMap (ctx.orb k) :=
      fun k => ⟨(ctx.hcons.2 k).1, (ctx.hcons.2 k).2.2.1⟩
    have ha_le_p : (a_Q : ℤ) ≤ (p_Q : ℤ) := by exact_mod_cast min_le_left p_Q l_ref
    have hp_le_b : (p_Q : ℤ) ≤ (b_Q : ℤ) := by exact_mod_cast le_max_left p_Q l_ref
    have hbr := real_branch_consistency_seg SD hB0 hB_step hB_avoid ha_le_p hp_le_b
      horb_gc horb'_sh (by dsimp only [orb'_sh]; rwa [show (p_Q : ℤ) - (l_ref : ℤ) = Q by omega])
      (fun k hk1 hk2 => (hΦ_reg k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)).2.2.1 y.1 y.2 hy_rad)
      (fun k hk1 hk2 => by
        have hre := (hΦ_reg k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)).2.2.1 y.1 y.2 hy_rad
        have hB2 := (SD.germ_spec (horb_gc k).1).1
        have hsm := hΦ_small_all hy k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
        have hsmall : cNorm (Φ_raw k ((y.1 : ℂ), (y.2 : ℂ))) < ((F.sec k_s).stepBound (ctx.orb k))⁻¹ :=
          hsm.1.trans_lt ((Real.exp_lt_exp.mpr (show -(5 / 10000 : ℝ) * D_band < -(1 / 10000 : ℝ) * D_band by linarith only [hDb_ge20k])).trans_le
            (by rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]; exact inv_anti₀ (by linarith only [hB2]) hsm.2))
        have hsq := pow_lt_pow_left₀ hsmall (cNorm_nonneg _) two_ne_zero
        rw [cNorm_sq] at hsq; unfold cNormSq at hsq
        rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hsq
        linarith only [hsq])
      (fun k hk1 hk2 => (hΦ_step k hk1 hk2 _ hy_rad).2)
      (by
        have horb'_p : orb'_sh (p_Q : ℤ) = orb' Q := by dsimp only [orb'_sh]; congr 1; omega
        have hctx_p2 : ctx.orb (p_Q : ℤ) = x.1 Q := by rw [hctx_orb_eq]; exact congrArg x.1 (by omega)
        rw [horb'_p, hctx_p2, hΦ_a _ hy_rad]; exact ⟨hshQ, henQ, hphQ⟩)
    intro i hi1 hi2
    have ⟨h1, h2⟩ := hi_shift i hi1 hi2
    have hbi := hbr (i + (l_ref : ℤ)) h1 h2
    dsimp only [orb'_sh] at hbi; rw [add_sub_cancel_right, hctx_orb_eq, add_sub_cancel_right] at hbi
    exact hbi
  -- Germ recursion & uniform smallness along `[min Q 0, max Q 0]`
  have hgerm_rec : ∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      Φ_Q Q ((y.1 : ℂ), (y.2 : ℂ)) = ((y.1 : ℂ), (y.2 : ℂ)) ∧
      ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
        (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).1.im = 0 ∧ (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).2.im = 0 ∧
        cNorm (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
        (F.sec k_s).stepBound (x.1 i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
        (i < max Q 0 → Φ_Q (i + 1) ((y.1 : ℂ), (y.2 : ℂ)) = SD.germFwd (x.1 i) (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ)))) := fun y hy => by
    have hy_rad : ((y.1 : ℂ), (y.2 : ℂ)) ∈ cBall rad_Q :=
      cBall_mono hr_disk_pos.le (by linarith only [hdisk_in_rad, hrad_Q_pos])
        (by rw [mem_cBall_iff hr_disk_pos, cNorm_ofReal_pair]; dsimp only [r_disk]; linarith only [hy, hr_disk_pos])
    refine ⟨by change Φ_raw (Q + (l_ref : ℤ)) _ = _; rw [← hpQ_cast]; exact hΦ_a _ hy_rad, fun i hi1 hi2 => ?_⟩
    have ⟨h1, h2⟩ := hi_shift i hi1 hi2; have hmem : i + (l_ref : ℤ) ∈ I_Q := Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hre := (hΦ_reg _ hmem).2.2.1 y.1 y.2 hy_rad; have hsm := hΦ_small_all hy _ hmem
    have hcorb : ctx.orb (i + (l_ref : ℤ)) = x.1 i := by rw [hctx_orb_eq, add_sub_cancel_right]
    rw [hcorb] at hsm; refine ⟨hre.1, hre.2, hsm.1, hsm.2, fun hilt => ?_⟩
    have hlt_b : i + (l_ref : ℤ) < (b_Q : ℤ) := by have ⟨_, h2'⟩ := hi_shift (i + 1) (by omega) (by omega); omega
    have hst := (hΦ_step (i + (l_ref : ℤ)) h1 hlt_b _ hy_rad).2
    have hgc_i : x.1 i ∈ F.goodCarrier k_s := hcorb ▸ (ctx.hcons.2 (i + (l_ref : ℤ))).1
    have hB2 := (SD.germ_spec hgc_i).1
    have hlt_inv : cNorm (Φ_raw (i + (l_ref : ℤ)) ((y.1 : ℂ), (y.2 : ℂ))) < ((F.sec k_s).stepBound (x.1 i))⁻¹ :=
      hsm.1.trans_lt ((Real.exp_lt_exp.mpr (show -(5 / 10000 : ℝ) * D_band < -(1 / 10000 : ℝ) * D_band by linarith only [hDb_ge20k])).trans_le
        (by rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]; exact inv_anti₀ (by linarith only [hB2]) hsm.2))
    have hgf := (SD.germ_spec hgc_i).2.2.2.1 _ ((mem_cBall_iff (inv_pos.mpr (by linarith only [hB2]))).mpr hlt_inv)
    change Φ_raw (i + 1 + (l_ref : ℤ)) _ = SD.germFwd (x.1 i) (Φ_raw (i + (l_ref : ℤ)) _)
    rw [show i + 1 + (l_ref : ℤ) = (i + (l_ref : ℤ)) + 1 by omega, hst, hcorb, hgf]
  refine ⟨Φ_Q, DG_Q, hG0, hG_props, hmatch_all, fun {y₁ h₁ h₂ v₀} hy₁ hGy₁ hh12 =>
    qDisk_column_lift_tail hDb_ge20k hb₀_lt_2D ha₀_hi hd_tile_pos hd_tile_ge hUn hUU hUU'
      hU_bd hU_exp hη_nn hη_le hwQ_norm hG_props
      (fun y₀ hy₀ R hR1 hR2 ya yb hya hyb => by simpa only [G_Q, hΦ0_eq] using hreal_holo.2 y₀ hy₀ R hR1 hR2 ya yb hya hyb)
      hy₁ hGy₁ hh12, hgerm_rec⟩

end

end SmallParameterStandardMap.TwoPeak.R18
