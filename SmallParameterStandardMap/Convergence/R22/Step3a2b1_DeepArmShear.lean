module

public import SmallParameterStandardMap.Convergence.R22.Step3a1_DeepBlockShear
public import SmallParameterStandardMap.Convergence.R22.Step2b1b_DeepArmMotion
public import SmallParameterStandardMap.Excursions.AnalyticDiskTools

@[expose] public section

/-!
# R22 Step 3a2b1: Deep-Block Chain Holomorphic Shear & Quantitative Bounds (`R22` L109–113)

Constructs the holomorphic moving-frame shear across deep blocks from `HasScaleTransferDisks` and
`DeepArmMotionOutput`:
1. `cJacDet_eq_one_of_sectionLiftStep_chain`: proves `cJacDet (Φ i) ζ = 1` on `U_disk` for every
   `i ∈ [t₁, t₂]` by invariance under `cJacDet germFwd = 1`.
2. `exists_shear_entry_threshold`: finds `M_sh ≥ 4` so `64 * (2 * C_tr * exp 2 * (2 + m)^{C_tr + C_adj}) ≤ exp m`.
3. `single_deep_block_shear_bound`: holomorphic block shear `U t` on `ball 0 (exp (2 * κ * m))` with
   `IsFrameShearC`, `‖U t‖ ≤ exp (3 * m)` on `closedBall 0 (exp (κ * m))`, low-coefficient bound
   `≤ 2^k * exp (3 * m)`, and degree-`q` remainder & derivative bounds on `closedBall 0 T`
   (works for both standard `eucCompC` and `valleyAltCompC`).
4. `deep_block_chain_shear_sum`: sums `U_blk` over a chain of deep blocks, yielding `IsFrameShearC`
   for `blockCompCLM`, geometric tail remainder & derivative bounds (`C * exp ((3 - (q + 1) * κ) * M_lo)`),
   and low-coefficient bounds (`L * 2^k * exp (3 * M_hi)`).
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Unit Complex Jacobian Determinant Along `HasScaleTransferDisks` Chains -/

private lemma isOpen_eucBallC_local (r : ℝ) :
    IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } :=
  isOpen_lt (by fun_prop) continuous_const

/-- Along any segment `[t₁, t₂]` with `a ∈ [t₁, t₂]`, if `Φ : ℤ → ℂ × ℂ → ℂ × ℂ` satisfies
`Φ a = id` on `U_disk` and the one-step `sectionLiftStep` recurrence with `cJacDet germFwd = 1`
on each step ball, then `cJacDet (Φ i) ζ = 1` for all `i ∈ [t₁, t₂]` and `ζ ∈ U_disk`. -/
lemma cJacDet_eq_one_of_sectionLiftStep_chain {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {orb : ℤ → Torus}
    {t₁ t₂ a : ℤ} (h₁ : t₁ ≤ a) (h₂ : a ≤ t₂) {rad : ℝ}
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}
    (hΦ_a : ∀ ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }, Φ a ζ = ζ)
    (hΦ_diff : ∀ i ∈ Finset.Icc t₁ t₂,
      DifferentiableOn ℂ (Φ i) { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 },
      ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k).sheet (orb i)
      let base := F.sectionLiftStep k sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
      Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2))
    (hstep_det : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
        DifferentiableOn ℂ germFwd { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } ∧
        (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 →
          let x₀ : ℂ := (F.phaseLift k (orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k).energy (orb i) : ℂ)
          let sh₀ : Bool := (F.sec k).sheet (orb i)
          let base := F.sectionLiftStep k sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
          germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
        (∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 → cJacDet germFwd ζ = 1)) :
    ∀ i ∈ Finset.Icc t₁ t₂, ∀ ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 },
      cJacDet (Φ i) ζ = 1 := by
  set U := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U := isOpen_eucBallC_local rad
  have hstep_inv : ∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U, cJacDet (Φ (i + 1)) ζ = cJacDet (Φ i) ζ := by
    intro i hi1 hi2 ζ hζ
    obtain ⟨germFwd, hgd, hgeq, hgdet⟩ := hstep_det i hi1 hi2
    have hΦi_mem := (hΦ_step i hi1 hi2 ζ hζ).1
    have hgi_open : IsOpen { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
      isOpen_eucBallC_local _
    have hda_g : DifferentiableAt ℂ germFwd (Φ i ζ) := hgd.differentiableAt (hgi_open.mem_nhds hΦi_mem)
    have hda_Φ : DifferentiableAt ℂ (Φ i) ζ :=
      (hΦ_diff i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩)).differentiableAt (hU_open.mem_nhds hζ)
    have hev : Φ (i + 1) =ᶠ[𝓝 ζ] (germFwd ∘ Φ i) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hζ) fun w hw => by
        have hs := hΦ_step i hi1 hi2 w hw
        exact hs.2.trans (hgeq (Φ i w) hs.1).symm
    have hfd_eq : fderiv ℂ (Φ (i + 1)) ζ = fderiv ℂ (germFwd ∘ Φ i) ζ := hev.fderiv_eq
    have hcjac_eq : cJacDet (Φ (i + 1)) ζ = cJacDet (germFwd ∘ Φ i) ζ := by
      unfold cJacDet; rw [hfd_eq]
    rw [hcjac_eq, cJacDet_comp hda_g hda_Φ, hgdet (Φ i ζ) hΦi_mem, one_mul]
  have hdet_a : ∀ ζ ∈ U, cJacDet (Φ a) ζ = 1 := fun ζ hζ => by
    have hev : Φ a =ᶠ[𝓝 ζ] id := Filter.eventually_of_mem (hU_open.mem_nhds hζ) hΦ_a
    have hfd : fderiv ℂ (Φ a) ζ = fderiv ℂ id ζ := hev.fderiv_eq
    have hc : cJacDet (Φ a) ζ = cJacDet id ζ := by unfold cJacDet; rw [hfd]
    rw [hc, cJacDet_id]
  intro i hi ζ hζ
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  by_cases hia : a ≤ i
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hia)
    have hi_eq : i = a + (d : ℤ) := by omega
    have hup : ∀ n : ℕ, a + (n : ℤ) ≤ t₂ → cJacDet (Φ (a + (n : ℤ))) ζ = cJacDet (Φ a) ζ := fun n => by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have heq : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
        rw [heq, hstep_inv (a + n) (by omega) (by omega) ζ hζ]
        exact ih (by omega)
    rw [hi_eq, hup d (by omega), hdet_a ζ hζ]
  · push Not at hia
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hia.le)
    have ha_eq : a = i + (d : ℤ) := by omega
    have hdown : ∀ n : ℕ, i + (n : ℤ) ≤ t₂ → cJacDet (Φ (i + (n : ℤ))) ζ = cJacDet (Φ i) ζ := fun n => by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have heq : i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 := by push_cast; ring
        rw [heq, hstep_inv (i + n) (by omega) (by omega) ζ hζ]
        exact ih (by omega)
    rw [← hdown d (by omega), ← ha_eq]
    exact hdet_a ζ hζ

/-! ## 2. Polynomial-vs-Exponential Threshold & Single Deep-Block Shear Bound -/

/-- Threshold `M_sh ≥ 4` such that `64 * (2 * C_tr * exp 2 * (2 + m)^{C_tr + C_adj}) ≤ exp m`
for all `m ≥ M_sh`. -/
lemma exists_shear_entry_threshold {C_tr C_adj : ℝ} (hCtr : 1 ≤ C_tr) (_hCadj : 1 ≤ C_adj) :
    ∃ M_sh : ℝ, 4 ≤ M_sh ∧ ∀ m : ℝ, M_sh ≤ m →
      64 * (2 * C_tr * Real.exp 2 * (2 + m) ^ (C_tr + C_adj)) ≤ Real.exp m := by
  set K : ℝ := 128 * C_tr * Real.exp 2
  set P : ℝ := C_tr + C_adj
  have hK : 0 < K := by dsimp [K]; positivity
  have htend : Tendsto (fun m : ℝ => K * (2 + m) ^ P * Real.exp (-m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ P * Real.exp (-x)) atTop (𝓝 0) := by
      have h := (isLittleO_rpow_exp_atTop (s := P)).tendsto_div_nhds_zero
      exact h.congr fun x => by rw [div_eq_mul_inv, Real.exp_neg]
    have h1 := h0.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    have h2 : Tendsto (fun m : ℝ => (K * Real.exp 2) * ((2 + m) ^ P * Real.exp (-(2 + m)))) atTop (𝓝 0) := by
      simpa using h1.const_mul (K * Real.exp 2)
    refine h2.congr fun m => ?_
    simp only [neg_add, Real.exp_add]
    have hcancel : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    calc (K * Real.exp 2) * ((2 + m) ^ P * (Real.exp (-2) * Real.exp (-m)))
        = K * (Real.exp 2 * Real.exp (-2)) * (2 + m) ^ P * Real.exp (-m) := by ring
      _ = K * (2 + m) ^ P * Real.exp (-m) := by rw [hcancel, mul_one]
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨max M₁ 4, le_max_right _ _, fun m hm => ?_⟩
  have hlt := hM₁ m (le_trans (le_max_left _ _) hm)
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hle : K * (2 + m) ^ P ≤ Real.exp m := by
    have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos m).le
    rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  calc 64 * (2 * C_tr * Real.exp 2 * (2 + m) ^ (C_tr + C_adj))
      = K * (2 + m) ^ P := by dsimp [K, P]; ring
    _ ≤ Real.exp m := hle

/-- **Single deep-block holomorphic shear bound (`R22` L109–113):**
given a holomorphic block transfer `Φ` on `U_disk` mapping `u_src t ↦ u_dst t` on `ball 0 (exp (2 * κ * m))`
with `cJacDet Φ = 1`, entrywise derivative bound `‖DΦ ζ p q‖ ≤ B_T` (`64 * B_T ≤ exp m`),
and holomorphic unit-bracket complements `D_src, D_dst` bounded by `4 * exp m` (covering both
`eucCompC` and `valleyAltCompC`), the block shear
`U t := det2C (D_dst t) (fderiv ℂ Φ (u_src t) (D_src t))`
is holomorphic on `ball 0 (exp (2 * κ * m))`, real-valued on `ℝ`, satisfies `IsFrameShearC`,
and enjoys `‖U t‖ ≤ exp (3 * m)` on `closedBall 0 (exp (κ * m))` plus the degree-`q` Taylor
coefficient, remainder, and derivative bounds of `deep_block_shear_taylor_bounds`. -/
theorem single_deep_block_shear_bound {κ m B_T T : ℝ} {q : ℕ}
    (hκ : 0 < κ) (hm : 0 < m) (hBT_nn : 0 ≤ B_T) (hBT_le : 64 * B_T ≤ Real.exp m)
    (hT : 0 ≤ T) (hTR : T + 1 ≤ Real.exp (κ * m))
    {rad : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ} {DΦ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {u_src u_dst D_src D_dst : ℂ → ℂ × ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_real : ∀ x y : ℝ, ‖(x : ℂ)‖ ^ 2 + ‖(y : ℂ)‖ ^ 2 < rad ^ 2 →
      (Φ (x, y)).1.im = 0 ∧ (Φ (x, y)).2.im = 0)
    (hΦ_det : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → cJacDet Φ ζ = 1)
    (hΦ_fderiv : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ w : ℂ × ℂ,
      fderiv ℂ Φ ζ w = (DΦ ζ 0 0 * w.1 + DΦ ζ 0 1 * w.2, DΦ ζ 1 0 * w.1 + DΦ ζ 1 1 * w.2))
    (hDΦ_bd : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ p q : Fin 2, ‖DΦ ζ p q‖ ≤ B_T)
    (hu_src_diff : DifferentiableOn ℂ u_src (ball (0 : ℂ) (Real.exp (2 * κ * m))))
    (hu_src_real : ∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (u_src x).1.im = 0 ∧ (u_src x).2.im = 0)
    (hu_src_in : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
      ‖(u_src t).1‖ ^ 2 + ‖(u_src t).2‖ ^ 2 < rad ^ 2)
    (hmap_eq : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), Φ (u_src t) = u_dst t)
    (hDsrc_diff : DifferentiableOn ℂ D_src (ball (0 : ℂ) (Real.exp (2 * κ * m))))
    (hDdst_diff : DifferentiableOn ℂ D_dst (ball (0 : ℂ) (Real.exp (2 * κ * m))))
    (hDsrc_real : ∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (D_src x).1.im = 0 ∧ (D_src x).2.im = 0)
    (hDdst_real : ∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (D_dst x).1.im = 0 ∧ (D_dst x).2.im = 0)
    (hDsrc_det : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), det2C (D_src t) (deriv u_src t) = 1)
    (hDdst_det : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), det2C (D_dst t) (deriv u_dst t) = 1)
    (hDsrc_bd : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), norm2C (D_src t) ≤ 4 * Real.exp m)
    (hDdst_bd : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)), norm2C (D_dst t) ≤ 4 * Real.exp m) :
    let U : ℂ → ℂ := fun t => det2C (D_dst t) (fderiv ℂ Φ (u_src t) (D_src t))
    DifferentiableOn ℂ U (ball (0 : ℂ) (Real.exp (2 * κ * m))) ∧
    (∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (U x).im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
      IsFrameShearC (fderiv ℂ Φ (u_src t)) (D_src t) (deriv u_src t) (D_dst t) (deriv u_dst t) (U t)) ∧
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp (κ * m)), ‖U t‖ ≤ Real.exp (3 * m)) ∧
    (∀ k : ℕ, ‖iteratedDslope U k 0‖ ≤ 2 ^ k * Real.exp (3 * m)) ∧
    (∀ z ∈ closedBall (0 : ℂ) T,
      ‖taylorRemZero U q z‖ ≤ (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m) ∧
      ‖deriv (taylorRemZero U q) z‖ ≤ (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m)) := by
  intro U
  set R₂ := Real.exp (2 * κ * m)
  set U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U_disk := isOpen_eucBallC_local rad
  have hfd_col : ∀ e : ℂ × ℂ, DifferentiableOn ℂ (fun ζ => fderiv ℂ Φ ζ e) U_disk := fun e => by
    have h1 := SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU_open
      (differentiable_fst.comp_differentiableOn hΦ_diff) e
    have h2 := SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU_open
      (differentiable_snd.comp_differentiableOn hΦ_diff) e
    refine (h1.prodMk h2).congr fun ζ hζ => ?_
    have ha := hΦ_diff.differentiableAt (hU_open.mem_nhds hζ)
    have hf1 : fderiv ℂ (Prod.fst ∘ Φ) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ Φ ζ) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    have hf2 : fderiv ℂ (Prod.snd ∘ Φ) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ Φ ζ) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    exact Prod.ext (by simp [hf1]) (by simp [hf2])
  have hU_diff : DifferentiableOn ℂ U (ball (0 : ℂ) R₂) := by
    have hL1 := (hfd_col (1, 0)).comp hu_src_diff hu_src_in
    have hL2 := (hfd_col (0, 1)).comp hu_src_diff hu_src_in
    have hvec : DifferentiableOn ℂ (fun t =>
        (D_src t).1 • fderiv ℂ Φ (u_src t) (1, 0) + (D_src t).2 • fderiv ℂ Φ (u_src t) (0, 1)) (ball (0 : ℂ) R₂) :=
      ((differentiable_fst.comp_differentiableOn hDsrc_diff).smul hL1).add
        ((differentiable_snd.comp_differentiableOn hDsrc_diff).smul hL2)
    have hlin : ∀ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : ℂ × ℂ), L v = v.1 • L (1, 0) + v.2 • L (0, 1) := fun L v => by
      have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]
    have hrew : U = fun t => det2C (D_dst t)
        ((D_src t).1 • fderiv ℂ Φ (u_src t) (1, 0) + (D_src t).2 • fderiv ℂ Φ (u_src t) (0, 1)) :=
      funext fun t => by dsimp only [U]; rw [hlin]
    rw [hrew]
    exact ((differentiable_fst.comp_differentiableOn hDdst_diff).mul (differentiable_snd.comp_differentiableOn hvec)).sub
      ((differentiable_snd.comp_differentiableOn hDdst_diff).mul (differentiable_fst.comp_differentiableOn hvec))
  have hU_real : ∀ x : ℝ, |x| < R₂ → (U x).im = 0 := by
    intro x hx
    have hx_in : (x : ℂ) ∈ ball (0 : ℂ) R₂ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hre_u := hu_src_real x hx
    have hre_s := hDsrc_real x hx
    have hre_d := hDdst_real x hx
    set ζ₀ := u_src (x : ℂ)
    have hζ₀_in : ζ₀ ∈ U_disk := hu_src_in (x : ℂ) hx_in
    set vs : ℝ × ℝ := ((D_src (x : ℂ)).1.re, (D_src (x : ℂ)).2.re)
    have hDs_eq : D_src (x : ℂ) = ofReal2 vs := Prod.ext (Complex.ext rfl hre_s.1) (Complex.ext rfl hre_s.2)
    have hda_l : HasDerivAt (fun s : ℝ => ζ₀ + (s : ℂ) • ofReal2 vs) (ofReal2 vs) 0 := by
      have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have h1 : HasDerivAt (fun s : ℝ => ζ₀.1 + (s : ℂ) * (vs.1 : ℂ)) (vs.1 : ℂ) 0 := by
        simpa using (hs.mul_const (vs.1 : ℂ)).const_add ζ₀.1
      have h2 : HasDerivAt (fun s : ℝ => ζ₀.2 + (s : ℂ) * (vs.2 : ℂ)) (vs.2 : ℂ) 0 := by
        simpa using (hs.mul_const (vs.2 : ℂ)).const_add ζ₀.2
      exact h1.prodMk h2
    have hfd := (hΦ_diff.differentiableAt (hU_open.mem_nhds hζ₀_in)).hasFDerivAt.restrictScalars ℝ
    have h0 : ζ₀ + ((0 : ℝ) : ℂ) • ofReal2 vs = ζ₀ := by simp
    have hda_c := (h0 ▸ hfd).comp_hasDerivAt 0 hda_l
    have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hda_c)
    have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hda_c)
    have hev_s : ∀ᶠ s : ℝ in 𝓝 0, ζ₀ + (s : ℂ) • ofReal2 vs ∈ U_disk :=
      hda_l.continuousAt.eventually (hU_open.mem_nhds (by simpa [h0] using hζ₀_in))
    have h0im : ∀ᶠ s : ℝ in 𝓝 0, (Φ (ζ₀ + (s : ℂ) • ofReal2 vs)).1.im = 0 ∧
        (Φ (ζ₀ + (s : ℂ) • ofReal2 vs)).2.im = 0 := hev_s.mono fun s hs => by
      have hζ_eq : ζ₀ + (s : ℂ) • ofReal2 vs = (((ζ₀.1.re + s * vs.1 : ℝ) : ℂ), ((ζ₀.2.re + s * vs.2 : ℝ) : ℂ)) := by
        ext
        · simp [Complex.ext_iff, ofReal2, hre_u.1]
        · simp [Complex.ext_iff, ofReal2, hre_u.2]
      have hs' : ‖((ζ₀.1.re + s * vs.1 : ℝ) : ℂ)‖ ^ 2 + ‖((ζ₀.2.re + s * vs.2 : ℝ) : ℂ)‖ ^ 2 < rad ^ 2 := by
        have hmem : ζ₀ + (s : ℂ) • ofReal2 vs ∈ U_disk := hs
        rw [hζ_eq] at hmem; exact hmem
      rw [hζ_eq]; exact hΦ_real _ _ hs'
    have hw_im : (fderiv ℂ Φ ζ₀ (ofReal2 vs)).1.im = 0 ∧ (fderiv ℂ Φ ζ₀ (ofReal2 vs)).2.im = 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h0im.mono fun s h => h.1)).unique him1
      have h2 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h0im.mono fun s h => h.2)).unique him2
      exact ⟨by simpa [h0] using h1.symm, by simpa [h0] using h2.symm⟩
    set a1 := (D_dst (x : ℂ)).1.re; set a2 := (D_dst (x : ℂ)).2.re
    set b1 := (fderiv ℂ Φ ζ₀ (ofReal2 vs)).1.re; set b2 := (fderiv ℂ Φ ζ₀ (ofReal2 vs)).2.re
    dsimp only [U]; rw [hDs_eq]
    have ha1 : (D_dst (x : ℂ)).1 = (a1 : ℂ) := Complex.ext rfl hre_d.1
    have ha2 : (D_dst (x : ℂ)).2 = (a2 : ℂ) := Complex.ext rfl hre_d.2
    have hb1 : (fderiv ℂ Φ ζ₀ (ofReal2 vs)).1 = (b1 : ℂ) := Complex.ext rfl hw_im.1
    have hb2 : (fderiv ℂ Φ ζ₀ (ofReal2 vs)).2 = (b2 : ℂ) := Complex.ext rfl hw_im.2
    unfold det2C; rw [ha1, ha2, hb1, hb2]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.ofReal_im _
  have hsh : ∀ t ∈ ball (0 : ℂ) R₂,
      IsFrameShearC (fderiv ℂ Φ (u_src t)) (D_src t) (deriv u_src t) (D_dst t) (deriv u_dst t) (U t) := by
    intro t ht
    have hV_eq : fderiv ℂ Φ (u_src t) (deriv u_src t) = deriv u_dst t := by
      have hda1 := (hu_src_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
      have hfd2 := (hΦ_diff.differentiableAt (hU_open.mem_nhds (hu_src_in t ht))).hasFDerivAt
      have hc := hfd2.comp_hasDerivAt t hda1
      have hev : (fun z => Φ (u_src z)) =ᶠ[𝓝 t] u_dst :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) hmap_eq
      exact (hc.congr_of_eventuallyEq hev.symm).deriv.symm
    exact isFrameShearC_of_det_one (hΦ_det _ (hu_src_in t ht)) (hDsrc_det t ht) (hDdst_det t ht) hV_eq
  have hU_bd : ∀ t ∈ closedBall (0 : ℂ) (Real.exp (κ * m)), ‖U t‖ ≤ Real.exp (3 * m) := by
    intro t ht
    have ht_in : t ∈ ball (0 : ℂ) R₂ :=
      closedBall_subset_ball (Real.exp_lt_exp.mpr (by nlinarith)) ht
    dsimp only [U]; rw [hΦ_fderiv _ (hu_src_in t ht_in) (D_src t)]
    have h1 := norm_block_shear_le_of_entry_bound (D_u := D_src) (D_v := D_dst)
      (DΦ := fun z => DΦ (u_src z)) (C_D := 4) (B_T := B_T) (m := m) (by norm_num) hBT_nn
      (hDsrc_bd t ht_in) (hDdst_bd t ht_in) (hDΦ_bd _ (hu_src_in t ht_in))
    calc _ ≤ 4 * 4 ^ 2 * B_T * Real.exp (2 * m) := h1
      _ = (64 * B_T) * Real.exp (2 * m) := by ring
      _ ≤ Real.exp m * Real.exp (2 * m) := mul_le_mul_of_nonneg_right hBT_le (Real.exp_pos _).le
      _ = Real.exp (3 * m) := by rw [← Real.exp_add]; congr 1; ring
  have htay := deep_block_shear_taylor_bounds hκ hm hT hTR hU_diff hU_bd (q := q)
  exact ⟨hU_diff, hU_real, hsh, hU_bd, htay.1, htay.2⟩

/-! ## 3. Summing Deep-Block Shears Across a Chain (`R22` L111–113) -/

/-- **Chain sum of deep-block shears (`R22` L111–113):**
if `L` consecutive deep blocks have heights `m r ∈ [M_lo, M_hi]` with `0 < M_lo`,
`(q + 1) * κ > 3`, `T + 1 ≤ exp (κ * M_lo)`, exponential tail sum bound
`∑ r : Fin L, exp (-((q + 1) * κ - 3) * m r) ≤ C_tail * exp (-((q + 1) * κ - 3) * M_lo)`,
and each block satisfies `IsFrameShearC` + `‖U_blk r t‖ ≤ exp (3 * m r)` on `closedBall 0 (exp (κ * m r))`,
then `U_sum t := ∑ r : Fin L, U_blk r t` satisfies:
1. Holomorphic on `ball 0 (exp (2 * κ * M_lo))`, real-valued on `ℝ`,
2. `IsFrameShearC (blockCompCLM (L_blk · t) L) (D 0 t) (V 0 t) (D L t) (V L t) (U_sum t)`,
3. Low-coefficient bound: `‖iteratedDslope U_sum k 0‖ ≤ (L : ℝ) * 2 ^ k * exp (3 * M_hi)`,
4. Degree-`q` remainder & derivative bounds on `closedBall 0 T`:
   `‖taylorRemZero U_sum q z‖, ‖deriv (taylorRemZero U_sum q) z‖ ≤ C_tail * (2 * (T + 1))^(q + 1) * exp ((3 - (q + 1) * κ) * M_lo)`. -/
theorem deep_block_chain_shear_sum {L : ℕ} {κ M_lo M_hi C_tail T : ℝ} {q : ℕ}
    (hκ : 0 < κ) (hMlo : 0 < M_lo) (hT : 0 ≤ T) (hTR : T + 1 ≤ Real.exp (κ * M_lo))
    (m : Fin L → ℝ) (hm_lo : ∀ r, M_lo ≤ m r) (hm_hi : ∀ r, m r ≤ M_hi)
    (hsum_tail : ∑ r : Fin L, Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m r) ≤
      C_tail * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo))
    (L_blk : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    (D V : ℕ → ℂ → ℂ × ℂ) (U_blk : Fin L → ℂ → ℂ)
    (hdiff : ∀ r : Fin L, DifferentiableOn ℂ (U_blk r) (ball (0 : ℂ) (Real.exp (2 * κ * m r))))
    (hreal : ∀ r : Fin L, ∀ x : ℝ, |x| < Real.exp (2 * κ * m r) → (U_blk r x).im = 0)
    (hsh : ∀ r : Fin L, ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
      IsFrameShearC (L_blk r.val t) (D r.val t) (V r.val t) (D (r.val + 1) t) (V (r.val + 1) t) (U_blk r t))
    (hbd : ∀ r : Fin L, ∀ t ∈ closedBall (0 : ℂ) (Real.exp (κ * m r)), ‖U_blk r t‖ ≤ Real.exp (3 * m r)) :
    let U_sum : ℂ → ℂ := fun t => ∑ r : Fin L, U_blk r t
    DifferentiableOn ℂ U_sum (ball (0 : ℂ) (Real.exp (2 * κ * M_lo))) ∧
    (∀ x : ℝ, |x| < Real.exp (2 * κ * M_lo) → (U_sum x).im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
      IsFrameShearC (blockCompCLM (fun k => L_blk k t) L) (D 0 t) (V 0 t) (D L t) (V L t) (U_sum t)) ∧
    (∀ k : ℕ, ‖iteratedDslope U_sum k 0‖ ≤ (L : ℝ) * 2 ^ k * Real.exp (3 * M_hi)) ∧
    (∀ z ∈ closedBall (0 : ℂ) T,
      ‖taylorRemZero U_sum q z‖ ≤
        C_tail * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo) ∧
      ‖deriv (taylorRemZero U_sum q) z‖ ≤
        C_tail * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo)) := by
  intro U_sum
  set R_lo := Real.exp (2 * κ * M_lo)
  have hsub_r : ∀ r : Fin L, ball (0 : ℂ) R_lo ⊆ ball (0 : ℂ) (Real.exp (2 * κ * m r)) := fun r =>
    ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith [hm_lo r]))
  have hdiff_lo : ∀ r : Fin L, DifferentiableOn ℂ (U_blk r) (ball (0 : ℂ) R_lo) :=
    fun r => (hdiff r).mono (hsub_r r)
  have hU_diff : DifferentiableOn ℂ U_sum (ball (0 : ℂ) R_lo) :=
    DifferentiableOn.fun_sum fun r _ => hdiff_lo r
  have hU_real : ∀ x : ℝ, |x| < R_lo → (U_sum x).im = 0 := fun x hx => by
    dsimp only [U_sum]; rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun r _ => hreal r x (hx.trans_le (Real.exp_le_exp.mpr (by nlinarith [hm_lo r])))
  have hsh_chain : ∀ t ∈ ball (0 : ℂ) R_lo,
      IsFrameShearC (blockCompCLM (fun k => L_blk k t) L) (D 0 t) (V 0 t) (D L t) (V L t) (U_sum t) := by
    intro t ht
    -- Extend `U_blk` to `ℕ → ℂ` and apply `isFrameShearC_blockCompCLM`
    have hind : ∀ n (hn : n ≤ L),
        IsFrameShearC (blockCompCLM (fun k => L_blk k t) n) (D 0 t) (V 0 t) (D n t) (V n t)
          (∑ k : Fin n, U_blk ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ t) := by
      intro n; induction n with
      | zero => intro _; simp [IsFrameShearC, blockCompCLM]
      | succ n ih =>
        intro hn
        rw [blockCompCLM, Fin.sum_univ_castSucc]
        exact (ih (Nat.le_of_succ_le hn)).comp (hsh ⟨n, hn⟩ t ht)
    simpa [U_sum] using hind L le_rfl
  have hblk_tay : ∀ r : Fin L, _ := fun r =>
    deep_block_shear_taylor_bounds hκ (lt_of_lt_of_le hMlo (hm_lo r)) hT
      (hTR.trans (Real.exp_le_exp.mpr (by nlinarith [hm_lo r]))) (hdiff r) (hbd r) (q := q)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R_lo := mem_ball_self (Real.exp_pos _)
  have hrem_sum : ∀ z : ℂ, taylorRemZero U_sum q z = ∑ r : Fin L, taylorRemZero (U_blk r) q z := by
    intro z
    rw [taylorRemZero_eq_pow_mul, iteratedDslope_finset_sum isOpen_ball h0_mem Finset.univ U_blk (fun r _ => hdiff_lo r),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (taylorRemZero_eq_pow_mul (U_blk r) q z).symm
  have hlow : ∀ k : ℕ, ‖iteratedDslope U_sum k 0‖ ≤ (L : ℝ) * 2 ^ k * Real.exp (3 * M_hi) := fun k => by
    rw [iteratedDslope_finset_sum isOpen_ball h0_mem Finset.univ U_blk (fun r _ => hdiff_lo r)]
    calc ‖∑ r : Fin L, iteratedDslope (U_blk r) k 0‖
        ≤ ∑ r : Fin L, ‖iteratedDslope (U_blk r) k 0‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin L, 2 ^ k * Real.exp (3 * M_hi) := Finset.sum_le_sum fun r _ =>
          ((hblk_tay r).1 k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hm_hi r])) (by positivity))
      _ = (L : ℝ) * 2 ^ k * Real.exp (3 * M_hi) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hT_sub : closedBall (0 : ℂ) T ⊆ ball (0 : ℂ) R_lo := fun z hz => by
    have hzn : ‖z‖ ≤ T := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [mem_ball, dist_zero_right]
    have hlt : Real.exp (κ * M_lo) < Real.exp (2 * κ * M_lo) := Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  refine ⟨hU_diff, hU_real, hsh_chain, hlow, fun z hz => ⟨?_, ?_⟩⟩
  · rw [hrem_sum z]
    calc ‖∑ r : Fin L, taylorRemZero (U_blk r) q z‖
        ≤ ∑ r : Fin L, ‖taylorRemZero (U_blk r) q z‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin L, (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m r) :=
          Finset.sum_le_sum fun r _ => ((hblk_tay r).2 z hz).1
      _ = (2 * (T + 1)) ^ (q + 1) * ∑ r : Fin L, Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m r) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (T + 1)) ^ (q + 1) * (C_tail * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo)) :=
          mul_le_mul_of_nonneg_left hsum_tail (by positivity)
      _ = C_tail * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo) := by ring
  · have hder_sum : deriv (taylorRemZero U_sum q) z = ∑ r : Fin L, deriv (taylorRemZero (U_blk r) q) z := by
      have hfun : taylorRemZero U_sum q = fun w => ∑ r : Fin L, taylorRemZero (U_blk r) q w := funext hrem_sum
      rw [hfun]
      exact (HasDerivAt.fun_sum fun r _ =>
        ((differentiableOn_taylorRemZero isOpen_ball h0_mem (hdiff_lo r) q).differentiableAt
          (isOpen_ball.mem_nhds (hT_sub hz))).hasDerivAt).deriv
    rw [hder_sum]
    calc ‖∑ r : Fin L, deriv (taylorRemZero (U_blk r) q) z‖
        ≤ ∑ r : Fin L, ‖deriv (taylorRemZero (U_blk r) q) z‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin L, (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m r) :=
          Finset.sum_le_sum fun r _ => ((hblk_tay r).2 z hz).2
      _ = (2 * (T + 1)) ^ (q + 1) * ∑ r : Fin L, Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m r) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (T + 1)) ^ (q + 1) * (C_tail * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo)) :=
          mul_le_mul_of_nonneg_left hsum_tail (by positivity)
      _ = C_tail * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo) := by ring

end

end SmallParameterStandardMap.R22.Step3
