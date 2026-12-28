module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a2a_ArmContext

@[expose] public section

/-!
# `R18` Step 7b1a2b1: Single-Block Holomorphic Extension & Telescoping (`R07` eqs. (3)–(5))

Builds the inductive single-block extension `OneBlockExt` (`arm_prop_single_block`) extending a
`LargeBlockPropData` witness across one more large block `[b K, b (K + 1)]`, establishing:
- disk containment `Z_prev t ∈ cBall rad` (`hratio_sharp`),
- quadratic block error `cNorm (err_new t) ≤ ‖t‖ exp(-d' - 8 ε m)`,
- exact telescoping & `R07.one_separated_block_error_telescope` bound `cNorm (Z_end t - t X₀) ≤ ‖t‖ exp(-d' - 6 ε m)`,
- Cauchy velocity bounds `(5)` and complex Jacobian `det = 1` / entry bounds.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

namespace ArmBlockCtx

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C}
  {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}

lemma abs_entry_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2) :
    |M p q| ≤ eucOpNorm M := by
  have hcol : ∀ u : ℝ × ℝ, norm2 u = 1 → |((matApp M u).1)| ≤ eucOpNorm M ∧ |((matApp M u).2)| ≤ eucOpNorm M := fun u hu => by
    have h1 := norm2_matApp_le_eucOpNorm M u
    rw [hu, mul_one] at h1
    constructor
    · exact (show |(matApp M u).1| ≤ norm2 (matApp M u) by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith)).trans h1
    · exact (show |(matApp M u).2| ≤ norm2 (matApp M u) by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith)).trans h1
  have h10 := hcol (1, 0) (by simp [norm2, normSq2])
  have h01 := hcol (0, 1) (by simp [norm2, normSq2])
  fin_cases p <;> fin_cases q
  · simpa [matApp] using h10.1
  · simpa [matApp] using h01.1
  · simpa [matApp] using h10.2
  · simpa [matApp] using h01.2

lemma cNorm_X₀_c_eq (ctx : ArmBlockCtx SD) (r : ℕ) :
    cNorm (ctx.X₀_c r) = norm2 (ctx.X₀ r) := by
  unfold cNorm cNormSq X₀_c norm2 normSq2
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma cNorm_zero_prod : cNorm (0 : ℂ × ℂ) = 0 := cNorm_zero

lemma cMatApp_sub (M : Matrix (Fin 2) (Fin 2) ℂ) (u w : ℂ × ℂ) :
    cMatApp M (u - w) = cMatApp M u - cMatApp M w := by
  ext <;> simp [cMatApp] <;> ring

lemma cMatApp_sum {ι : Type*} (M : Matrix (Fin 2) (Fin 2) ℂ) (s : Finset ι) (f : ι → ℂ × ℂ) :
    cMatApp M (∑ r ∈ s, f r) = ∑ r ∈ s, cMatApp M (f r) := by
  classical
  refine Finset.induction_on s (by ext <;> simp [cMatApp]) fun a s' ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
  ext <;> simp [cMatApp] <;> ring

lemma cNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ × ℂ) :
    cNorm (∑ r ∈ s, f r) ≤ ∑ r ∈ s, cNorm (f r) := by
  classical
  refine Finset.induction_on s (by simp [cNorm_zero_prod]) fun a s' ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (cNorm_triangle _ _).trans (add_le_add le_rfl ih)

/-- Prefix chain of length `K` extracted from a chain of length `K + 1`. -/
def prefixChain {ctx : ArmBlockCtx SD} {K : ℕ} (ch : LargeBlockChain ctx) (hK : ch.K = K + 1) :
    LargeBlockChain ctx where
  K := K
  b := fun r => ch.b ⟨r.val, by omega⟩
  b_zero := ch.b_zero
  b_le_j := fun r => ch.b_le_j ⟨r.val, by omega⟩
  monotone_arm := ch.monotone_arm.elim
    (fun h => Or.inl fun r => h ⟨r.val, by omega⟩)
    (fun h => Or.inr fun r => h ⟨r.val, by omega⟩)
  running_min := fun r => ch.running_min ⟨r.val, by omega⟩
  depth_drop := fun r => ch.depth_drop ⟨r.val, by omega⟩
  block_norm := fun r => ch.block_norm ⟨r.val, by omega⟩
  depth_ge_cut := fun r => ch.depth_ge_cut ⟨r.val, by omega⟩

/-- Single-block extension bundle separating analytic estimates from `LargeBlockPropData` packaging. -/
structure OneBlockExt {ctx : ArmBlockCtx SD} {K : ℕ} (ch : LargeBlockChain ctx)
    (hK : ch.K = K + 1) (P : LargeBlockPropData (prefixChain ch hK)) where
  Z_new : ℤ → ℂ → ℂ × ℂ
  Z_end : ℂ → ℂ × ℂ
  M_new : ℂ → Matrix (Fin 2) (Fin 2) ℂ
  err_new : ℂ → ℂ × ℂ
  Z_end_zero : Z_end 0 = (0, 0)
  Z_end_real : ∀ t : ℝ, |t| < Real.exp (ctx.ε * ctx.M_cut) → (Z_end (t : ℂ)).1.im = 0 ∧ (Z_end (t : ℂ)).2.im = 0
  Z_end_diff : DifferentiableOn ℂ Z_end (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))))
  Z_new_diff : ∀ i : ℕ, inSeg (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) i →
    DifferentiableOn ℂ (Z_new (i : ℤ)) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))))
  Z_new_start : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    Z_new (ch.b ⟨K, by omega⟩ : ℤ) t = P.Z_bdry (Fin.last K) t
  Z_new_end : ∀ t, Z_new (ch.b ⟨K + 1, by omega⟩ : ℤ) t = Z_end t
  Z_new_real : ∀ i : ℕ, inSeg (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) i →
    ∀ t : ℝ, |t| < Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩)) →
      (Z_new (i : ℤ) (t : ℂ)).1.im = 0 ∧ (Z_new (i : ℤ) (t : ℂ)).2.im = 0
  Z_new_step : ∀ i : ℕ, min (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) ≤ i →
    i < max (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) →
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
      ‖(Z_new (i : ℤ) t).1‖ ^ 2 + ‖(Z_new (i : ℤ) t).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb (i : ℤ)))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (ctx.orb (i : ℤ)) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb (i : ℤ)) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb (i : ℤ))
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_new (i : ℤ) t).1, w₀ + (Z_new (i : ℤ) t).2)
      Z_new ((i : ℤ) + 1) t = (shifted.1 - base.1, shifted.2 - base.2)
  M_new_diff : ∀ p q : Fin 2, DifferentiableOn ℂ (fun t => M_new t p q) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))))
  M_new_det : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))), (M_new t).det = 1
  M_new_deriv : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    deriv Z_end t = cMatApp (M_new t) (deriv (P.Z_bdry (Fin.last K)) t)
  M_new_entry : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))), ∀ p q : Fin 2,
    ‖M_new t p q‖ ≤ 2 * Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b ⟨K, by omega⟩))
  err_new_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    cNorm (err_new t) ≤ ‖t‖ * Real.exp (-ctx.Δ (ch.b ⟨K + 1, by omega⟩) - 8 * ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))
  tele_end : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    Z_end t - t • ctx.X₀_c (ch.b ⟨K + 1, by omega⟩) =
      ∑ r : Fin (K + 1), cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) (ch.b ⟨K + 1, by omega⟩)))
        (if hr : r.val < K then P.err ⟨r.val, hr⟩ t else err_new t)
  Z_end_err_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    cNorm (Z_end t - t • ctx.X₀_c (ch.b ⟨K + 1, by omega⟩)) ≤
      ‖t‖ * Real.exp (-ctx.Δ (ch.b ⟨K + 1, by omega⟩) - 6 * ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))
  Z_end_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    cNorm (Z_end t) ≤ ctx.C_5 * (2 + ctx.Δ (ch.b ⟨K + 1, by omega⟩)) ^ ctx.C_5 * ‖t‖ *
      Real.exp (-ctx.Δ (ch.b ⟨K + 1, by omega⟩))
  Z_new_le : ∀ i : ℕ, inSeg (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) i →
    ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
      cNorm (Z_new (i : ℤ) t) ≤ 2 * ctx.C_5 * (2 + ctx.Δ (ch.b ⟨K, by omega⟩)) ^ ctx.C_5 * ‖t‖ *
        Real.exp (-ctx.κ * ctx.Δ (ch.b ⟨K, by omega⟩))
  X_new_le : ∀ i : ℕ, inSeg (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) i →
    ∀ t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩) / 2)),
      cNorm (deriv (Z_new (i : ℤ)) t) ≤ Real.exp (-ctx.κ * ctx.Δ (ch.b ⟨K, by omega⟩) / 2)
  X_bdry_err : ∀ t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩) / 2)),
    cNorm (deriv (P.Z_bdry (Fin.last K)) t - ctx.X₀_c (ch.b ⟨K, by omega⟩)) ≤
      Real.exp (-ctx.Δ (ch.b ⟨K, by omega⟩) - 4 * ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩)) ∧
    cNorm (deriv Z_end t - ctx.X₀_c (ch.b ⟨K + 1, by omega⟩)) ≤
      Real.exp (-ctx.Δ (ch.b ⟨K + 1, by omega⟩) - 4 * ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))

/-- Stage-1 helper: extracts the transfer disk `(Φ, DΦ)` on the last block and bounds `Z_prev` and
its disk-inclusion ratio. -/
private structure BlockDiskSetup {ctx : ArmBlockCtx SD} {K : ℕ} (ch : LargeBlockChain ctx)
    (hK : ch.K = K + 1) (P : LargeBlockPropData (prefixChain ch hK)) where
  M_max : ℝ
  rad : ℝ
  Φ : ℤ → ℂ × ℂ → ℂ × ℂ
  DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  hM_ge1 : 1 ≤ M_max
  hM_le : M_max ≤ Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b ⟨K, by omega⟩))
  hrad_pos : 0 < rad
  hΦa : ∀ ζ ∈ cBall rad, Φ (ch.b ⟨K, by omega⟩ : ℤ) ζ = ζ
  hΦreg : ∀ i ∈ Finset.Icc ((min (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ)
      ((max (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ),
    Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) (cBall rad) ∧
    (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
    (∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w)
  hΦstep : ∀ i : ℤ, ((min (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ) ≤ i →
    i < ((max (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ) → ∀ ζ ∈ cBall rad,
    ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
    let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
    let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
    let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
    let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
    let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
    Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)
  hΦder : ∀ i ∈ Finset.Icc ((min (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ)
      ((max (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ), ∀ ζ ∈ cBall rad,
    let T_ai := transferMat (F.sec k_s).returnDeriv ctx.orb (ch.b ⟨K, by omega⟩ : ℤ) i
    ∀ p q : Fin 2, ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤
      eucOpNorm T_ai * (Real.exp (ctx.Δ (ch.b ⟨K, by omega⟩) ^ (9 / 10 : ℝ)) * M_max * cNorm ζ)
  hDΦ_det1 : ∀ i ∈ Finset.Icc ((min (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ)
      ((max (ch.b ⟨K, by omega⟩) (ch.b ⟨K + 1, by omega⟩) : ℕ) : ℤ), ∀ ζ ∈ cBall rad, (DΦ i ζ).det = 1
  hm_le_prev : ∀ _hK0 : K ≠ 0, ctx.Δ (ch.b ⟨K, by omega⟩) ≤ ctx.Δ ((prefixChain ch hK).b ⟨K - 1, by change K - 1 < K + 1; omega⟩)
  hZprev_diff : DifferentiableOn ℂ (P.Z_bdry (Fin.last K)) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))))
  hZprev_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    cNorm (P.Z_bdry (Fin.last K) t) ≤
      ctx.C_5 * (2 + ctx.Δ (ch.b ⟨K, by omega⟩)) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.Δ (ch.b ⟨K, by omega⟩))
  hratio_sharp : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    Real.exp (ctx.Δ (ch.b ⟨K, by omega⟩) ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last K) t) ≤
      ctx.C_5 * (2 + ctx.Δ (ch.b ⟨K, by omega⟩)) ^ ctx.C_5 * Real.exp (-23 * ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))
  hratio : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    Real.exp (ctx.Δ (ch.b ⟨K, by omega⟩) ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last K) t) ≤
      (1 / 2 : ℝ) * Real.exp (-10 * ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))
  hZprev_mem : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨K, by omega⟩))),
    P.Z_bdry (Fin.last K) t ∈ cBall rad

private lemma build_blockDiskSetup {ctx : ArmBlockCtx SD} {K : ℕ} (ch : LargeBlockChain ctx)
    (hK : ch.K = K + 1) (h0_nn : 0 ≤ ctx.Δ ctx.p)
    (P : LargeBlockPropData (prefixChain ch hK)) :
    Nonempty (BlockDiskSetup ch hK P) := by
  let ch_prev := prefixChain ch hK
  have hKp : ch_prev.K = K := rfl
  let k_last : Fin ch.K := ⟨K, by omega⟩
  have hcast : k_last.castSucc = ⟨K, by omega⟩ := Fin.ext rfl
  have hsucc : k_last.succ = ⟨K + 1, by omega⟩ := Fin.ext rfl
  let z : ℕ := ch.b ⟨K, by omega⟩
  let z' : ℕ := ch.b ⟨K + 1, by omega⟩
  set m : ℝ := ctx.Δ z
  have hm_cut : ctx.M_cut ≤ m := by simpa only [m, z, ← hcast] using ch.depth_ge_cut k_last
  have hm2 : 2 ≤ m := ctx.M_cut_ge_two.trans hm_cut
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have hC5_pos : 0 ≤ ctx.C_5 := by dsimp only [C_5]; linarith [ctx.C_4_ge_two]
  have hm_rpow : m ^ (9 / 10 : ℝ) ≤ ctx.ε * m :=
    rpow_nine_tenths_le_mul hε_pos (by linarith) (ctx.M_cut_ge_rpow.trans hm_cut)
  have h_p1 : 2 * ctx.C_5 * (2 + m) ^ ctx.C_5 ≤ Real.exp (13 * ctx.ε * m) :=
    poly_le_exp_of_ge (by positivity) hC5_pos (by positivity) (ctx.M_cut_ge_p1.trans hm_cut)
  let a_blk : ℕ := min z z'
  let b_blk : ℕ := max z z'
  have hab : a_blk ≤ b_blk := min_le_max
  have hbj : b_blk ≤ ctx.j := max_le (ch.b_le_j ⟨K, by omega⟩) (ch.b_le_j ⟨K + 1, by omega⟩)
  have hbn_last : ∀ i : ℕ, inSeg z z' i → eucOpNorm (ctx.T z i) ≤ Real.exp ((1 - ctx.κ) * m) := fun i hi => by
    simpa only [m, z, z', ← hcast, ← hsucc] using ch.block_norm k_last i (by simpa only [hcast, hsucc] using hi)
  have hΔ_le2m : ∀ i : ℕ, a_blk ≤ i → i ≤ b_blk → ctx.Δ i ≤ 2 * m := fun i hi1 hi2 => by
    have hbd := (block_depth_bounds ctx.hcons rfl (hbn_last i ⟨hi1, hi2⟩)).2
    change ctx.Δ i ≤ (2 - ctx.κ) * m at hbd; nlinarith [ctx.hκ_pos]
  have hwin := block_within_end_window ctx.hCB hab hbj ctx.hdepth (ctx.M_cut_ge_win.trans hm_cut) hΔ_le2m
  let I_seg : Finset ℤ := Finset.Icc (a_blk : ℤ) (b_blk : ℤ)
  have h₁ : (a_blk : ℤ) ≤ (z : ℤ) := by exact_mod_cast min_le_left z z'
  have h₂ : (z : ℤ) ≤ (b_blk : ℤ) := by exact_mod_cast le_max_left z z'
  let h_ne : I_seg.Nonempty := ⟨(z : ℤ), Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
  let M_max : ℝ := Finset.sup' I_seg h_ne (fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i))
  let rad : ℝ := Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max
  have hdisk_ex : ∃ (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ cBall rad, Φ (z : ℤ) ζ = ζ) ∧
      (∀ i ∈ I_seg, Φ i (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (Φ i) (cBall rad) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad → (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ (Φ i) ζ w = cMatApp (DΦ i ζ) w)) ∧
      (∀ i : ℤ, (a_blk : ℤ) ≤ i → i < (b_blk : ℤ) → ∀ ζ ∈ cBall rad,
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
        let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
        let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
        Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i ∈ I_seg, ∀ ζ ∈ cBall rad,
        let T_ai := transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i
        ∀ p q : Fin 2, ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ)) := by
    rcases hwin with hL | hR
    · exact ctx.hdisk0 m (ctx.M_cut_ge_m_cut.trans hm_cut) (a_blk : ℤ) (b_blk : ℤ) (z : ℤ) h₁ h₂
        (by simpa only [sub_zero, Int.natAbs_natCast] using (hL a_blk le_rfl hab).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
        (by simpa only [sub_zero, Int.natAbs_natCast] using (hL b_blk hab le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
    · exact ctx.hdiskj m (ctx.M_cut_ge_m_cut.trans hm_cut) (a_blk : ℤ) (b_blk : ℤ) (z : ℤ) h₁ h₂
        (by rw [show ((a_blk : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - a_blk by omega]; exact (hR a_blk le_rfl hab).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
        (by rw [show ((b_blk : ℤ) - (ctx.j : ℤ)).natAbs = ctx.j - b_blk by omega]; exact (hR b_blk hab le_rfl).trans (le_mul_of_one_le_left (by positivity) ctx.hW1))
  obtain ⟨Φ, DΦ, hΦa, hΦreg, hΦstep, hΦder⟩ := hdisk_ex
  have hM_ge1 : 1 ≤ M_max := by
    have h1 : eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) (z : ℤ)) = 1 := by
      rw [show transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) (z : ℤ) = 1 by simp [transferMat, forwardTransfer]]
      exact sl2OpNorm_one
    exact h1 ▸ Finset.le_sup' (f := fun i => eucOpNorm (transferMat (F.sec k_s).returnDeriv ctx.orb (z : ℤ) i))
      (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
  have hM_le : M_max ≤ Real.exp ((1 - ctx.κ) * m) := by
    refine Finset.sup'_le h_ne _ fun i hi => ?_
    rw [Finset.mem_Icc] at hi; rw [show i = (i.toNat : ℤ) by omega]
    exact hbn_last i.toNat ⟨by omega, by omega⟩
  have hrad_pos : 0 < rad := div_pos (Real.exp_pos _) (by linarith)
  have hDΦ_det1 : ∀ i ∈ I_seg, ∀ ζ ∈ cBall rad, (DΦ i ζ).det = 1 :=
    hasScaleTransferDisks_DΦ_det_one SD h₁ h₂
      (fun i hi1 hi2 => ctx.hdense i (by omega) (by omega)) hrad_pos hΦa
      (fun i hi => (hΦreg i hi).2.1) (fun i hi => (hΦreg i hi).2.2.2) hΦstep
  have hm_le_prev : ∀ hK0 : K ≠ 0, m ≤ ctx.Δ (ch_prev.b ⟨K - 1, by omega⟩) := fun hK0 => by
    have h1 := ch.depth_drop ⟨K - 1, by omega⟩
    have hidx1 : (⟨K - 1, by omega⟩ : Fin ch.K).succ = ⟨K, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx1] at h1; change ctx.Δ z ≤ ctx.Δ (ch_prev.b ⟨K - 1, by omega⟩) - 1 at h1; linarith
  have hZprev_diff : DifferentiableOn ℂ (P.Z_bdry (Fin.last K)) (ball 0 (Real.exp (ctx.ε * m))) := by
    by_cases hK0 : K = 0
    · subst hK0; rw [show P.Z_bdry (Fin.last 0) = fun t : ℂ => t • ctx.X₀_c ctx.p from funext P.Z_zero_eq]
      exact (differentiable_id.smul_const _).differentiableOn
    · have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * m)) ⊆ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch_prev.b ⟨K - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm_le_prev hK0) hε_pos.le))
      exact (P.Z_bdry_diff (Fin.last K)).mono (by simpa only [Fin.val_last, hK0, ↓reduceDIte] using hsub)
  have hZprev_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      cNorm (P.Z_bdry (Fin.last K) t) ≤ ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-m) := fun t ht => by
    by_cases hK0 : K = 0
    · subst hK0
      have hm_eq : m = ctx.Δ ctx.p := congrArg ctx.Δ ch.b_zero
      have hnorm0 : cNorm (ctx.X₀_c ctx.p) ≤ ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (-m) := by
        rw [ctx.cNorm_X₀_c_eq, hm_eq]
        have hmin : ∀ i : ℕ, inSeg ctx.p ctx.p i → ctx.Δ ctx.p ≤ ctx.Δ i := fun i hi => by
          dsimp only [inSeg] at hi; rw [min_self, max_self] at hi; rw [show i = ctx.p by omega]
        simpa only [abs_of_nonneg h0_nn] using ctx.norm2_X₀_le ctx.hpj hmin
      have hC45 : ctx.C_4 * (2 + m) ^ ctx.C_4 ≤ ctx.C_5 * (2 + m) ^ ctx.C_5 :=
        mul_le_mul (by dsimp only [C_5]; linarith [ctx.C_4_ge_two])
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [C_5]; linarith [ctx.C_4_ge_two]))
          (by positivity) hC5_pos
      rw [show P.Z_bdry (Fin.last 0) t = t • ctx.X₀_c ctx.p from P.Z_zero_eq t, cNorm_smul]
      calc ‖t‖ * cNorm (ctx.X₀_c ctx.p)
          ≤ ‖t‖ * (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (-m)) :=
            mul_le_mul_of_nonneg_left (hnorm0.trans (mul_le_mul_of_nonneg_right hC45 (Real.exp_pos _).le)) (norm_nonneg t)
        _ = ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-m) := by ring
    · have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * m)) ⊆ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch_prev.b ⟨K - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm_le_prev hK0) hε_pos.le))
      exact P.Z_bdry_le (Fin.last K) t (by simpa only [Fin.val_last, hK0, ↓reduceDIte] using hsub ht)
  have hratio_sharp : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last K) t) ≤
        ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (-23 * ctx.ε * m) := fun t ht => by
    have ht_lt : ‖t‖ < Real.exp (ctx.ε * m) := by simpa only [mem_ball, dist_zero_right] using ht
    have h25 : ctx.κ = 25 * ctx.ε := by dsimp only [ε, armPropEps]; ring
    have h2m_nn : 0 ≤ 2 + m := by linarith
    calc Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last K) t)
        ≤ Real.exp (ctx.ε * m) * Real.exp ((1 - ctx.κ) * m) *
            (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (ctx.ε * m) * Real.exp (-m)) :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hm_rpow) hM_le (by linarith) (Real.exp_pos _).le)
            ((hZprev_le t ht).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_lt.le (by positivity)) (Real.exp_pos _).le))
            (cNorm_nonneg _) (by positivity)
      _ = (ctx.C_5 * (2 + m) ^ ctx.C_5) * Real.exp (-23 * ctx.ε * m) := by
          have h1 : Real.exp (ctx.ε * m) * Real.exp ((1 - ctx.κ) * m) *
              (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (ctx.ε * m) * Real.exp (-m)) =
              (ctx.C_5 * (2 + m) ^ ctx.C_5) *
              ((Real.exp (ctx.ε * m) * Real.exp ((1 - ctx.κ) * m)) * (Real.exp (ctx.ε * m) * Real.exp (-m))) := by ring
          rw [h1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; rw [h25]; ring
  have hratio : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last K) t) ≤
        (1 / 2 : ℝ) * Real.exp (-10 * ctx.ε * m) := fun t ht =>
    (hratio_sharp t ht).trans <|
      (mul_le_mul_of_nonneg_right (by linarith : ctx.C_5 * (2 + m) ^ ctx.C_5 ≤ (1 / 2 : ℝ) * Real.exp (13 * ctx.ε * m))
        (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hZprev_mem : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)), P.Z_bdry (Fin.last K) t ∈ cBall rad := fun t ht => by
    rw [mem_cBall_iff hrad_pos]
    have hlt1 : Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm (P.Z_bdry (Fin.last K) t) < 1 :=
      (hratio t ht).trans_lt (by have := Real.exp_lt_one_iff.mpr (show -10 * ctx.ε * m < 0 by nlinarith); linarith)
    dsimp only [rad]
    rw [lt_div_iff₀ (by linarith : 0 < M_max), Real.exp_neg,
      ← mul_lt_mul_iff_right₀ (Real.exp_pos (m ^ (9 / 10 : ℝ))), mul_inv_cancel₀ (Real.exp_pos _).ne']
    linarith
  exact ⟨⟨M_max, rad, Φ, DΦ, hM_ge1, hM_le, hrad_pos, hΦa, hΦreg, hΦstep, hΦder, hDΦ_det1,
    hm_le_prev, hZprev_diff, hZprev_le, hratio_sharp, hratio, hZprev_mem⟩⟩

/-- Constructs the full `OneBlockExt` witness from a prefix `LargeBlockPropData`. -/
theorem arm_prop_single_block {ctx : ArmBlockCtx SD} {K : ℕ} (ch : LargeBlockChain ctx)
    (hK : ch.K = K + 1) (h0_nn : 0 ≤ ctx.Δ ctx.p)
    (P : LargeBlockPropData (prefixChain ch hK)) :
    Nonempty (OneBlockExt ch hK P) := by
  obtain ⟨S⟩ := build_blockDiskSetup ch hK h0_nn P
  let ch_prev := prefixChain ch hK
  have hKp : ch_prev.K = K := rfl
  let k_last : Fin ch.K := ⟨K, by omega⟩
  have hcast : k_last.castSucc = ⟨K, by omega⟩ := Fin.ext rfl
  have hsucc : k_last.succ = ⟨K + 1, by omega⟩ := Fin.ext rfl
  let z : ℕ := ch.b ⟨K, by omega⟩
  let z' : ℕ := ch.b ⟨K + 1, by omega⟩
  set m : ℝ := ctx.Δ z
  set d' : ℝ := ctx.Δ z'
  have hm_cut : ctx.M_cut ≤ m := by simpa only [m, z, ← hcast] using ch.depth_ge_cut k_last
  have hm2 : 2 ≤ m := ctx.M_cut_ge_two.trans hm_cut
  have h2m_nn : 0 ≤ 2 + m := by linarith
  have hε_pos : 0 < ctx.ε := ctx.ε_pos
  have h4_exp : 4 ≤ Real.exp (ctx.ε * m / 2) := by
    have hm_8 : 8 / ctx.ε ≤ m := ctx.M_cut_ge_eight_div_eps.trans hm_cut
    have hge4 : 4 ≤ ctx.ε * m / 2 := by have := (div_le_iff₀ hε_pos).mp hm_8; linarith
    linarith [Real.add_one_le_exp (ctx.ε * m / 2)]
  have hC4_pos : 0 ≤ ctx.C_4 := by linarith [ctx.C_4_ge_two]
  have hC5_pos : 0 ≤ ctx.C_5 := by dsimp only [C_5]; linarith [ctx.C_4_ge_two]
  have h_p2 : 2 * ctx.C_4 * ctx.C_5 ^ 2 * (2 + m) ^ (ctx.C_4 + 2 * ctx.C_5) ≤ Real.exp (15 * ctx.ε * m) :=
    poly_le_exp_of_ge (by positivity) (by positivity) (by positivity) (ctx.M_cut_ge_p2.trans hm_cut)
  have h1e_pos : 0 < 1 - Real.exp (-8 * ctx.ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h_p3 : ctx.C_4 / (1 - Real.exp (-8 * ctx.ε)) * (2 + m) ^ ctx.C_4 ≤ Real.exp (2 * ctx.ε * m) :=
    poly_le_exp_of_ge (div_nonneg hC4_pos h1e_pos.le) hC4_pos (by positivity) (ctx.M_cut_ge_p3.trans hm_cut)
  have h_p4 : 12 * ctx.C_5 * (2 + m) ^ ctx.C_5 ≤ Real.exp (ctx.κ * m / 2) := by
    have h := poly_le_exp_of_ge (by positivity) hC5_pos (by linarith [ctx.hκ_pos]) (ctx.M_cut_ge_p4.trans hm_cut)
    rwa [show ctx.κ / 2 * m = ctx.κ * m / 2 by ring] at h
  have hd'_drop : d' ≤ m - 1 := by simpa only [d', m, z, z', ← hcast, ← hsucc] using ch.depth_drop k_last
  have hd'_nn : 0 ≤ d' := ch.depth_nonneg ⟨K + 1, by omega⟩ h0_nn
  have hbn_last : ∀ i : ℕ, inSeg z z' i → eucOpNorm (ctx.T z i) ≤ Real.exp ((1 - ctx.κ) * m) := fun i hi => by
    simpa only [m, z, z', ← hcast, ← hsucc] using ch.block_norm k_last i (by simpa only [hcast, hsucc] using hi)
  let Z_prev : ℂ → ℂ × ℂ := P.Z_bdry (Fin.last K)
  let Z_new : ℤ → ℂ → ℂ × ℂ := fun i t => S.Φ i (Z_prev t)
  let Z_end : ℂ → ℂ × ℂ := fun t => S.Φ (z' : ℤ) (Z_prev t)
  let M_new : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => S.DΦ (z' : ℤ) (Z_prev t)
  let err_new : ℂ → ℂ × ℂ := fun t => Z_end t - cMatApp (cMatOfReal (ctx.T z z')) (Z_prev t)
  have hz'_mem : (z' : ℤ) ∈ Finset.Icc ((min z z' : ℕ) : ℤ) ((max z z' : ℕ) : ℤ) :=
    Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right z z', by exact_mod_cast le_max_right z z'⟩
  have hT_to_z' : ∀ r : Fin (K + 2), eucOpNorm (ctx.T (ch.b ⟨r.val, by omega⟩) z') ≤
      ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (ctx.Δ (ch.b ⟨r.val, by omega⟩) - d') := fun r => by
    have hmin_r : ∀ i : ℕ, min (ch.b ⟨r.val, by omega⟩) z' ≤ i → i ≤ max (ch.b ⟨r.val, by omega⟩) z' → d' ≤ ctx.Δ i := fun i hi1 hi2 =>
      ch.running_min ⟨K + 1, by omega⟩ i (ch.inSeg_mono (show (⟨r.val, by omega⟩ : Fin (ch.K + 1)) ≤ ⟨K + 1, by omega⟩ by
        change r.val ≤ K + 1; omega) ⟨hi1, hi2⟩)
    have h1 := ctx.htri (ch.b_le_j ⟨r.val, by omega⟩) (ch.b_le_j ⟨K + 1, by omega⟩) hmin_r
    rw [abs_of_nonneg hd'_nn] at h1
    have hpow : (2 + d') ^ ctx.C_T ≤ (2 + m) ^ ctx.C_4 :=
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [ctx.hCT])).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) ctx.C_T_le_C_4)
    calc eucOpNorm (ctx.T (ch.b ⟨r.val, by omega⟩) z')
        ≤ ctx.C_T * (2 + d') ^ ctx.C_T * Real.exp (ctx.Δ (ch.b ⟨r.val, by omega⟩) + d' - 2 * d') := h1
      _ ≤ ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (ctx.Δ (ch.b ⟨r.val, by omega⟩) - d') := by
          rw [show ctx.Δ (ch.b ⟨r.val, by omega⟩) + d' - 2 * d' = ctx.Δ (ch.b ⟨r.val, by omega⟩) - d' by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul ctx.C_T_le_C_4 hpow (by positivity) hC4_pos) (Real.exp_pos _).le
  have herr_new_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      cNorm (err_new t) ≤ ‖t‖ * Real.exp (-d' - 8 * ctx.ε * m) := fun t ht => by
    have hsb := (single_block_holomorphic_error S.hrad_pos (by linarith [S.hM_ge1]) (S.hΦreg _ hz'_mem).1
      (S.hΦreg _ hz'_mem).2.1 (S.hΦreg _ hz'_mem).2.2.2 (S.hΦder _ hz'_mem) (S.hZprev_mem t ht)).1
    have hM_nn : 0 ≤ S.M_max := by linarith [S.hM_ge1]
    have hcn_nn : 0 ≤ cNorm (Z_prev t) := cNorm_nonneg _
    calc cNorm (err_new t)
        ≤ 2 * eucOpNorm (ctx.T z z') * (Real.exp (m ^ (9 / 10 : ℝ)) * S.M_max * cNorm (Z_prev t)) * cNorm (Z_prev t) := hsb
      _ ≤ 2 * (ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (m - d')) *
            (ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (-23 * ctx.ε * m)) *
            (ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-m)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hT_to_z' ⟨K, by omega⟩) zero_le_two)
            (S.hratio_sharp t ht) (by positivity) (by positivity)) (S.hZprev_le t ht) hcn_nn (by positivity)
      _ = (2 * ctx.C_4 * ctx.C_5 ^ 2 * (2 + m) ^ (ctx.C_4 + 2 * ctx.C_5)) * ‖t‖ * Real.exp (-d' - 23 * ctx.ε * m) := by
          have hadd : (2 + m) ^ ctx.C_4 * (2 + m) ^ ctx.C_5 * (2 + m) ^ ctx.C_5 = (2 + m) ^ (ctx.C_4 + 2 * ctx.C_5) := by
            rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
          have hexp : Real.exp (m - d') * Real.exp (-23 * ctx.ε * m) * Real.exp (-m) = Real.exp (-d' - 23 * ctx.ε * m) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ = (2 * ctx.C_4 * ctx.C_5 ^ 2 * ((2 + m) ^ ctx.C_4 * (2 + m) ^ ctx.C_5 * (2 + m) ^ ctx.C_5)) *
                ‖t‖ * (Real.exp (m - d') * Real.exp (-23 * ctx.ε * m) * Real.exp (-m)) := by ring
            _ = _ := by rw [hadd, hexp]
      _ ≤ Real.exp (15 * ctx.ε * m) * ‖t‖ * Real.exp (-d' - 23 * ctx.ε * m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_p2 (norm_nonneg t)) (Real.exp_pos _).le
      _ = ‖t‖ * Real.exp (-d' - 8 * ctx.ε * m) := by
          rw [mul_comm (Real.exp (15 * ctx.ε * m)), mul_assoc, ← Real.exp_add]; congr 2; ring
  have htele_end : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      Z_end t - t • ctx.X₀_c z' =
        ∑ r : Fin (K + 1), cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) z'))
          (if hr : r.val < K then P.err ⟨r.val, hr⟩ t else err_new t) := fun t ht => by
    have hprev_tele : Z_prev t - t • ctx.X₀_c z =
        ∑ r : Fin K, cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) z)) (P.err r t) := by
      by_cases hK0 : K = 0
      · subst hK0
        rw [show z = ctx.p from ch.b_zero, show Z_prev t = t • ctx.X₀_c ctx.p from P.Z_zero_eq t, sub_self]
        exact (Fin.sum_univ_zero _).symm
      · have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * m)) ⊆ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch_prev.b ⟨K - 1, by omega⟩))) :=
          ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (S.hm_le_prev hK0) hε_pos.le))
        have hpt := P.telescope_eq (Fin.last K) t (by simpa only [Fin.val_last, hK0, ↓reduceDIte] using hsub ht)
        exact hpt.trans (Finset.sum_congr rfl fun _ _ => rfl)
    rw [Fin.sum_univ_castSucc]
    have hlast_term : cMatApp (cMatOfReal (ctx.T (ch.b ⟨(Fin.last K).val + 1, by omega⟩) z'))
        (if hr : (Fin.last K).val < K then P.err ⟨(Fin.last K).val, hr⟩ t else err_new t) = err_new t := by
      have hT1 : ctx.T z' z' = 1 := by simp [T, transferMat, forwardTransfer]
      rw [show ch.b ⟨(Fin.last K).val + 1, by omega⟩ = z' from rfl, hT1]
      simp only [show ¬ (Fin.last K).val < K by simp, ↓reduceDIte, cMatOfReal, cMatApp]; ext <;> simp
    have hprev_sum : ∑ r : Fin K, cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.castSucc.val + 1, by omega⟩) z'))
        (if hr : r.castSucc.val < K then P.err ⟨r.castSucc.val, hr⟩ t else err_new t) =
        cMatApp (cMatOfReal (ctx.T z z')) (Z_prev t) - t • ctx.X₀_c z' := by
      have hlin : cMatApp (cMatOfReal (ctx.T z z')) (Z_prev t - t • ctx.X₀_c z) =
          cMatApp (cMatOfReal (ctx.T z z')) (Z_prev t) - t • ctx.X₀_c z' := by
        rw [cMatApp_sub, cMatApp_smul, ctx.X₀_c_trans z z']
      rw [← hlin, hprev_tele, cMatApp_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [show r.castSucc.val < K from r.isLt, ↓reduceDIte]
      rw [← cMatApp_mul]
      have hmul : cMatOfReal (ctx.T z z') * cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) z) =
          cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) z') := by
        rw [← ctx.T_mul (ch.b ⟨r.val + 1, by omega⟩) z z']
        ext p q; simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg (fun M => cMatApp M (P.err r t)) hmul.symm
    rw [hlast_term, hprev_sum]; dsimp only [err_new]; abel
  have hZend_err : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      cNorm (Z_end t - t • ctx.X₀_c z') ≤ ‖t‖ * Real.exp (-d' - 6 * ctx.ε * m) := fun t ht => by
    rw [htele_end t ht]
    let m_arr : Fin (K + 1) → ℝ := fun r => ctx.Δ (ch.b ⟨r.val, by omega⟩)
    let d_arr : Fin (K + 1) → ℝ := fun r => ctx.Δ (ch.b ⟨r.val + 1, by omega⟩)
    have hsep : ∀ r : Fin K, m_arr ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ ≤ m_arr ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ - 1 :=
      fun r => ch.depth_drop ⟨r.val, by omega⟩
    have hterm : ∀ r : Fin (K + 1),
        cNorm (cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) z'))
          (if hr : r.val < K then P.err ⟨r.val, hr⟩ t else err_new t)) ≤
          (ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (d_arr r - d')) * (‖t‖ * Real.exp (-d_arr r - 8 * ctx.ε * m_arr r)) := fun r => by
      have herr_r : cNorm (if hr : r.val < K then P.err ⟨r.val, hr⟩ t else err_new t) ≤
          ‖t‖ * Real.exp (-d_arr r - 8 * ctx.ε * m_arr r) := by
        split_ifs with hr
        · have hm_le : m ≤ m_arr r := ch.depth_antitone (show (⟨r.val, by omega⟩ : Fin (ch.K + 1)) ≤ ⟨K, by omega⟩ by
            change r.val ≤ K; omega)
          exact P.err_le ⟨r.val, hr⟩ t (ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hε_pos.le)) ht)
        · have hr_eq : r.val = K := by omega
          have hm_eq : m_arr r = m := by dsimp only [m_arr, m, z]; congr 2; ext; exact hr_eq
          have hd_eq : d_arr r = d' := by dsimp only [d_arr, d', z']; congr 2; ext; dsimp only; omega
          rw [hm_eq, hd_eq]; exact herr_new_le t ht
      exact (cNorm_cMatOfReal_app_le _ _).trans (mul_le_mul (hT_to_z' ⟨r.val + 1, by omega⟩) herr_r (cNorm_nonneg _) (by positivity))
    have htel := one_separated_block_error_telescope m_arr d_arr (m' := d') (M_prop := ctx.C_4 * (2 + m) ^ ctx.C_4)
      (t := ‖t‖) hε_pos (by positivity) hsep
    rw [abs_of_nonneg (norm_nonneg t)] at htel
    calc cNorm (∑ r : Fin (K + 1), cMatApp (cMatOfReal (ctx.T (ch.b ⟨r.val + 1, by omega⟩) z'))
            (if hr : r.val < K then P.err ⟨r.val, hr⟩ t else err_new t))
        ≤ ∑ r : Fin (K + 1), (ctx.C_4 * (2 + m) ^ ctx.C_4 * Real.exp (d_arr r - d')) *
            (‖t‖ * Real.exp (-d_arr r - 8 * ctx.ε * m_arr r)) := (cNorm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hterm r)
      _ ≤ ctx.C_4 * (2 + m) ^ ctx.C_4 * ‖t‖ * Real.exp (-d' - 8 * ctx.ε * m) / (1 - Real.exp (-8 * ctx.ε)) := htel
      _ = (ctx.C_4 / (1 - Real.exp (-8 * ctx.ε)) * (2 + m) ^ ctx.C_4) * ‖t‖ * Real.exp (-d' - 8 * ctx.ε * m) := by ring
      _ ≤ Real.exp (2 * ctx.ε * m) * ‖t‖ * Real.exp (-d' - 8 * ctx.ε * m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_p3 (norm_nonneg t)) (Real.exp_pos _).le
      _ = ‖t‖ * Real.exp (-d' - 6 * ctx.ε * m) := by
          rw [mul_comm (Real.exp (2 * ctx.ε * m)), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hZend_le : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      cNorm (Z_end t) ≤ ctx.C_5 * (2 + d') ^ ctx.C_5 * ‖t‖ * Real.exp (-d') := fun t ht => by
    have htri_e : cNorm (Z_end t) ≤ cNorm (t • ctx.X₀_c z') + cNorm (Z_end t - t • ctx.X₀_c z') := by
      have heq : Z_end t = t • ctx.X₀_c z' + (Z_end t - t • ctx.X₀_c z') := by abel
      conv_lhs => rw [heq]
      exact cNorm_triangle _ _
    have hX0_z' : cNorm (ctx.X₀_c z') ≤ ctx.C_4 * (2 + d') ^ ctx.C_4 * Real.exp (-d') := by
      rw [ctx.cNorm_X₀_c_eq]
      have h1 := ctx.norm2_X₀_le (ch.b_le_j ⟨K + 1, by omega⟩) (ch.running_min ⟨K + 1, by omega⟩)
      change norm2 (ctx.X₀ z') ≤ ctx.C_4 * (2 + |d'|) ^ ctx.C_4 * Real.exp (-d') at h1
      rwa [abs_of_nonneg hd'_nn] at h1
    have h2d1 : (1 : ℝ) ≤ (2 + d') ^ ctx.C_4 := Real.one_le_rpow (by linarith) hC4_pos
    have hpow45 : (2 + d') ^ ctx.C_4 ≤ (2 + d') ^ ctx.C_5 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [C_5]; linarith [ctx.C_4_ge_two])
    calc cNorm (Z_end t)
        ≤ ‖t‖ * (ctx.C_4 * (2 + d') ^ ctx.C_4 * Real.exp (-d')) + ‖t‖ * Real.exp (-d') := by
          rw [cNorm_smul] at htri_e
          exact htri_e.trans (add_le_add (mul_le_mul_of_nonneg_left hX0_z' (norm_nonneg t))
            ((hZend_err t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg t))))
      _ = (ctx.C_4 * (2 + d') ^ ctx.C_4 + 1) * ‖t‖ * Real.exp (-d') := by ring
      _ ≤ ctx.C_5 * (2 + d') ^ ctx.C_5 * ‖t‖ * Real.exp (-d') := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg t)) (Real.exp_pos _).le
          have hC42 := ctx.C_4_ge_two; dsimp only [C_5] at hpow45 ⊢; nlinarith
  have hZnew_le : ∀ i : ℕ, inSeg z z' i → ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
      cNorm (Z_new (i : ℤ) t) ≤ 2 * ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.κ * m) := fun i hi t ht => by
    have him : (i : ℤ) ∈ Finset.Icc ((min z z' : ℕ) : ℤ) ((max z z' : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    have hsb := (single_block_holomorphic_error S.hrad_pos (by linarith [S.hM_ge1]) (S.hΦreg _ him).1
      (S.hΦreg _ him).2.1 (S.hΦreg _ him).2.2.2 (S.hΦder _ him) (S.hZprev_mem t ht)).2
    have hrat2 : 1 + 2 * Real.exp (m ^ (9 / 10 : ℝ)) * S.M_max * cNorm (Z_prev t) ≤ 2 := by
      have := S.hratio t ht; have := (Real.exp_lt_one_iff.mpr (show -10 * ctx.ε * m < 0 by nlinarith)).le; nlinarith
    have hM_nn : 0 ≤ S.M_max := by linarith [S.hM_ge1]
    have hcn_nn : 0 ≤ cNorm (Z_prev t) := cNorm_nonneg _
    calc cNorm (Z_new (i : ℤ) t)
        ≤ eucOpNorm (ctx.T z i) * (1 + 2 * Real.exp (m ^ (9 / 10 : ℝ)) * S.M_max * cNorm (Z_prev t)) * cNorm (Z_prev t) := hsb
      _ ≤ Real.exp ((1 - ctx.κ) * m) * 2 * (ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-m)) :=
          mul_le_mul (mul_le_mul (hbn_last i hi) hrat2 (by positivity) (Real.exp_pos _).le)
            (S.hZprev_le t ht) hcn_nn (by positivity)
      _ = 2 * ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * Real.exp (-ctx.κ * m) := by
          have hexp : Real.exp ((1 - ctx.κ) * m) * Real.exp (-m) = Real.exp (-ctx.κ * m) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = 2 * ctx.C_5 * (2 + m) ^ ctx.C_5 * ‖t‖ * (Real.exp ((1 - ctx.κ) * m) * Real.exp (-m)) := by ring
            _ = _ := by rw [hexp]
  have hXnew_le : ∀ i : ℕ, inSeg z z' i →
      ∀ t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * m / 2)),
        cNorm (deriv (Z_new (i : ℤ)) t) ≤ Real.exp (-ctx.κ * m / 2) := fun i hi t ht => by
    have him : (i : ℤ) ∈ Finset.Icc ((min z z' : ℕ) : ℤ) ((max z z' : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    have hdiff_i : DifferentiableOn ℂ (Z_new (i : ℤ)) (ball 0 (Real.exp (ctx.ε * m))) :=
      (S.hΦreg _ him).2.1.comp S.hZprev_diff S.hZprev_mem
    have hb_i : ∀ s ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
        cNorm (Z_new (i : ℤ) s) ≤ 2 * ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (ctx.ε * m) * Real.exp (-ctx.κ * m) := fun s hs => by
      have hs_lt : ‖s‖ < Real.exp (ctx.ε * m) := by simpa only [mem_ball, dist_zero_right] using hs
      exact (hZnew_le i hi s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_lt.le (by positivity)) (Real.exp_pos _).le)
    have hc := cNorm_deriv_le_of_ball h4_exp hdiff_i hb_i ht
    have hcancel : 6 * (2 * ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (ctx.ε * m) * Real.exp (-ctx.κ * m)) /
        Real.exp (ctx.ε * m) = 12 * ctx.C_5 * (2 + m) ^ ctx.C_5 * Real.exp (-ctx.κ * m) := by
      field_simp [(Real.exp_pos (ctx.ε * m)).ne']; ring
    rw [hcancel] at hc
    calc cNorm (deriv (Z_new (i : ℤ)) t)
        ≤ Real.exp (ctx.κ * m / 2) * Real.exp (-ctx.κ * m) := hc.trans (mul_le_mul_of_nonneg_right h_p4 (Real.exp_pos _).le)
      _ = Real.exp (-ctx.κ * m / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hXbdry_err : ∀ t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * m / 2)),
      cNorm (deriv Z_prev t - ctx.X₀_c z) ≤ Real.exp (-m - 4 * ctx.ε * m) ∧
      cNorm (deriv Z_end t - ctx.X₀_c z') ≤ Real.exp (-d' - 4 * ctx.ε * m) := fun t ht => by
    have h6le : 6 ≤ Real.exp (2 * ctx.ε * m) := by
      have h1 : (4 : ℝ) ^ 4 ≤ (Real.exp (ctx.ε * m / 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) h4_exp 4
      rw [← Real.exp_natCast_mul] at h1
      rw [show ((4 : ℕ) : ℝ) * (ctx.ε * m / 2) = 2 * ctx.ε * m by push_cast; ring] at h1; linarith
    constructor
    · by_cases hK0 : K = 0
      · subst hK0
        have heq : Z_prev = fun s : ℂ => s • ctx.X₀_c z := by
          funext s; rw [show z = ctx.p from ch.b_zero]; exact P.Z_zero_eq s
        rw [heq, show deriv (fun s : ℂ => s • ctx.X₀_c z) t = ctx.X₀_c z from by
          simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (ctx.X₀_c z)).deriv, sub_self, cNorm_zero_prod]
        exact (Real.exp_pos _).le
      · let k_prev : Fin ch_prev.K := ⟨K - 1, by omega⟩
        have hprev_m : m ≤ ctx.Δ (ch_prev.b k_prev.castSucc) := S.hm_le_prev hK0
        have hsub_t : t ∈ closedBall (0 : ℂ) (2 * Real.exp (ctx.ε * ctx.Δ (ch_prev.b k_prev.castSucc) / 2)) :=
          closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two) ht
        have hpx := (P.X_bdry_err_le k_prev t hsub_t).2
        have hidx : k_prev.succ = Fin.last K := Fin.ext (by simp only [Fin.val_succ, Fin.val_last, k_prev]; omega)
        rw [hidx] at hpx
        change cNorm (deriv Z_prev t - ctx.X₀_c z) ≤ Real.exp (-m - 4 * ctx.ε * ctx.Δ (ch_prev.b k_prev.castSucc)) at hpx
        exact hpx.trans (Real.exp_le_exp.mpr (by nlinarith))
    · have hdiff_end : DifferentiableOn ℂ Z_end (ball 0 (Real.exp (ctx.ε * m))) :=
        (S.hΦreg _ hz'_mem).2.1.comp S.hZprev_diff S.hZprev_mem
      have hdiff_g : DifferentiableOn ℂ (fun s => Z_end s - s • ctx.X₀_c z') (ball 0 (Real.exp (ctx.ε * m))) :=
        hdiff_end.sub (differentiable_id.smul_const _).differentiableOn
      have hgb : ∀ s ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)),
          cNorm (Z_end s - s • ctx.X₀_c z') ≤ Real.exp (ctx.ε * m) * Real.exp (-d' - 6 * ctx.ε * m) := fun s hs => by
        have hs_lt : ‖s‖ < Real.exp (ctx.ε * m) := by simpa only [mem_ball, dist_zero_right] using hs
        exact (hZend_err s hs).trans (mul_le_mul_of_nonneg_right hs_lt.le (Real.exp_pos _).le)
      have hc := cNorm_deriv_le_of_ball h4_exp hdiff_g hgb ht
      have ht_in : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)) := by
        rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at ht
        have hsq : Real.exp (ctx.ε * m / 2) * Real.exp (ctx.ε * m / 2) = Real.exp (ctx.ε * m) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
      have hdg : deriv (fun s => Z_end s - s • ctx.X₀_c z') t = deriv Z_end t - ctx.X₀_c z' :=
        (((hdiff_end.differentiableAt (isOpen_ball.mem_nhds ht_in)).hasDerivAt).sub
          (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (ctx.X₀_c z'))).deriv
      rw [hdg] at hc
      have hcancel : 6 * (Real.exp (ctx.ε * m) * Real.exp (-d' - 6 * ctx.ε * m)) / Real.exp (ctx.ε * m) =
          6 * Real.exp (-d' - 6 * ctx.ε * m) := by field_simp [(Real.exp_pos (ctx.ε * m)).ne']
      rw [hcancel] at hc
      calc cNorm (deriv Z_end t - ctx.X₀_c z')
          ≤ Real.exp (2 * ctx.ε * m) * Real.exp (-d' - 6 * ctx.ε * m) := hc.trans (mul_le_mul_of_nonneg_right h6le (Real.exp_pos _).le)
        _ = Real.exp (-d' - 4 * ctx.ε * m) := by rw [← Real.exp_add]; congr 1; ring
  have hMnew_diff : ∀ p q : Fin 2, DifferentiableOn ℂ (fun t => M_new t p q) (ball 0 (Real.exp (ctx.ε * m))) := fun p q => by
    have h1 : DifferentiableOn ℂ (fun ζ => (S.Φ (z' : ℤ) ζ).1) (cBall S.rad) := differentiable_fst.comp_differentiableOn (S.hΦreg _ hz'_mem).2.1
    have h2 : DifferentiableOn ℂ (fun ζ => (S.Φ (z' : ℤ) ζ).2) (cBall S.rad) := differentiable_snd.comp_differentiableOn (S.hΦreg _ hz'_mem).2.1
    have ho := isOpen_cBall S.rad
    have hD_diff : DifferentiableOn ℂ (fun ζ => S.DΦ (z' : ℤ) ζ p q) (cBall S.rad) := by
      have heq : ∀ ζ ∈ cBall S.rad, S.DΦ (z' : ℤ) ζ p q =
          fderiv ℂ (fun w => if p = 0 then (S.Φ (z' : ℤ) w).1 else (S.Φ (z' : ℤ) w).2) ζ (if q = 0 then (1, 0) else (0, 1)) := fun ζ hζ => by
        have ha := (S.hΦreg _ hz'_mem).2.1.differentiableAt (ho.mem_nhds hζ)
        have hjac := (S.hΦreg _ hz'_mem).2.2.2 ζ hζ
        have hf1 : fderiv ℂ (fun w => (S.Φ (z' : ℤ) w).1) ζ =
            (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ (S.Φ (z' : ℤ)) ζ) :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
        have hf2 : fderiv ℂ (fun w => (S.Φ (z' : ℤ) w).2) ζ =
            (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ (S.Φ (z' : ℤ)) ζ) :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
        fin_cases p <;> fin_cases q
        · simp only [Fin.zero_eta, ↓reduceIte]; rw [hf1, ContinuousLinearMap.comp_apply, hjac (1, 0)]; simp [cMatApp]
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf1, ContinuousLinearMap.comp_apply, hjac (0, 1)]; simp [cMatApp]
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf2, ContinuousLinearMap.comp_apply, hjac (1, 0)]; simp [cMatApp]
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [hf2, ContinuousLinearMap.comp_apply, hjac (0, 1)]; simp [cMatApp]
      refine DifferentiableOn.congr ?_ heq
      fin_cases p <;> [exact h1.fderiv_apply_prod ho _; exact h2.fderiv_apply_prod ho _]
    exact hD_diff.comp S.hZprev_diff S.hZprev_mem
  have hMnew_entry : ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)), ∀ p q : Fin 2,
      ‖M_new t p q‖ ≤ 2 * Real.exp ((1 - ctx.κ) * m) := fun t ht p q => by
    have hd := S.hΦder (z' : ℤ) hz'_mem (Z_prev t) (S.hZprev_mem t ht) p q
    have hT_ent : ‖((ctx.T z z' p q : ℝ) : ℂ)‖ ≤ eucOpNorm (ctx.T z z') := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_entry_le_eucOpNorm _ p q
    have hrat1 : Real.exp (m ^ (9 / 10 : ℝ)) * S.M_max * cNorm (Z_prev t) ≤ 1 :=
      (S.hratio t ht).trans (by have := (Real.exp_lt_one_iff.mpr (show -10 * ctx.ε * m < 0 by nlinarith)).le; linarith)
    have hTz : eucOpNorm (ctx.T z z') ≤ Real.exp ((1 - ctx.κ) * m) := hbn_last z' ⟨min_le_right _ _, le_max_right _ _⟩
    have htri_n : ‖M_new t p q‖ ≤ ‖((ctx.T z z' p q : ℝ) : ℂ)‖ + ‖M_new t p q - (ctx.T z z' p q : ℂ)‖ := by
      simpa only [add_sub_cancel] using norm_add_le ((ctx.T z z' p q : ℝ) : ℂ) (M_new t p q - (ctx.T z z' p q : ℂ))
    have hd1 : ‖M_new t p q - (ctx.T z z' p q : ℂ)‖ ≤ eucOpNorm (ctx.T z z') :=
      hd.trans (mul_le_of_le_one_right (norm_nonneg _) hrat1)
    linarith
  refine ⟨{
    Z_new := Z_new, Z_end := Z_end, M_new := M_new, err_new := err_new
    Z_end_zero := by change S.Φ (z' : ℤ) (P.Z_bdry (Fin.last K) 0) = (0, 0); rw [P.Z_bdry_zero (Fin.last K), (S.hΦreg _ hz'_mem).1]
    Z_end_real := fun t ht => by
      have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact ht.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_cut hε_pos.le))
      have hpr := P.Z_bdry_real (Fin.last K) t ht
      have hmem : Z_prev (t : ℂ) ∈ cBall S.rad := S.hZprev_mem (t : ℂ) ht_ball
      have hre : Z_prev (t : ℂ) = (((Z_prev (t : ℂ)).1.re : ℂ), ((Z_prev (t : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl (hpr.1.trans (Complex.ofReal_im _).symm))
          (Complex.ext rfl (hpr.2.trans (Complex.ofReal_im _).symm))
      change (S.Φ (z' : ℤ) (Z_prev (t : ℂ))).1.im = 0 ∧ (S.Φ (z' : ℤ) (Z_prev (t : ℂ))).2.im = 0
      rw [hre] at hmem ⊢; exact (S.hΦreg _ hz'_mem).2.2.1 _ _ hmem
    Z_end_diff := (S.hΦreg _ hz'_mem).2.1.comp S.hZprev_diff S.hZprev_mem
    Z_new_diff := fun i hi => (S.hΦreg _ (Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩)).2.1.comp S.hZprev_diff S.hZprev_mem
    Z_new_start := fun t ht => S.hΦa (Z_prev t) (S.hZprev_mem t ht)
    Z_new_end := fun _ => rfl
    Z_new_real := fun i hi t ht => by
      have him : (i : ℤ) ∈ Finset.Icc ((min z z' : ℕ) : ℤ) ((max z z' : ℕ) : ℤ) :=
        Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * m)) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
      have hpr : (Z_prev (t : ℂ)).1.im = 0 ∧ (Z_prev (t : ℂ)).2.im = 0 := by
        by_cases hK0 : K = 0
        · subst hK0; rw [show Z_prev (t : ℂ) = (t : ℂ) • ctx.X₀_c ctx.p from P.Z_zero_eq (t : ℂ)]; simp [X₀_c]
        · let k_prev : Fin ch_prev.K := ⟨K - 1, by omega⟩
          have ht_p : |t| < Real.exp (ctx.ε * ctx.Δ (ch_prev.b k_prev.castSucc)) :=
            ht.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (S.hm_le_prev hK0) hε_pos.le))
          have hbe := P.Z_blk_end k_prev (t : ℂ) (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht_p)
          have hidx : k_prev.succ = Fin.last K := Fin.ext (by simp only [Fin.val_succ, Fin.val_last, k_prev]; omega)
          rw [hidx] at hbe; dsimp only [Z_prev]; rw [← hbe]
          exact P.Z_blk_real k_prev (ch_prev.b (Fin.last K)) (by rw [← hidx]; exact ⟨min_le_right _ _, le_max_right _ _⟩) t ht_p
      have hmem : Z_prev (t : ℂ) ∈ cBall S.rad := S.hZprev_mem (t : ℂ) ht_ball
      have hre : Z_prev (t : ℂ) = (((Z_prev (t : ℂ)).1.re : ℂ), ((Z_prev (t : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl (hpr.1.trans (Complex.ofReal_im _).symm))
          (Complex.ext rfl (hpr.2.trans (Complex.ofReal_im _).symm))
      change (S.Φ (i : ℤ) (Z_prev (t : ℂ))).1.im = 0 ∧ (S.Φ (i : ℤ) (Z_prev (t : ℂ))).2.im = 0
      rw [hre] at hmem ⊢; exact (S.hΦreg _ him).2.2.1 _ _ hmem
    Z_new_step := fun i hi1 hi2 t ht => S.hΦstep (i : ℤ) (by exact_mod_cast hi1) (by exact_mod_cast hi2) (Z_prev t) (S.hZprev_mem t ht)
    M_new_diff := hMnew_diff
    M_new_det := fun t ht => S.hDΦ_det1 _ hz'_mem (Z_prev t) (S.hZprev_mem t ht)
    M_new_deriv := fun t ht => (deriv_comp_scaleTransferDisk (S.hΦreg _ hz'_mem).2.1 (S.hΦreg _ hz'_mem).2.2.2 S.hZprev_diff S.hZprev_mem).2 t ht
    M_new_entry := hMnew_entry, err_new_le := herr_new_le, tele_end := htele_end
    Z_end_err_le := hZend_err, Z_end_le := hZend_le, Z_new_le := hZnew_le
    X_new_le := hXnew_le, X_bdry_err := hXbdry_err }⟩

end ArmBlockCtx

end

end SmallParameterStandardMap.TwoPeak.R18
