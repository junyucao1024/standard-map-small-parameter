module

public import SmallParameterStandardMap.Rigidity.R23.Core

@[expose] public section

/-!
# R27 Step 8a1a: Frame Independence of Canonical Profiles Modulo Degree-`≤ 4` Polynomials

Proves that changing the invertible frame matrix `B` to another invertible frame matrix `B'`
with the same determinant (`B'.det = B.det ≠ 0`) shifts the canonical profile
`t ↦ B.det * det2 (curveCompSeq B C 0 t) E_t + curveShearSeries B C t`
by a polynomial of degree `≤ 4` (independent of `t` and `E_t`).

This bridges `MarkedProfileGrid.profile_is_canonical` (which uses `B_L = frameFamily k A`) with
`borelProfileCode` (which uses `B' = diagFrameMat (B_L.det)`).
-/

namespace SmallParameterStandardMap.R27.Step8

open Filter Set Metric Topology Polynomial
open scoped BigOperators
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23

/-! ## 1. Elementary frame-complement algebra & exact shear telescoping -/

/-- `B.det * det2 (frameComp B v) v = 1` for invertible `B` and nonzero `v`. -/
lemma frameComp_bracket_one {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    B.det * det2 (frameComp B v) v = 1 := by
  have hBv : matApp B v ≠ 0 := by
    intro h0; apply hv
    rw [← matApp_inv_matApp hB v, h0]; simp [matApp]
  have hns : normSq2 (matApp B v) ≠ 0 := (normSq2_pos_of_ne_zero hBv).ne'
  have hdet : det2 (matApp B (frameComp B v)) (matApp B v) = B.det * det2 (frameComp B v) v :=
    det2_matApp B (frameComp B v) v
  rw [← hdet]
  have happ : matApp B (frameComp B v) = eucComp (matApp B v) := by
    dsimp [frameComp]; exact matApp_matApp_inv hB _
  rw [happ]
  dsimp [eucComp, det2, normSq2] at hns ⊢
  field_simp [hns]; ring

/-- Two equal-determinant frames `B, B'` have complements differing by a scalar multiple of `v`:
`frameComp B' v = frameComp B v + (B.det * det2 (frameComp B v) (frameComp B' v)) • v`. -/
lemma frameComp_sub_eq_smul {B B' : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (hdet : B'.det = B.det) {v : ℝ × ℝ} (hv : v ≠ 0) :
    frameComp B' v = frameComp B v + (B.det * det2 (frameComp B v) (frameComp B' v)) • v := by
  have h1 : B.det * det2 (frameComp B v) v = 1 := frameComp_bracket_one hB hv
  have h2 : B.det * det2 (frameComp B' v) v = 1 := by
    rw [← hdet]; exact frameComp_bracket_one (by rwa [hdet]) hv
  set D := frameComp B v
  set D' := frameComp B' v
  have hd : det2 D v = B.det⁻¹ := by
    apply mul_left_cancel₀ hB; rw [h1, mul_inv_cancel₀ hB]
  have hd' : det2 D' v = B.det⁻¹ := by
    apply mul_left_cancel₀ hB; rw [h2, mul_inv_cancel₀ hB]
  have hcr : ∀ u : ℝ × ℝ, det2 u v = 0 → det2 D u = 0 → u = 0 := by
    intro u huv hDu
    have hDne : det2 D v ≠ 0 := by rw [hd]; exact inv_ne_zero hB
    have hx1 : u.1 * det2 D v = 0 := by
      have : u.1 * det2 D v = D.1 * det2 u v + v.1 * det2 D u := by dsimp [det2]; ring
      rw [this, huv, hDu]; ring
    have hx2 : u.2 * det2 D v = 0 := by
      have : u.2 * det2 D v = D.2 * det2 u v + v.2 * det2 D u := by dsimp [det2]; ring
      rw [this, huv, hDu]; ring
    exact Prod.ext ((mul_eq_zero.mp hx1).resolve_right hDne)
      ((mul_eq_zero.mp hx2).resolve_right hDne)
  have hu0 := hcr (D' - (D + (B.det * det2 D D') • v))
    (by
      dsimp [det2] at hd hd' ⊢
      have : (D'.1 - (D.1 + B.det * (D.1 * D'.2 - D.2 * D'.1) * v.1)) * v.2 -
          (D'.2 - (D.2 + B.det * (D.1 * D'.2 - D.2 * D'.1) * v.2)) * v.1 =
          (D'.1 * v.2 - D'.2 * v.1) - (D.1 * v.2 - D.2 * v.1) := by ring
      rw [this, hd', hd, sub_self])
    (by
      dsimp [det2] at hd ⊢
      have : D.1 * (D'.2 - (D.2 + B.det * (D.1 * D'.2 - D.2 * D'.1) * v.2)) -
          D.2 * (D'.1 - (D.1 + B.det * (D.1 * D'.2 - D.2 * D'.1) * v.1)) =
          (D.1 * D'.2 - D.2 * D'.1) * (1 - B.det * (D.1 * v.2 - D.2 * v.1)) := by ring
      rw [this, hd, mul_inv_cancel₀ hB, sub_self, mul_zero])
  exact sub_eq_zero.mp hu0

/-- Exact algebraic telescoping for `curveShearStep` under a frame change `B ↦ B'` with
`B'.det = B.det ≠ 0`. -/
lemma curveShearStep_frame_sub {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z_lift E Y : ℝ × ℝ}
    {B B' : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) (hdet : B'.det = B.det)
    (C : CanonicalStableCurve A d i₀ z_lift E Y B.det)
    (C' : CanonicalStableCurve A d i₀ z_lift E Y B'.det)
    (hCeq : ∀ (j : ℤ) (s : ℝ), C'.Γ j s = C.Γ j s)
    (hvel : ∀ (j : ℤ) (s : ℝ), deriv (C.Γ j) s ≠ 0)
    (i : ℕ) (t : ℝ) :
    curveShearStep B' C' i t - curveShearStep B C i t =
      B.det * det2 (curveCompSeq B C (i : ℤ) t) (curveCompSeq B' C' (i : ℤ) t) -
      B.det * det2 (curveCompSeq B C ((i : ℤ) + 1) t) (curveCompSeq B' C' ((i : ℤ) + 1) t) := by
  have hCfun : ∀ j : ℤ, C'.Γ j = C.Γ j := fun j => funext (hCeq j)
  set D₀ := curveCompSeq B C (i : ℤ) t
  set D₀' := curveCompSeq B' C' (i : ℤ) t
  set D₁ := curveCompSeq B C ((i : ℤ) + 1) t
  set D₁' := curveCompSeq B' C' ((i : ℤ) + 1) t
  set Y₀ := deriv (C.Γ (i : ℤ)) t
  set Y₁ := deriv (C.Γ ((i : ℤ) + 1)) t
  set M := scheduleLiftDeriv A d (i₀ + (i : ℤ)) (C.Γ (i : ℤ) t)
  set g₀ := B.det * det2 D₀ D₀'
  set g₁ := B.det * det2 D₁ D₁'
  have hD₀' : D₀' = D₀ + g₀ • Y₀ := by
    have h1 : D₀' = frameComp B' Y₀ := by dsimp [D₀', curveCompSeq, Y₀]; rw [hCfun]
    have h2 : D₀ = frameComp B Y₀ := rfl
    rw [h1, frameComp_sub_eq_smul hB hdet (hvel (i : ℤ) t), ← h2, ← h1]
  have hD₁' : D₁' = D₁ + g₁ • Y₁ := by
    have h1 : D₁' = frameComp B' Y₁ := by dsimp [D₁', curveCompSeq, Y₁]; rw [hCfun]
    have h2 : D₁ = frameComp B Y₁ := rfl
    rw [h1, frameComp_sub_eq_smul hB hdet (hvel ((i : ℤ) + 1) t), ← h2, ← h1]
  have hMY : matApp M Y₀ = Y₁ := by
    have hdiff0 : DifferentiableAt ℝ (C.Γ (i : ℤ)) t := (C.analytic (i : ℤ) t trivial).differentiableAt
    have hp1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (C.Γ (i : ℤ) t) :=
      hasFDerivAt_fst
    have hp2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (C.Γ (i : ℤ) t) :=
      hasFDerivAt_snd
    have hsin : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.1)
        (Real.cos (C.Γ (i : ℤ) t).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) (C.Γ (i : ℤ) t) :=
      (Real.hasDerivAt_sin (C.Γ (i : ℤ) t).1).comp_hasFDerivAt _ hp1
    have hstep := (((hp1.const_mul 2).sub hp2).add
      (hsin.const_mul (A * d.entry (i₀ + (i : ℤ)).natAbs))).prodMk hp1
    have hcomp := hstep.comp_hasDerivAt t hdiff0.hasDerivAt
    have htr : C.Γ ((i : ℤ) + 1) =
        (fun x : ℝ × ℝ => ((((fun y : ℝ × ℝ => 2 * y.1) - fun p : ℝ × ℝ => p.2) +
          fun y : ℝ × ℝ => A * d.entry (i₀ + (i : ℤ)).natAbs * Real.sin y.1) x, x.1)) ∘ C.Γ (i : ℤ) :=
      funext fun s => by
        rw [C.transport (i : ℤ) s]
        exact Prod.ext (by simp [scheduleLift]; ring) (by simp [scheduleLift])
    dsimp only [Y₁, Y₀, M]
    rw [htr, hcomp.deriv]
    exact Prod.ext (by simp [matApp, scheduleLiftDeriv]; ring) (by simp [matApp, scheduleLiftDeriv])
  have hMdet : M.det = 1 := by
    dsimp [M, scheduleLiftDeriv]; rw [Matrix.det_fin_two]; simp
  have hbr0 : B.det * det2 D₀ Y₀ = 1 := frameComp_bracket_one hB (hvel (i : ℤ) t)
  have hbr1 : B.det * det2 D₁ Y₁ = 1 := frameComp_bracket_one hB (hvel ((i : ℤ) + 1) t)
  have hdet_YM : B.det * det2 Y₁ (matApp M D₀) = -1 := by
    rw [← hMY, det2_matApp, hMdet, one_mul]
    have : det2 Y₀ D₀ = -det2 D₀ Y₀ := by dsimp [det2]; ring
    rw [this]; linarith
  have hstep' : curveShearStep B' C' i t = B.det * det2 D₁' (matApp M D₀') := by
    change B'.det * det2 D₁' (matApp (scheduleLiftDeriv A d (i₀ + (i : ℤ)) (C'.Γ (i : ℤ) t)) D₀') =
      B.det * det2 D₁' (matApp M D₀')
    rw [show scheduleLiftDeriv A d (i₀ + (i : ℤ)) (C'.Γ (i : ℤ) t) = M by rw [hCeq]]
    exact congrArg (· * _) hdet
  have hstep : curveShearStep B C i t = B.det * det2 D₁ (matApp M D₀) := rfl
  rw [hstep', hstep, hD₀', hD₁']
  have hMadd : matApp M (D₀ + g₀ • Y₀) = matApp M D₀ + g₀ • Y₁ := by
    rw [← hMY]; ext <;> simp [matApp] <;> ring
  rw [hMadd]
  have hexp : det2 (D₁ + g₁ • Y₁) (matApp M D₀ + g₀ • Y₁) =
      det2 D₁ (matApp M D₀) + g₀ * det2 D₁ Y₁ + g₁ * det2 Y₁ (matApp M D₀) := by
    dsimp [det2]; ring
  rw [hexp]
  calc B.det * (det2 D₁ (matApp M D₀) + g₀ * det2 D₁ Y₁ + g₁ * det2 Y₁ (matApp M D₀)) -
        B.det * det2 D₁ (matApp M D₀)
      = g₀ * (B.det * det2 D₁ Y₁) + g₁ * (B.det * det2 Y₁ (matApp M D₀)) := by ring
    _ = g₀ - g₁ := by rw [hbr1, hdet_YM]; ring

/-! ## 2. Growing-disk complex bound for `compComplex B (D.Γ_C j)` -/

/-- Growing-disk nonvanishing and bound `‖compComplex B (D.Γ_C j) w‖ ≤ C_B * exp(1.03 χ j)`
on `ball 0 (exp(0.80 χ j))` for all sufficiently large `j`. -/
lemma compComplex_growing_disk_bound (D : RegularOrbitData)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    ∃ (N_B : ℕ) (C_B : ℝ), 0 < C_B ∧
      ∀ j ≥ N_B, ∀ w ∈ ball (0 : ℂ) (Real.exp ((80 / 100) * D.χ * (j : ℝ))),
        qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 ∧
        ‖compComplex B (D.Γ_C (j : ℤ)) w‖ ≤ C_B * Real.exp ((103 / 100) * D.χ * (j : ℝ)) := by
  obtain ⟨N_g, C_g, hCg0, hgrow⟩ := D.growing_disk_deriv_bound
  obtain ⟨c_B, C_B, hcB_pos, hCB_pos, hB_lo, hB_hi, hBinv_hi⟩ := exists_frame_lower_bound hB
  have hlim_close : Tendsto (fun i : ℕ =>
      (C_B * C_g) * Real.exp (-(13 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (13 / 100) * D.χ)
      (by linarith [D.χ_pos])).const_mul (C_B * C_g)
  obtain ⟨N_c, hN_c⟩ := Filter.eventually_atTop.mp
    (hlim_close.eventually (gt_mem_nhds (by
      have := D.one_le_K₀; positivity : 0 < (1 / 8) * c_B * D.K₀⁻¹)))
  refine ⟨max N_g N_c, (8 * C_B ^ 2 * D.K₀) / (c_B ^ 2 * D.K₀⁻¹ ^ 2), by
    have := D.one_le_K₀; positivity, fun j hj w hw => ?_⟩
  have herr_d := hgrow j (le_trans (le_max_left _ _) hj) w hw
  have herr_u : ‖uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B (D.Y_seq j))‖ ≤
      (1 / 8) * norm2 (matApp B (D.Y_seq j)) := by
    have hu_sub : uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B (D.Y_seq j)) =
        matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 (D.Y_seq j)) := by
      dsimp [uComplex]; rw [toC2_matApp, ← matAppC_sub]
    rw [hu_sub]
    have h1 : ‖matAppC B (deriv (D.Γ_C (j : ℤ)) w - toC2 (D.Y_seq j))‖ ≤
        (C_B * C_g) * Real.exp (-(114 / 100) * D.χ * (j : ℝ)) :=
      (hB_hi _).trans ((mul_le_mul_of_nonneg_left herr_d hCB_pos.le).trans_eq (by ring))
    have h2 : (C_B * C_g) * Real.exp (-(114 / 100) * D.χ * (j : ℝ)) =
        ((C_B * C_g) * Real.exp (-(13 / 100) * D.χ * (j : ℝ))) *
        Real.exp ((-D.χ - D.eps) * (j : ℝ)) := by
      rw [show -(114 / 100) * D.χ * (j : ℝ) =
        -(13 / 100) * D.χ * (j : ℝ) + (-D.χ - D.eps) * (j : ℝ) by
        dsimp [RegularOrbitData.eps]; ring, Real.exp_add]; ring
    have h3 : ((1 / 8) * c_B * D.K₀⁻¹) * Real.exp ((-D.χ - D.eps) * (j : ℝ)) ≤
        (1 / 8) * norm2 (matApp B (D.Y_seq j)) := by
      calc ((1 / 8) * c_B * D.K₀⁻¹) * Real.exp ((-D.χ - D.eps) * (j : ℝ))
          = (1 / 8) * (c_B * (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (j : ℝ)))) := by ring
        _ ≤ (1 / 8) * (c_B * norm2 (D.Y_seq j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D.Y_seq_ge j) hcB_pos.le) (by norm_num)
        _ ≤ (1 / 8) * norm2 (matApp B (D.Y_seq j)) :=
            mul_le_mul_of_nonneg_left (hB_lo (D.Y_seq j)) (by norm_num)
    exact h1.trans (h2 ▸ (mul_le_mul_of_nonneg_right (hN_c j (le_trans (le_max_right _ _) hj)).le
      (Real.exp_nonneg _)).trans h3)
  have hQ_lo := norm_quad_ge_of_close herr_u
  have hBy_lo : c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ)) ≤
      norm2 (matApp B (D.Y_seq j)) := by
    have hexp : (-D.χ - D.eps) * (j : ℝ) = -(101 / 100) * D.χ * (j : ℝ) := by
      dsimp [RegularOrbitData.eps]; ring
    calc c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ))
        = c_B * (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (j : ℝ))) := by rw [hexp]; ring
      _ ≤ c_B * norm2 (D.Y_seq j) := mul_le_mul_of_nonneg_left (D.Y_seq_ge j) hcB_pos.le
      _ ≤ norm2 (matApp B (D.Y_seq j)) := hB_lo _
  have hQ_pos_lo : (1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) *
      Real.exp (-(202 / 100) * D.χ * (j : ℝ)) ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ := by
    have hsq : (c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ))) ^ 2 ≤
        normSq2 (matApp B (D.Y_seq j)) := by
      rw [← sq_norm2, sq, sq]; exact mul_self_le_mul_self (by have := D.one_le_K₀; positivity) hBy_lo
    have hexp2 : (c_B * D.K₀⁻¹ * Real.exp (-(101 / 100) * D.χ * (j : ℝ))) ^ 2 =
        (c_B ^ 2 * D.K₀⁻¹ ^ 2) * Real.exp (-(202 / 100) * D.χ * (j : ℝ)) := by
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; congr 1; push_cast; ring_nf
    rw [hexp2] at hsq
    change (1 / 4) * normSq2 (matApp B (D.Y_seq j)) ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ at hQ_lo
    linarith
  have hden_pos : 0 < (1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) *
      Real.exp (-(202 / 100) * D.χ * (j : ℝ)) := by
    have := D.one_le_K₀; positivity
  refine ⟨fun h0 => by rw [h0, norm_zero] at hQ_pos_lo; linarith, ?_⟩
  have hu_hi : ‖uComplex B (D.Γ_C (j : ℤ)) w‖ ≤ 2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
    have htoC_tight : ‖toC2 (matApp B (D.Y_seq j))‖ ≤
        C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
      rw [toC2_matApp]
      have hexp : (-D.χ + D.eps) * (j : ℝ) = -(99 / 100) * D.χ * (j : ℝ) := by
        dsimp [RegularOrbitData.eps]; ring
      exact (hB_hi _).trans ((mul_le_mul_of_nonneg_left
        ((norm_toC2_le_eucNorm2 _).trans (D.Y_seq_le j)) hCB_pos.le).trans_eq (by rw [hexp]; ring))
    have hBy_hi : norm2 (matApp B (D.Y_seq j)) ≤ 2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
      calc norm2 (matApp B (D.Y_seq j))
          ≤ 2 * ‖toC2 (matApp B (D.Y_seq j))‖ := eucNorm2_le_two_mul_norm_toC2 _
        _ ≤ 2 * (C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left htoC_tight (by norm_num)
        _ = _ := by ring
    have htri : ‖uComplex B (D.Γ_C (j : ℤ)) w‖ ≤
        ‖uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B (D.Y_seq j))‖ + ‖toC2 (matApp B (D.Y_seq j))‖ := by
      simpa using norm_add_le (uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B (D.Y_seq j)))
        (toC2 (matApp B (D.Y_seq j)))
    have : 0 ≤ C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ)) := by
      have := D.one_le_K₀; positivity
    linarith
  have hpair_bd : ‖((uComplex B (D.Γ_C (j : ℤ)) w).2 / qComplex B (D.Γ_C (j : ℤ)) w,
      -(uComplex B (D.Γ_C (j : ℤ)) w).1 / qComplex B (D.Γ_C (j : ℤ)) w)‖ ≤
      ‖uComplex B (D.Γ_C (j : ℤ)) w‖ / ‖qComplex B (D.Γ_C (j : ℤ)) w‖ := by
    rw [Prod.norm_def]
    exact max_le (by rw [norm_div]; exact div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      (by rw [norm_div, norm_neg]; exact div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  calc ‖compComplex B (D.Γ_C (j : ℤ)) w‖
      ≤ C_B * (‖uComplex B (D.Γ_C (j : ℤ)) w‖ / ‖qComplex B (D.Γ_C (j : ℤ)) w‖) :=
        (hBinv_hi _).trans (mul_le_mul_of_nonneg_left hpair_bd hCB_pos.le)
    _ ≤ C_B * ((2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ))) /
          ((1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) * Real.exp (-(202 / 100) * D.χ * (j : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by have := D.one_le_K₀; positivity) hu_hi hden_pos hQ_pos_lo) hCB_pos.le
    _ = ((8 * C_B ^ 2 * D.K₀) / (c_B ^ 2 * D.K₀⁻¹ ^ 2)) *
          Real.exp ((103 / 100) * D.χ * (j : ℝ)) := by
        have hexp : Real.exp (-(99 / 100) * D.χ * (j : ℝ)) /
            Real.exp (-(202 / 100) * D.χ * (j : ℝ)) = Real.exp ((103 / 100) * D.χ * (j : ℝ)) := by
          rw [← Real.exp_sub]; congr 1; ring
        have : C_B * ((2 * C_B * D.K₀ * Real.exp (-(99 / 100) * D.χ * (j : ℝ))) /
            ((1 / 4) * (c_B ^ 2 * D.K₀⁻¹ ^ 2) * Real.exp (-(202 / 100) * D.χ * (j : ℝ)))) =
            ((8 * C_B ^ 2 * D.K₀) / (c_B ^ 2 * D.K₀⁻¹ ^ 2)) *
              (Real.exp (-(99 / 100) * D.χ * (j : ℝ)) / Real.exp (-(202 / 100) * D.χ * (j : ℝ))) := by
          have hc0 : c_B ≠ 0 := hcB_pos.ne'
          have hK0 : D.K₀⁻¹ ≠ 0 := inv_ne_zero (by linarith [D.one_le_K₀])
          have he0 : Real.exp (-(202 / 100) * D.χ * (j : ℝ)) ≠ 0 := Real.exp_ne_zero _
          field_simp [hc0, hK0, he0]; ring
        rw [this, hexp]

/-! ## 3. Frame independence of canonical profiles modulo degree-`≤ 4` polynomials -/

private lemma det2C_norm_le (u v : ℂ × ℂ) : ‖det2C u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  dsimp [det2C]
  calc ‖u.1 * v.2 - u.2 * v.1‖
      ≤ ‖u.1 * v.2‖ + ‖u.2 * v.1‖ := norm_sub_le _ _
    _ = ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ :=
        add_le_add (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by ring

/-- **Main Frame-Independence Theorem**: Changing the invertible frame matrix `B` to any `B'`
with `B'.det = B.det ≠ 0` changes the canonical profile
`t ↦ B.det * det2 (curveCompSeq B C 0 t) E_t + curveShearSeries B C t`
by a polynomial `P` of degree `≤ 4` independent of `t` and `E_t`. -/
theorem canonicalProfile_frame_indep_mod_deg4 {A : ℝ} {d : SineSchedule}
    {B B' : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0) (hdet : B'.det = B.det)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    (C' : CanonicalStableCurve A d z.1.val z_lift E Y B'.det) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ (t : ℝ) (E_t : ℝ × ℝ), B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
        (B'.det * det2 (curveCompSeq B' C' 0 t) E_t + curveShearSeries B' C' t) =
          (B.det * det2 (curveCompSeq B C 0 t) E_t + curveShearSeries B C t) + P.eval t := by
  have hB' : B'.det ≠ 0 := by rwa [hdet]
  have hbr' : B'.det * det2 E Y = 1 := by rwa [hdet]
  let D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA hB hz hreg hbr
  have hC_eq : ∀ (j : ℤ) (s : ℝ), C.Γ j s = D.Γ j s :=
    canonicalCurve_unique hA hB hz hreg hbr C (mkCanonicalCurve hA hB hz hreg hbr)
  let C'_cast : CanonicalStableCurve A d z.1.val z_lift E Y B.det :=
    { Γ := C'.Γ, analytic := C'.analytic, base := C'.base, vel0 := C'.vel0,
      transport := C'.transport, decay := C'.decay,
      normalization := fun s => by simpa [hdet] using C'.normalization s }
  have hC'C : ∀ (j : ℤ) (s : ℝ), C'.Γ j s = C.Γ j s := fun j s =>
    (canonicalCurve_unique hA hB hz hreg hbr C'_cast C j s)
  have hC'_eq : ∀ (j : ℤ) (s : ℝ), C'.Γ j s = D.Γ j s := fun j s => (hC'C j s).trans (hC_eq j s)
  have hvel_D : ∀ (j : ℤ) (s : ℝ), deriv (D.Γ j) s ≠ 0 := deriv_Γ_all_ne_zero D
  have hvel_C : ∀ (j : ℤ) (s : ℝ), deriv (C.Γ j) s ≠ 0 := fun j s => by
    rw [show C.Γ j = D.Γ j from funext (hC_eq j)]; exact hvel_D j s
  -- Define `g j t := B.det * det2 (curveCompSeq B C j t) (curveCompSeq B' C' j t)`
  -- and its complexification `g_C j w := B.det * det2C (compComplex B (D.Γ_C j) w) (compComplex B' (D.Γ_C j) w)`
  let g : ℕ → ℝ → ℝ := fun j t =>
    B.det * det2 (curveCompSeq B C (j : ℤ) t) (curveCompSeq B' C' (j : ℤ) t)
  let g_C : ℕ → ℂ → ℂ := fun j w =>
    (B.det : ℂ) * det2C (compComplex B (D.Γ_C (j : ℤ)) w) (compComplex B' (D.Γ_C (j : ℤ)) w)
  have hcomp_real : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (j : ℤ) (s : ℝ)
      (CM : CanonicalStableCurve A d z.1.val z_lift E Y M.det)
      (_ : ∀ (k : ℤ) (u : ℝ), CM.Γ k u = D.Γ k u),
      compComplex M (D.Γ_C j) (s : ℂ) = toC2 (curveCompSeq M CM j s) := by
    intro M j s CM hCM
    have hu : uComplex M (D.Γ_C j) (s : ℂ) = toC2 (matApp M (deriv (CM.Γ j) s)) := by
      dsimp [uComplex]
      rw [show CM.Γ j = D.Γ j from funext (hCM j), ← D.toC2_deriv_Γ j s, ← toC2_matApp]
    have hQ : qComplex M (D.Γ_C j) (s : ℂ) = (normSq2 (matApp M (deriv (CM.Γ j) s)) : ℂ) := by
      dsimp [qComplex]; rw [hu]; simp [toC2, normSq2]
    change matAppC M⁻¹ ((uComplex M (D.Γ_C j) (s : ℂ)).2 / qComplex M (D.Γ_C j) (s : ℂ),
      -(uComplex M (D.Γ_C j) (s : ℂ)).1 / qComplex M (D.Γ_C j) (s : ℂ)) =
      toC2 (curveCompSeq M CM j s)
    rw [hu, hQ]; dsimp [curveCompSeq, frameComp, eucComp]
    apply Prod.ext <;> simp [matAppC, matApp, toC2]
  have hg_real : ∀ (j : ℕ) (s : ℝ), g_C j (s : ℂ) = (g j s : ℂ) := fun j s => by
    dsimp [g_C, g]
    rw [hcomp_real B (j : ℤ) s C hC_eq, hcomp_real B' (j : ℤ) s C' hC'_eq]
    apply Complex.ext <;> simp [det2C, det2, toC2]
  have hQ_ne0 : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), M.det ≠ 0 → ∀ (j : ℤ),
      qComplex M (D.Γ_C j) 0 ≠ 0 := fun M hM j => by
    have hu : uComplex M (D.Γ_C j) 0 = toC2 (matApp M (deriv (D.Γ j) 0)) := by
      dsimp [uComplex]; rw [← Complex.ofReal_zero, ← D.toC2_deriv_Γ j 0, ← toC2_matApp]
    have hQ : qComplex M (D.Γ_C j) 0 = (normSq2 (matApp M (deriv (D.Γ j) 0)) : ℂ) := by
      dsimp [qComplex]; rw [hu]; simp [toC2, normSq2]
    rw [hQ, Complex.ofReal_ne_zero]
    refine (normSq2_pos_of_ne_zero fun h0 => hvel_D j 0 ?_).ne'
    rw [← matApp_inv_matApp hM (deriv (D.Γ j) 0), h0]; simp [matApp]
  have hdiff_comp : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (j : ℤ) {S : Set ℂ},
      (∀ w ∈ S, qComplex M (D.Γ_C j) w ≠ 0) → DifferentiableOn ℂ (compComplex M (D.Γ_C j)) S := by
    intro M j S hQ
    have hdΓ : Differentiable ℂ (deriv (D.Γ_C j)) :=
      differentiableOn_univ.mp ((D.differentiable_Γ_C j).differentiableOn.deriv isOpen_univ)
    have hu : Differentiable ℂ (uComplex M (D.Γ_C j)) := (matAppCLM M).differentiable.comp hdΓ
    have h1 : DifferentiableOn ℂ (fun w => (uComplex M (D.Γ_C j) w).1) S :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hu).differentiableOn
    have h2 : DifferentiableOn ℂ (fun w => (uComplex M (D.Γ_C j) w).2) S :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hu).differentiableOn
    have hQd : DifferentiableOn ℂ (qComplex M (D.Γ_C j)) S := (h1.pow 2).add (h2.pow 2)
    exact (matAppCLM M⁻¹).differentiable.comp_differentiableOn
      ((h2.div hQd hQ).prodMk (h1.neg.div hQd hQ))
  have hdiff_gC : ∀ (j : ℕ) {S : Set ℂ},
      (∀ w ∈ S, qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 ∧ qComplex B' (D.Γ_C (j : ℤ)) w ≠ 0) →
      DifferentiableOn ℂ (g_C j) S := fun j S hQ => by
    have hc1 := hdiff_comp B (j : ℤ) fun w hw => (hQ w hw).1
    have hc2 := hdiff_comp B' (j : ℤ) fun w hw => (hQ w hw).2
    have hf1 := (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hc1
    have hs1 := (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hc1
    have hf2 := (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hc2
    have hs2 := (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hc2
    exact ((hf1.mul hs2).sub (hs1.mul hf2)).const_mul (B.det : ℂ)
  -- Helper: any real function with a complex holomorphic extension on a small ball around 0 has `tay4C = (tay4 : ℂ)`
  have hg_tay4 : ∀ (j : ℕ) (t : ℝ), tay4C (g_C j) (t : ℂ) = (tay4 (g j) t : ℂ) := by
    intro j t
    have hcontQ : Continuous (qComplex B (D.Γ_C (j : ℤ))) := by
      have hdΓ := differentiableOn_univ.mp ((D.differentiable_Γ_C (j : ℤ)).differentiableOn.deriv isOpen_univ)
      have hu := (matAppCLM B).differentiable.comp hdΓ
      exact (((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hu).pow 2).add
        (((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hu).pow 2) |>.continuous
    have hcontQ' : Continuous (qComplex B' (D.Γ_C (j : ℤ))) := by
      have hdΓ := differentiableOn_univ.mp ((D.differentiable_Γ_C (j : ℤ)).differentiableOn.deriv isOpen_univ)
      have hu := (matAppCLM B').differentiable.comp hdΓ
      exact (((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hu).pow 2).add
        (((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hu).pow 2) |>.continuous
    have hopen : IsOpen { ζ : ℂ | qComplex B (D.Γ_C (j : ℤ)) ζ ≠ 0 ∧ qComplex B' (D.Γ_C (j : ℤ)) ζ ≠ 0 } :=
      (isOpen_compl_singleton.preimage hcontQ).inter (isOpen_compl_singleton.preimage hcontQ')
    obtain ⟨δ_j, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hQ_ne0 B hB _, hQ_ne0 B' hB' _⟩
    have hiter := iteratedDeriv_real_of_holo (f := g j) hδ_pos (hdiff_gC j hball)
      (fun s _ => by rw [hg_real]; simp) (fun s _ => by rw [hg_real]; simp)
    have h0_in : (0 : ℝ) ∈ Ioo ((0 : ℝ) - δ_j) (0 + δ_j) := ⟨by linarith, by linarith⟩
    dsimp [tay4C, tay4]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkeq : iteratedDeriv k (g_C j) 0 = ((iteratedDeriv k (g j) 0 : ℝ) : ℂ) := by
      rw [(hiter k).2.2 0 h0_in]
      exact Complex.ext (by simp) (by simpa using (hiter k).2.1 0 h0_in)
    rw [hkeq]
  -- Linearity of `tay4` on `curveShearStep B' C' i - curveShearStep B C i = g i - g (i + 1)`
  have htay4_step : ∀ (i : ℕ) (t : ℝ),
      tay4 (curveShearStep B' C' i) t - tay4 (curveShearStep B C i) t =
        tay4 (g i) t - tay4 (g (i + 1)) t := by
    intro i t
    have hcontQ : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (j : ℤ), Continuous (qComplex M (D.Γ_C j)) := fun M j => by
      have hdΓ := differentiableOn_univ.mp ((D.differentiable_Γ_C j).differentiableOn.deriv isOpen_univ)
      have hu := (matAppCLM M).differentiable.comp hdΓ
      exact (((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hu).pow 2).add
        (((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hu).pow 2) |>.continuous
    have hopen : IsOpen { ζ : ℂ |
        qComplex B (D.Γ_C (i : ℤ)) ζ ≠ 0 ∧ qComplex B (D.Γ_C ((i : ℤ) + 1)) ζ ≠ 0 ∧
        qComplex B' (D.Γ_C (i : ℤ)) ζ ≠ 0 ∧ qComplex B' (D.Γ_C ((i : ℤ) + 1)) ζ ≠ 0 } :=
      (isOpen_compl_singleton.preimage (hcontQ B _)).inter <|
        (isOpen_compl_singleton.preimage (hcontQ B _)).inter <|
        (isOpen_compl_singleton.preimage (hcontQ B' _)).inter
          (isOpen_compl_singleton.preimage (hcontQ B' _))
    obtain ⟨δ_i, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0
      ⟨hQ_ne0 B hB _, hQ_ne0 B hB _, hQ_ne0 B' hB' _, hQ_ne0 B' hB' _⟩
    have hhol_g0 : DifferentiableOn ℂ (g_C i) (ball (0 : ℂ) δ_i) :=
      hdiff_gC i fun w hw => ⟨(hball hw).1, (hball hw).2.2.1⟩
    have hhol_g1 : DifferentiableOn ℂ (g_C (i + 1)) (ball (0 : ℂ) δ_i) :=
      hdiff_gC (i + 1) fun w hw => by
        have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
        rw [hcast]; exact ⟨(hball hw).2.1, (hball hw).2.2.2⟩
    have hhol_U : DifferentiableOn ℂ (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ))
        (D.Γ_C ((i : ℤ) + 1))) (ball (0 : ℂ) δ_i) :=
      (shearStepComplex_holo B D.K_seq (i : ℤ) (D.differentiable_Γ_C _) (D.differentiable_Γ_C _)
        (fun w hw => (hball hw).1) (fun w hw => (hball hw).2.1)).2.2
    have hhol_U' : DifferentiableOn ℂ (shearStepComplex B' D.K_seq (i : ℤ) (D.Γ_C (i : ℤ))
        (D.Γ_C ((i : ℤ) + 1))) (ball (0 : ℂ) δ_i) :=
      (shearStepComplex_holo B' D.K_seq (i : ℤ) (D.differentiable_Γ_C _) (D.differentiable_Γ_C _)
        (fun w hw => (hball hw).2.2.1) (fun w hw => (hball hw).2.2.2)).2.2
    have hreal_U := (shearStepComplex_real_and_tay4 hA hB hz hreg hbr C).2 i
    have hreal_U' := (shearStepComplex_real_and_tay4 hA hB' hz hreg hbr' C').2 i
    have hD'_eq : SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA hB' hz hreg hbr' = D := by
      dsimp [SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData, D]; congr 1
    rw [hD'_eq] at hreal_U'
    have hfun_eq : (fun s : ℝ => curveShearStep B' C' i s - curveShearStep B C i s) =
        (fun s : ℝ => g i s - g (i + 1) s) := by
      funext s; exact curveShearStep_frame_sub hB hdet C C' hC'C hvel_C i s
    have hiter_lhs := iteratedDeriv_real_of_holo
      (f := fun s => curveShearStep B' C' i s - curveShearStep B C i s)
      hδ_pos (hhol_U'.sub hhol_U)
      (fun s _ => by dsimp only [Pi.sub_apply]; rw [(hreal_U' s).1, (hreal_U s).1]; simp)
      (fun s _ => by dsimp only [Pi.sub_apply]; rw [(hreal_U' s).1, (hreal_U s).1]; simp)
    have hiter_rhs := iteratedDeriv_real_of_holo
      (f := fun s => g i s - g (i + 1) s)
      hδ_pos (hhol_g0.sub hhol_g1)
      (fun s _ => by dsimp only [Pi.sub_apply]; rw [hg_real, hg_real]; simp)
      (fun s _ => by dsimp only [Pi.sub_apply]; rw [hg_real, hg_real]; simp)
    have h0_in : (0 : ℝ) ∈ Ioo ((0 : ℝ) - δ_i) (0 + δ_i) := ⟨by linarith, by linarith⟩
    have hsub_tay_U := tay4C_sub_on_ball hδ_pos hhol_U' hhol_U (t : ℂ)
    have hsub_tay_g := tay4C_sub_on_ball hδ_pos hhol_g0 hhol_g1 (t : ℂ)
    have hCeq_tay : ((tay4 (curveShearStep B' C' i) t - tay4 (curveShearStep B C i) t : ℝ) : ℂ) =
        ((tay4 (g i) t - tay4 (g (i + 1)) t : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub, ← (hreal_U' t).2, ← (hreal_U t).2,
        ← hg_tay4 i t, ← hg_tay4 (i + 1) t, ← hsub_tay_U, ← hsub_tay_g]
      dsimp [tay4C]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : iteratedDeriv k (fun w => shearStepComplex B' D.K_seq (i : ℤ) (D.Γ_C (i : ℤ))
          (D.Γ_C ((i : ℤ) + 1)) w - shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ))
          (D.Γ_C ((i : ℤ) + 1)) w) 0 =
          ((iteratedDeriv k (fun s => curveShearStep B' C' i s - curveShearStep B C i s) 0 : ℝ) : ℂ) := by
        change iteratedDeriv k (shearStepComplex B' D.K_seq (i : ℤ) (D.Γ_C (i : ℤ))
          (D.Γ_C ((i : ℤ) + 1)) - shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ))
          (D.Γ_C ((i : ℤ) + 1))) 0 = _
        rw [(hiter_lhs k).2.2 0 h0_in]
        exact Complex.ext (by simp) (by simpa using (hiter_lhs k).2.1 0 h0_in)
      have h2 : iteratedDeriv k (fun w => g_C i w - g_C (i + 1) w) 0 =
          ((iteratedDeriv k (fun s => g i s - g (i + 1) s) 0 : ℝ) : ℂ) := by
        change iteratedDeriv k (g_C i - g_C (i + 1)) 0 = _
        rw [(hiter_rhs k).2.2 0 h0_in]
        exact Complex.ext (by simp) (by simpa using (hiter_rhs k).2.1 0 h0_in)
      rw [h1, h2, hfun_eq]
    exact Complex.ofReal_injective hCeq_tay
  -- Tail decay `g N t - tay4 (g N) t → 0` as `N → ∞`
  obtain ⟨N₁, C₁, hC₁, hbd₁⟩ := compComplex_growing_disk_bound D hB
  obtain ⟨N₂, C₂, hC₂, hbd₂⟩ := compComplex_growing_disk_bound D hB'
  have htail_zero : ∀ t : ℝ, Tendsto (fun N : ℕ => g N t - tay4 (g N) t) atTop (𝓝 0) := by
    intro t
    have hR_tend : Tendsto (fun N : ℕ => Real.exp ((80 / 100) * D.χ * (N : ℝ))) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ => ((80 / 100) * D.χ) * (N : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by linarith [D.χ_pos]) tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atTop.comp h1
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hR_tend.eventually_gt_atTop (2 * |t| + 1))
    set M₀ := 5000 * (|B.det| * (2 * C₁ * C₂)) * |t| ^ 5
    have hmaj : Tendsto (fun N : ℕ => M₀ * Real.exp (-(194 / 100) * D.χ * (N : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_nat (c := (194 / 100) * D.χ)
        (by linarith [D.χ_pos])).const_mul M₀
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Filter.eventually_ge_atTop (max (max N₁ N₂) N₃)] with N hN
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
    have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) hN
    set R_N := Real.exp ((80 / 100) * D.χ * (N : ℝ))
    have hRN_pos : 0 < R_N := Real.exp_pos _
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (R_N / 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have h3 := hN₃ N hN3; dsimp [R_N]; linarith
    have hhol_N : DifferentiableOn ℂ (g_C N) (ball (0 : ℂ) R_N) :=
      hdiff_gC N fun w hw => ⟨(hbd₁ N hN1 w hw).1, (hbd₂ N hN2 w hw).1⟩
    set M_N := (|B.det| * (2 * C₁ * C₂)) * Real.exp ((206 / 100) * D.χ * (N : ℝ))
    have hMN_nn : 0 ≤ M_N := by positivity
    have hbd_N : ∀ w ∈ ball (0 : ℂ) R_N, ‖g_C N w‖ ≤ M_N := fun w hw => by
      dsimp [g_C, M_N]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((det2C_norm_le _ _).trans ?_) (abs_nonneg _)
      calc 2 * ‖compComplex B (D.Γ_C (N : ℤ)) w‖ * ‖compComplex B' (D.Γ_C (N : ℤ)) w‖
          ≤ 2 * (C₁ * Real.exp ((103 / 100) * D.χ * (N : ℝ))) *
              (C₂ * Real.exp ((103 / 100) * D.χ * (N : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hbd₁ N hN1 w hw).2 (by norm_num))
              (hbd₂ N hN2 w hw).2 (norm_nonneg _) (by positivity)
        _ = (2 * C₁ * C₂) * Real.exp ((206 / 100) * D.χ * (N : ℝ)) := by
            have : Real.exp ((103 / 100) * D.χ * (N : ℝ)) * Real.exp ((103 / 100) * D.χ * (N : ℝ)) =
                Real.exp ((206 / 100) * D.χ * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            rw [← this]; ring
    have hrem := norm_sub_tay4C_le hRN_pos hMN_nn hhol_N hbd_N ht_ball
    rw [hg_real N t, hg_tay4 N t, ← Complex.ofReal_sub, Complex.norm_real] at hrem
    refine hrem.trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, div_pow]
    have hRN5 : R_N ^ 5 = Real.exp ((400 / 100) * D.χ * (N : ℝ)) := by
      dsimp [R_N]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hRN5]
    have hexp_sub : Real.exp ((206 / 100) * D.χ * (N : ℝ)) / Real.exp ((400 / 100) * D.χ * (N : ℝ)) =
        Real.exp (-(194 / 100) * D.χ * (N : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    dsimp [M_N, M₀]
    rw [← hexp_sub]; ring
  -- Construct `P := -tay4Poly (g 0)` of degree `≤ 4`
  let P : Polynomial ℝ := -∑ k ∈ Finset.range 5,
    Polynomial.C (iteratedDeriv k (g 0) 0 / (Nat.factorial k : ℝ)) * Polynomial.X ^ k
  have hP_deg : P.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hP_eval : ∀ t : ℝ, P.eval t = -tay4 (g 0) t := fun t => by
    simp [P, tay4, Polynomial.eval_finsetSum]
  refine ⟨P, hP_deg, fun t E_t hbr_t => ?_⟩
  have hsum_B := ((curveShearSeries_summable_and_analytic hA hB hz hreg hbr C).1 t).2
  have hsum_B' := ((curveShearSeries_summable_and_analytic hA hB' hz hreg hbr' C').1 t).2
  have hseries_sub : curveShearSeries B' C' t - curveShearSeries B C t = g 0 t - tay4 (g 0) t := by
    dsimp [curveShearSeries]
    rw [← Summable.tsum_sub hsum_B' hsum_B]
    have hhas := (hsum_B'.sub hsum_B).hasSum.tendsto_sum_nat
    have htele : ∀ N : ℕ, ∑ i ∈ Finset.range N,
        ((curveShearStep B' C' i t - tay4 (curveShearStep B' C' i) t) -
         (curveShearStep B C i t - tay4 (curveShearStep B C i) t)) =
        (g 0 t - tay4 (g 0) t) - (g N t - tay4 (g N) t) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : curveShearStep B' C' N t - curveShearStep B C N t = g N t - g (N + 1) t := by
          simpa [g] using curveShearStep_frame_sub hB hdet C C' hC'C hvel_C N t
        have h2 := htay4_step N t
        linarith
    have hlim2 : Tendsto (fun N : ℕ => (g 0 t - tay4 (g 0) t) - (g N t - tay4 (g N) t))
        atTop (𝓝 (g 0 t - tay4 (g 0) t)) := by
      simpa using tendsto_const_nhds.sub (htail_zero t)
    simp_rw [htele] at hhas
    exact tendsto_nhds_unique hhas hlim2
  have hc0_sub : B'.det * det2 (curveCompSeq B' C' 0 t) E_t -
      B.det * det2 (curveCompSeq B C 0 t) E_t = -g 0 t := by
    have hD0' : curveCompSeq B' C' 0 t =
        curveCompSeq B C 0 t + g 0 t • deriv (C.Γ 0) t := by
      have h1 : curveCompSeq B' C' 0 t = frameComp B' (deriv (C.Γ 0) t) := by
        dsimp [curveCompSeq]; rw [show C'.Γ 0 = C.Γ 0 from funext (hC'C 0)]
      have h2 : curveCompSeq B C 0 t = frameComp B (deriv (C.Γ 0) t) := rfl
      rw [h1, frameComp_sub_eq_smul hB hdet (hvel_C 0 t), ← h2, ← h1]
      rfl
    rw [hD0', hdet]
    have hdet_YE : det2 (deriv (C.Γ 0) t) E_t = -det2 E_t (deriv (C.Γ 0) t) := by
      dsimp [det2]; ring
    have hexp : det2 (curveCompSeq B C 0 t + g 0 t • deriv (C.Γ 0) t) E_t =
        det2 (curveCompSeq B C 0 t) E_t + g 0 t * det2 (deriv (C.Γ 0) t) E_t := by
      dsimp [det2]; ring
    rw [hexp, hdet_YE]
    calc B.det * (det2 (curveCompSeq B C 0 t) E_t + g 0 t * -det2 E_t (deriv (C.Γ 0) t)) -
          B.det * det2 (curveCompSeq B C 0 t) E_t
        = -(g 0 t) * (B.det * det2 E_t (deriv (C.Γ 0) t)) := by ring
      _ = -g 0 t := by rw [hbr_t, mul_one]
  rw [hP_eval]; linarith

end SmallParameterStandardMap.R27.Step8
