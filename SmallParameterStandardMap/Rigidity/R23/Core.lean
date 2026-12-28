module

public import SmallParameterStandardMap.Rigidity.R23.PastCharts

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! #### Backward determinant telescoping, `L_past`, and signed secant convergence (`R23` Part 3) -/

/-- Exact backward telescoping identity for two expanding vectors `e_x, e_x'`:
`det2 e_x e_x' = ∑' l : ℕ, det2 (e_past l) ((A' c_l cos q'_{-l-1} - A c_l cos q_{-l-1}) * (e'_past (l+1)).1, 0)`. -/
lemma past_det2_telescope {d : SineSchedule} {i₀ : ℤ}
    {A A' : ℝ} {z_x z_x' e_x e_x' : ℝ × ℝ} {K_p K_p' χ_p χ_p' : ℝ}
    (hKp : 0 ≤ K_p) (hKp' : 0 ≤ K_p') (hχp : 0 < χ_p) (hχp' : 0 < χ_p')
    (he : ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ z_x e_x l) ≤
      K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)))
    (he' : ∀ l : ℕ, norm2 (scheduleVecPast A' d i₀ z_x' e_x' l) ≤
      K_p' * Real.exp (-(999 / 1000) * χ_p' * (l : ℝ))) :
    let term : ℕ → ℝ := fun l =>
      let j : ℤ := -((l + 1 : ℕ) : ℤ)
      let zj := scheduleTwoSidedOrb A d i₀ z_x j
      let zj' := scheduleTwoSidedOrb A' d i₀ z_x' j
      let c_l := d.entry (i₀ + j).natAbs
      let δm := (A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
        (scheduleVecPast A' d i₀ z_x' e_x' (l + 1)).1
      det2 (scheduleVecPast A d i₀ z_x e_x l) (δm, 0)
    Summable term ∧ det2 e_x e_x' = ∑' l : ℕ, term l := by
  intro term
  let e_s := scheduleVecPast A d i₀ z_x e_x
  let e_s' := scheduleVecPast A' d i₀ z_x' e_x'
  have hstep : ∀ l : ℕ, det2 (e_s l) (e_s' l) - det2 (e_s (l + 1)) (e_s' (l + 1)) = term l := by
    intro l
    set j : ℤ := -((l + 1 : ℕ) : ℤ)
    set M := scheduleLiftDeriv A d (i₀ + j) (scheduleTwoSidedOrb A d i₀ z_x j)
    set M' := scheduleLiftDeriv A' d (i₀ + j) (scheduleTwoSidedOrb A' d i₀ z_x' j)
    have hM_det : M.det = 1 := det_scheduleLiftDeriv A d (i₀ + j) _
    have hM'_det : M'.det = 1 := det_scheduleLiftDeriv A' d (i₀ + j) _
    have he_fwd : matApp M (e_s (l + 1)) = e_s l := by
      change matApp M (matApp M⁻¹ (e_s l)) = e_s l
      rw [← matApp_mul, Matrix.mul_nonsing_inv M (by rw [hM_det]; exact isUnit_one), matApp_one]
    have he'_fwd : matApp M' (e_s' (l + 1)) = e_s' l := by
      change matApp M' (matApp M'⁻¹ (e_s' l)) = e_s' l
      rw [← matApp_mul, Matrix.mul_nonsing_inv M' (by rw [hM'_det]; exact isUnit_one), matApp_one]
    have hdet_pres : det2 (e_s (l + 1)) (e_s' (l + 1)) = det2 (e_s l) (matApp M (e_s' (l + 1))) := by
      rw [← he_fwd, det2_matApp, hM_det, one_mul]
    rw [hdet_pres, ← he'_fwd]
    dsimp [term, M, M', scheduleLiftDeriv, matApp, det2, j]
    ring
  have htel : ∀ N : ℕ, det2 e_x e_x' - det2 (e_s N) (e_s' N) = ∑ l ∈ Finset.range N, term l := by
    intro N
    induction N with
    | zero => simp [e_s, e_s', scheduleVecPast]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← hstep N]; ring
  have hrem_zero : Tendsto (fun N : ℕ => det2 (e_s N) (e_s' N)) atTop (𝓝 0) := by
    have hbd : ∀ N : ℕ, ‖det2 (e_s N) (e_s' N)‖ ≤
        (2 * K_p * K_p') * Real.exp (-((999 / 1000) * χ_p) * (N : ℝ)) := fun N => by
      rw [Real.norm_eq_abs]
      have he1 : norm2 (e_s' N) ≤ K_p' := by
        have : Real.exp (-(999 / 1000) * χ_p' * (N : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) N; nlinarith)
        exact (he' N).trans (mul_le_of_le_one_right hKp' this)
      calc |det2 (e_s N) (e_s' N)|
          ≤ 2 * norm2 (e_s N) * norm2 (e_s' N) := abs_det2R_le _ _
        _ ≤ 2 * (K_p * Real.exp (-(999 / 1000) * χ_p * (N : ℝ))) * K_p' :=
            mul_le_mul (mul_le_mul_of_nonneg_left (he N) (by norm_num)) he1
              (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hlim0 : Tendsto (fun N : ℕ =>
        (2 * K_p * K_p') * Real.exp (-((999 / 1000) * χ_p) * (N : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_exp_neg_mul_nat (c := (999 / 1000) * χ_p) (by linarith)).const_mul
        (2 * K_p * K_p')
      simpa [mul_zero] using h1
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbd hlim0)
  have hhas : HasSum term (det2 e_x e_x') := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simpa [htel] using (tendsto_const_nhds (x := det2 e_x e_x')).sub hrem_zero
    · obtain ⟨d_max, hd1, hd_bd⟩ := entry_bound d
      let B_t := 2 * K_p * K_p' * ((|A'| + |A|) * d_max)
      have hrat : Real.exp (-(999 / 1000) * χ_p) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
        ((summable_geometric_of_lt_one (Real.exp_nonneg _) hrat).mul_left B_t)
      rw [Real.norm_eq_abs]
      dsimp only [term]
      set j : ℤ := -((l + 1 : ℕ) : ℤ)
      set zj := scheduleTwoSidedOrb A d i₀ z_x j
      set zj' := scheduleTwoSidedOrb A' d i₀ z_x' j
      set c_l := d.entry (i₀ + j).natAbs
      have he1' : |(e_s' (l + 1)).1| ≤ K_p' := by
        have h1 : |(e_s' (l + 1)).1| ≤ norm2 (e_s' (l + 1)) := by
          rw [norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (e_s' (l + 1)).2])
        have h2 : Real.exp (-(999 / 1000) * χ_p' * ((l + 1 : ℕ) : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) (l + 1); nlinarith)
        exact h1.trans ((he' (l + 1)).trans (mul_le_of_le_one_right hKp' h2))
      have hδ_le : norm2 ((A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
            (e_s' (l + 1)).1, (0 : ℝ)) ≤ ((|A'| + |A|) * d_max) * K_p' := by
        simp only [norm2, normSq2, sq, zero_mul, add_zero, Real.sqrt_mul_self_eq_abs, abs_mul]
        have hm_le : |A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1| ≤
            (|A'| + |A|) * d_max := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have h1 : |A'| * |c_l| * |Real.cos zj'.1| ≤ |A'| * d_max * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hd_bd _) (abs_nonneg _))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          have h2 : |A| * |c_l| * |Real.cos zj.1| ≤ |A| * d_max * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hd_bd _) (abs_nonneg _))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          linarith
        exact mul_le_mul hm_le he1' (abs_nonneg _) (by positivity)
      have hex_pow : Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) =
          (Real.exp (-(999 / 1000) * χ_p)) ^ l := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      calc |det2 (e_s l) _|
          ≤ 2 * norm2 (e_s l) * norm2 _ := abs_det2R_le _ _
        _ ≤ 2 * (K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) *
              (((|A'| + |A|) * d_max) * K_p') :=
            mul_le_mul (mul_le_mul_of_nonneg_left (he l) (by norm_num)) hδ_le
              (Real.sqrt_nonneg _) (by positivity)
        _ = B_t * (Real.exp (-(999 / 1000) * χ_p)) ^ l := by rw [← hex_pow]; dsimp [B_t]; ring
  exact ⟨hhas.summable, hhas.tsum_eq.symm⟩

/-- Per-pair `(idx_p, idx_p')` geometric summand prefactor for `past_det2_telescope`. -/
noncomputable def pairPastTermConst (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k idx_p idx_p' : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let a := code.1
    let K_B := binKBOf hB_ana hB_det a
    let A_hi := scaleHi a; let d_max := schedEntryMax d
    let L_a := chartArgLipOf d R hB_ana hB_det (idx + 1)
    let cp := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
    let cp' := (Denumerable.eqv (ℚ × ℕ)).symm idx_p'
    let χ_p := max ((2 : ℝ)⁻¹ * chi0OfChart (idx + 1)) (cp.1 : ℝ)
    let K_p : ℝ := (cp.2 + 1 : ℝ)
    let K_p' : ℝ := (cp'.2 + 1 : ℝ)
    2 * K_p * K_p' * d_max * (1 + A_hi * binCTrig K_B K_p A_hi d_max χ_p * (1 + L_a))

noncomputable def pairPastLipConst (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k idx_p idx_p' : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    let a := code.1
    let χ₀ := chi0OfChart (idx + 1)
    let K_B := binKBOf hB_ana hB_det a
    let L_a := chartArgLipOf d R hB_ana hB_det (idx + 1)
    let cp := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
    let cp' := (Denumerable.eqv (ℚ × ℕ)).symm idx_p'
    let K_p : ℝ := (cp.2 + 1 : ℝ)
    let K_p' : ℝ := (cp'.2 + 1 : ℝ)
    let C_det := pairPastTermConst d R hB_ana hB_det (idx + 1) idx_p idx_p' *
      (1 - Real.exp (-(45 / 100) * χ₀))⁻¹
    let C_e := K_B * K_p * (K_B + 2 * K_p' * L_a + C_det)
    C_e + 4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e

noncomputable def pastLipOf (d : SineSchedule) (R : ℝ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) (k M : ℕ) : ℝ :=
  ∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
    pairPastLipConst d R hB_ana hB_det k i₁ i₂

/-- Termwise geometric bound on `past_det2_telescope` and Lipschitz bound on `(e_x, c_x)`
for two regular arguments in chart `k` with `mCutOf ≤ M`. -/
lemma past_pair_term_and_lip {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {k M : ℕ} {A A' : ℝ} {i₀ : Fin d.period}
    {z_lift z_lift' E E' Y Y' : ℝ × ℝ} {χ χ' : ℝ}
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    (hA : 0 < A) (hA' : 0 < A')
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hbr : (B_fam A).det * det2 E Y = 1) (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (hidx : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k)
    (hidx' : chartIdxOf d R hB_ana hB_det (A', i₀, z_lift', E', Y') = k)
    {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R)
    {e_x e_x' : ℝ × ℝ} {χ_x χ_x' : ℝ}
    (hreg_x : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x)
    (hbr_x : (B_fam A).det * det2 e_x (deriv (C.Γ 0) x) = 1)
    (hreg_x' : IsScheduleRegular A' d (i₀, radianLiftProj (C'.Γ 0 x')) e_x' (deriv (C'.Γ 0) x') χ_x')
    (hbr_x' : (B_fam A').det * det2 e_x' (deriv (C'.Γ 0) x') = 1)
    (hm : mCutOf d R hB_ana hB_det ((A, i₀, z_lift, E, Y), x) ≤ M)
    (hm' : mCutOf d R hB_ana hB_det ((A', i₀, z_lift', E', Y'), x') ≤ M) :
    let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
      iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
    let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
      iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
    let d_arg : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
      norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂) + |x' - x|
    let term : ℕ → ℝ := fun l =>
      let j : ℤ := -((l + 1 : ℕ) : ℤ)
      let zj := scheduleTwoSidedOrb A d i₀.val (C.Γ 0 x) j
      let zj' := scheduleTwoSidedOrb A' d i₀.val (C'.Γ 0 x') j
      let c_l := d.entry (i₀.val + j).natAbs
      let δm := (A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
        (scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)).1
      det2 (scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l) (δm, 0)
    0 < chi0OfChart k ∧
    0 ≤ (∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
      pairPastTermConst d R hB_ana hB_det k i₁ i₂) ∧
    0 ≤ pastLipOf d R hB_ana hB_det k M ∧
    det2 e_x e_x' = ∑' l : ℕ, term l ∧
    (∀ l : ℕ, |term l| ≤
      (∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
        pairPastTermConst d R hB_ana hB_det k i₁ i₂) * d_arg *
        (Real.exp (-(45 / 100) * chi0OfChart k)) ^ l) ∧
    norm2 (e_x' - e_x) ≤ pastLipOf d R hB_ana hB_det k M * d_arg ∧
    |(B_fam A').det * det2 (curveCompSeq (B_fam A') C' 0 x') e_x' -
        (B_fam A).det * det2 (curveCompSeq (B_fam A) C 0 x) e_x| ≤
      pastLipOf d R hB_ana hB_det k M * d_arg := by
  intro q₂ q₂' d_arg term
  obtain ⟨hLa_nn, hDx_bd, hpos_lip, hvel_lip, hcomp_lip⟩ := chart_arg_pos_vel_comp_lip hR
    hB_ana hB_det C C' hA hA' hreg hreg' hbr hbr' hidx hidx' hx hx'
  obtain ⟨idx_p, hp_lt, hχp_pos, hχp_lo, hχp_hi, _, hy_bd, he_bd⟩ :=
    pastBin_regular_bounds hR hB_ana hB_det hA hreg hbr C hidx hx hreg_x hbr_x hm
  obtain ⟨idx_p', hp'_lt, hχp'_pos, hχp'_lo, hχp'_hi, _, _, he'_bd⟩ :=
    pastBin_regular_bounds hR hB_ana hB_det hA' hreg' hbr' C' hidx' hx' hreg_x' hbr_x' hm'
  obtain ⟨idx, hk_eq, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr hidx
  obtain ⟨idx', hk'_eq, hbin'⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA' hreg' hbr' hidx'
  subst hk_eq
  have hidx_same : idx' = idx := Nat.succ.inj hk'_eq.symm
  rw [hidx_same] at hbin'
  clear hk'_eq hidx_same hidx hidx' hm hm'
  dsimp only [chartBin] at hbin hbin'
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  set a := code.1
  rcases hbin with ⟨hχ₀, hA_mem, h_u1, h_u2⟩
  rcases hbin' with ⟨h_u3, hA'_mem, h_u4, h_u5⟩
  clear h_u1 h_u2 h_u3 h_u4 h_u5 hreg hreg' hreg_x hreg_x'
  set χ₀ := chi0OfChart (idx + 1)
  change (0 : ℝ) < χ₀ at hχ₀
  obtain ⟨hKB, hKB_pt, hKB_lip⟩ := binKBOf_spec hB_ana hB_det a
  set K_B := binKBOf hB_ana hB_det a
  set A_hi := scaleHi a; set d_max := schedEntryMax d
  change A ∈ Icc (scaleLo a) A_hi at hA_mem
  change A' ∈ Icc (scaleLo a) A_hi at hA'_mem
  set L_a := chartArgLipOf d R hB_ana hB_det (idx + 1)
  have hAhi : 1 ≤ A_hi := one_le_scaleHi a
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  have hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max := abs_entry_le_schedEntryMax d
  set cp := (Denumerable.eqv (ℚ × ℕ)).symm idx_p
  set cp' := (Denumerable.eqv (ℚ × ℕ)).symm idx_p'
  set χ_p : ℝ := (cp.1 : ℝ); set K_p : ℝ := (cp.2 + 1 : ℝ)
  set χ_p' : ℝ := (cp'.1 : ℝ); set K_p' : ℝ := (cp'.2 + 1 : ℝ)
  change (0 : ℝ) < χ_p at hχp_pos
  change (0 : ℝ) < χ_p' at hχp'_pos
  change (1 / 2 : ℝ) * χ₀ ≤ χ_p at hχp_lo
  change χ_p ≤ 2 * χ₀ at hχp_hi
  change (1 / 2 : ℝ) * χ₀ ≤ χ_p' at hχp'_lo
  change χ_p' ≤ 2 * χ₀ at hχp'_hi
  change ∀ l : ℕ, norm2 (scheduleVecPast A d i₀.val (C.Γ 0 x) (deriv (C.Γ 0) x) l) ≤
    K_p * Real.exp ((1001 / 1000) * χ_p * (l : ℝ)) at hy_bd
  change ∀ l : ℕ, norm2 (scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l) ≤
    K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) at he_bd
  change ∀ l : ℕ, norm2 (scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' l) ≤
    K_p' * Real.exp (-(999 / 1000) * χ_p' * (l : ℝ)) at he'_bd
  have hKp : 1 ≤ K_p := by dsimp [K_p]; linarith [Nat.cast_nonneg (α := ℝ) cp.2]
  have hKp' : 1 ≤ K_p' := by dsimp [K_p']; linarith [Nat.cast_nonneg (α := ℝ) cp'.2]
  have hd_arg_nn : 0 ≤ d_arg := add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hA_le_arg : |A' - A| ≤ d_arg := by
    dsimp [d_arg]
    have h1 := Real.sqrt_nonneg (normSq2 (z_lift' - z_lift))
    have h2 := Real.sqrt_nonneg (normSq2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0))
    have h3 := Real.sqrt_nonneg (normSq2 (q₂' - q₂))
    have h4 := abs_nonneg (x' - x); dsimp [norm2]; linarith
  -- Backward trig difference via `swap2_scheduleLiftPast`, `swap2_scheduleVecPast`, and `sineOrbit_trig_diff_bound`!
  have htrig_bwd : ∀ l : ℕ,
      let j : ℤ := -((l + 1 : ℕ) : ℤ)
      |Real.cos (scheduleTwoSidedOrb A' d i₀.val (C'.Γ 0 x') j).1 -
          Real.cos (scheduleTwoSidedOrb A d i₀.val (C.Γ 0 x) j).1| ≤
        binCTrig K_B K_p A_hi d_max χ_p * ((1 + L_a) * d_arg) *
          Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) := by
    intro l j
    have hbr_sw : (B_fam A).det * det2 (swap2 (deriv (C.Γ 0) x)) (swap2 e_x) = 1 := by
      rw [det2_swap2, show -det2 (deriv (C.Γ 0) x) e_x = det2 e_x (deriv (C.Γ 0) x) by
        dsimp [det2]; ring]
      exact hbr_x
    have hE_sw : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickBwd A d i₀.val)
        (swap2 (C.Γ 0 x)) n) (swap2 (deriv (C.Γ 0) x))) ≤
          K_p * Real.exp ((1001 / 1000) * χ_p * (n : ℝ)) := fun n => by
      rw [← swap2_scheduleVecPast, norm2_swap2]; exact hy_bd n
    have hY_sw : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickBwd A d i₀.val)
        (swap2 (C.Γ 0 x)) n) (swap2 e_x)) ≤
          K_p * Real.exp (-(999 / 1000) * χ_p * (n : ℝ)) := fun n => by
      rw [← swap2_scheduleVecPast, norm2_swap2]; exact he_bd n
    have htr := sineOrbit_trig_diff_bin (A' := A')
      (c_seq := fun m => d.entry (i₀.val - (m + 1)).natAbs)
      hχp_pos hKp hKB hd1 hAhi (fun m => hd_bd _)
      hA hA_mem.2 hA'_mem.2 (hB_det A hA) (hKB_pt A hA_mem).2.1 hbr_sw
      (z₀' := swap2 (C'.Γ 0 x')) hE_sw hY_sw l
    have hfst : ∀ (A₀ : ℝ) (z₀ : ℝ × ℝ),
        (scheduleTwoSidedOrb A₀ d i₀.val z₀ j).1 =
          (sineOrbit (scheduleKickBwd A₀ d i₀.val) (swap2 z₀) l).1 := fun A₀ z₀ => by
      have hneg : j = Int.negSucc l := rfl
      rw [hneg, scheduleTwoSidedOrb, scheduleLiftPast, scheduleLiftInv]
      have := congrArg Prod.fst (swap2_scheduleLiftPast A₀ d i₀.val z₀ l)
      simpa [swap2] using this
    rw [hfst A' (C'.Γ 0 x'), hfst A (C.Γ 0 x)]
    have hcos_le : |Real.cos (sineOrbit (scheduleKickBwd A' d i₀.val) (swap2 (C'.Γ 0 x')) l).1 -
          Real.cos (sineOrbit (scheduleKickBwd A d i₀.val) (swap2 (C.Γ 0 x)) l).1| ≤
        |Real.sin (sineOrbit (scheduleKickBwd A' d i₀.val) (swap2 (C'.Γ 0 x')) l).1 -
            Real.sin (sineOrbit (scheduleKickBwd A d i₀.val) (swap2 (C.Γ 0 x)) l).1| +
          |Real.cos (sineOrbit (scheduleKickBwd A' d i₀.val) (swap2 (C'.Γ 0 x')) l).1 -
            Real.cos (sineOrbit (scheduleKickBwd A d i₀.val) (swap2 (C.Γ 0 x)) l).1| :=
      le_add_of_nonneg_left (abs_nonneg _)
    have hsw_sub : norm2 (swap2 (C'.Γ 0 x') - swap2 (C.Γ 0 x)) =
        norm2 (C'.Γ 0 x' - C.Γ 0 x) := by
      change norm2 (swap2 (C'.Γ 0 x' - C.Γ 0 x)) = _; exact norm2_swap2 _
    have hΔ_bwd : |A' - A| + norm2 (swap2 (C'.Γ 0 x') - swap2 (C.Γ 0 x)) ≤ (1 + L_a) * d_arg := by
      rw [hsw_sub]; linarith [hA_le_arg, hpos_lip]
    have hCT_pos := binCTrig_pos hχp_pos hKB hKp hAhi hd1
    refine hcos_le.trans ((htr).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_bwd hCT_pos.le)
      (Real.exp_nonneg _)
  -- Termwise bound on `|term l|`
  have hmax_χp : max ((2 : ℝ)⁻¹ * χ₀) χ_p = χ_p :=
    max_eq_right (by simpa [one_div] using hχp_lo)
  set C_pt := pairPastTermConst d R hB_ana hB_det (idx + 1) idx_p idx_p'
  have hterm_pair : ∀ l : ℕ, |term l| ≤ C_pt * d_arg * (Real.exp (-(45 / 100) * χ₀)) ^ l := by
    intro l
    dsimp only [term]
    set j : ℤ := -((l + 1 : ℕ) : ℤ)
    set zj := scheduleTwoSidedOrb A d i₀.val (C.Γ 0 x) j
    set zj' := scheduleTwoSidedOrb A' d i₀.val (C'.Γ 0 x') j
    set c_l := d.entry (i₀.val + j).natAbs
    have he1' : |(scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)).1| ≤
        K_p' * Real.exp (-(999 / 1000) * χ_p' * (l : ℝ)) := by
      have h1 : |(scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)).1| ≤
          norm2 (scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)) := by
        rw [norm2, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)).2])
      have hex1 : Real.exp (-(999 / 1000) * χ_p' * ((l + 1 : ℕ) : ℝ)) ≤
          Real.exp (-(999 / 1000) * χ_p' * (l : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast; linarith
      exact h1.trans ((he'_bd (l + 1)).trans (mul_le_mul_of_nonneg_left hex1 (by linarith)))
    have hm_diff : |A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1| ≤
        (d_max * (1 + A_hi * binCTrig K_B K_p A_hi d_max χ_p * (1 + L_a))) * d_arg *
          Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) := by
      have hsp : A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1 =
          (A' - A) * c_l * Real.cos zj'.1 + A * c_l * (Real.cos zj'.1 - Real.cos zj.1) := by ring
      rw [hsp]
      have h1 : |(A' - A) * c_l * Real.cos zj'.1| ≤
          d_max * d_arg * Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) := by
        rw [abs_mul, abs_mul]
        have ha1 : |A' - A| * |c_l| * |Real.cos zj'.1| ≤ d_arg * d_max * 1 :=
          mul_le_mul (mul_le_mul hA_le_arg (hd_bd _) (abs_nonneg _) hd_arg_nn)
            (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hd_arg_nn (by linarith only [hd1]))
        have hex1 : 1 ≤ Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) :=
          Real.one_le_exp (mul_nonneg (by linarith only [hχp_pos]) (Nat.cast_nonneg l))
        calc |A' - A| * |c_l| * |Real.cos zj'.1|
            ≤ (d_max * d_arg) * 1 := by linarith only [ha1]
          _ ≤ _ := mul_le_mul_of_nonneg_left hex1 (mul_nonneg (by linarith only [hd1]) hd_arg_nn)
      have h2 : |A * c_l * (Real.cos zj'.1 - Real.cos zj.1)| ≤
          (d_max * A_hi * binCTrig K_B K_p A_hi d_max χ_p * (1 + L_a)) * d_arg *
            Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos hA]
        calc A * |c_l| * |Real.cos zj'.1 - Real.cos zj.1|
            ≤ (A_hi * d_max) * (binCTrig K_B K_p A_hi d_max χ_p * ((1 + L_a) * d_arg) *
                Real.exp ((1020 / 1000) * χ_p * (l : ℝ))) :=
              mul_le_mul (mul_le_mul hA_mem.2 (hd_bd _) (abs_nonneg _) (by linarith only [hAhi]))
                (htrig_bwd l) (abs_nonneg _)
                (mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1]))
          _ = _ := by ring
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    have hCT_pos := binCTrig_pos hχp_pos hKB hKp hAhi hd1
    have hex_comb : Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) *
        (Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) *
          Real.exp (-(999 / 1000) * χ_p' * (l : ℝ))) ≤
        (Real.exp (-(45 / 100) * χ₀)) ^ l := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      have hr : (21 / 1000) * χ_p - (999 / 1000) * χ_p' ≤ -(45 / 100) * χ₀ := by
        linarith only [hχp_hi, hχp'_lo, hχ₀]
      have hm := mul_le_mul_of_nonneg_right hr hl0
      linarith only [hm]
    have hδ_norm : norm2 ((A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
        (scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)).1, (0 : ℝ)) =
        |A' * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1| *
          |(scheduleVecPast A' d i₀.val (C'.Γ 0 x') e_x' (l + 1)).1| := by
      simp [norm2, normSq2, sq, Real.sqrt_mul_self_eq_abs, abs_mul]
    have hCpt_nn_here : 0 ≤ C_pt := by
      dsimp only [C_pt, pairPastTermConst]; rw [hmax_χp]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKp]))
        (by linarith only [hKp'])) (by linarith only [hd1]))
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith only [hAhi]) hCT_pos.le)
          (by linarith only [hLa_nn])))
    have hm_rhs_nn : 0 ≤ (d_max * (1 + A_hi * binCTrig K_B K_p A_hi d_max χ_p * (1 + L_a))) * d_arg *
        Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hd1])
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith only [hAhi]) hCT_pos.le)
          (by linarith only [hLa_nn])))) hd_arg_nn) (Real.exp_nonneg _)
    calc |det2 (scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l) _|
        ≤ 2 * norm2 (scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l) * norm2 _ := abs_det2R_le _ _
      _ ≤ 2 * (K_p * Real.exp (-(999 / 1000) * χ_p * (l : ℝ))) *
            (((d_max * (1 + A_hi * binCTrig K_B K_p A_hi d_max χ_p * (1 + L_a))) * d_arg *
                Real.exp ((1020 / 1000) * χ_p * (l : ℝ))) *
              (K_p' * Real.exp (-(999 / 1000) * χ_p' * (l : ℝ)))) := by
          rw [hδ_norm]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (he_bd l) (by norm_num))
            (mul_le_mul hm_diff he1' (abs_nonneg _) hm_rhs_nn)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hKp]) (Real.exp_nonneg _)))
      _ = (C_pt * d_arg) * (Real.exp (-(999 / 1000) * χ_p * (l : ℝ)) *
            (Real.exp ((1020 / 1000) * χ_p * (l : ℝ)) *
              Real.exp (-(999 / 1000) * χ_p' * (l : ℝ)))) := by
          dsimp only [C_pt, pairPastTermConst]
          rw [hmax_χp]; ring
      _ ≤ C_pt * d_arg * (Real.exp (-(45 / 100) * χ₀)) ^ l := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hex_comb
            (mul_nonneg hCpt_nn_here hd_arg_nn)
  obtain ⟨htel_sum, htel_eq⟩ := past_det2_telescope (by linarith only [hKp])
    (by linarith only [hKp']) hχp_pos hχp'_pos he_bd he'_bd
  have hCpt_nn : ∀ i₁ i₂, 0 ≤ pairPastTermConst d R hB_ana hB_det (idx + 1) i₁ i₂ := by
    intro i₁ i₂
    dsimp only [pairPastTermConst]
    have hχ_max : 0 < max ((2 : ℝ)⁻¹ * χ₀) (((Denumerable.eqv (ℚ × ℕ)).symm i₁).1 : ℝ) :=
      lt_of_lt_of_le (by linarith only [hχ₀]) (le_max_left _ _)
    have hKp1 : 1 ≤ (((Denumerable.eqv (ℚ × ℕ)).symm i₁).2 + 1 : ℝ) := by
      have h0 := Nat.cast_nonneg (α := ℝ) ((Denumerable.eqv (ℚ × ℕ)).symm i₁).2
      linarith only [h0]
    have hKp2 : 1 ≤ (((Denumerable.eqv (ℚ × ℕ)).symm i₂).2 + 1 : ℝ) := by
      have h0 := Nat.cast_nonneg (α := ℝ) ((Denumerable.eqv (ℚ × ℕ)).symm i₂).2
      linarith only [h0]
    have hct := binCTrig_pos hχ_max hKB hKp1 hAhi hd1
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKp1]))
      (by linarith only [hKp2])) (by linarith only [hd1]))
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith only [hAhi]) hct.le)
        (by linarith only [hLa_nn])))
  have hCpt_le_sum : C_pt ≤ ∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
      pairPastTermConst d R hB_ana hB_det (idx + 1) i₁ i₂ := by
    have h1 : C_pt ≤ ∑ i₂ ∈ Finset.range M, pairPastTermConst d R hB_ana hB_det (idx + 1) idx_p i₂ :=
      Finset.single_le_sum (fun i₂ _ => hCpt_nn idx_p i₂) (Finset.mem_range.mpr hp'_lt)
    have h2 : (∑ i₂ ∈ Finset.range M, pairPastTermConst d R hB_ana hB_det (idx + 1) idx_p i₂) ≤
        ∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
          pairPastTermConst d R hB_ana hB_det (idx + 1) i₁ i₂ :=
      Finset.single_le_sum (fun i₁ _ => Finset.sum_nonneg fun i₂ _ => hCpt_nn i₁ i₂)
        (Finset.mem_range.mpr hp_lt)
    exact h1.trans h2
  have hrat45 : Real.exp (-(45 / 100) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
  have hdet_bd : |det2 e_x e_x'| ≤ (C_pt * (1 - Real.exp (-(45 / 100) * χ₀))⁻¹) * d_arg := by
    rw [htel_eq]
    have hgeom : Summable (fun l : ℕ => (C_pt * d_arg) * (Real.exp (-(45 / 100) * χ₀)) ^ l) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat45).mul_left _
    have habs_s : Summable (fun l : ℕ => |term l|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_pair hgeom
    calc |∑' l : ℕ, term l|
        = ‖∑' l : ℕ, term l‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' l : ℕ, ‖term l‖ := norm_tsum_le_tsum_norm habs_s
      _ = ∑' l : ℕ, |term l| := tsum_congr fun _ => Real.norm_eq_abs _
      _ ≤ ∑' l : ℕ, (C_pt * d_arg) * (Real.exp (-(45 / 100) * χ₀)) ^ l :=
          Summable.tsum_le_tsum hterm_pair habs_s hgeom
      _ = (C_pt * d_arg) * (1 - Real.exp (-(45 / 100) * χ₀))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat45]
      _ = _ := by ring
  -- Resolve `e_x' - e_x` in `(e_x, y_x)` and bound `|c_x' - c_x|`!
  have hex_0 : norm2 e_x ≤ K_p := by
    have h := he_bd 0
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  have hyx_0 : norm2 (deriv (C.Γ 0) x) ≤ K_p := by
    have h := hy_bd 0
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  have hex'_0 : norm2 e_x' ≤ K_p' := by
    have h := he'_bd 0
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  have hdet_ey : |det2 (e_x' - e_x) (deriv (C.Γ 0) x)| ≤ (K_B + 2 * K_p' * L_a) * d_arg := by
    have hEq : det2 (e_x' - e_x) (deriv (C.Γ 0) x) =
        (((B_fam A').det)⁻¹ - ((B_fam A).det)⁻¹) +
          det2 e_x' (deriv (C.Γ 0) x - deriv (C'.Γ 0) x') := by
      have h1 : det2 e_x (deriv (C.Γ 0) x) = ((B_fam A).det)⁻¹ :=
        eq_inv_of_mul_eq_one_right hbr_x
      have h2 : det2 e_x' (deriv (C'.Γ 0) x') = ((B_fam A').det)⁻¹ :=
        eq_inv_of_mul_eq_one_right hbr_x'
      have hbil : det2 (e_x' - e_x) (deriv (C.Γ 0) x) =
          (det2 e_x' (deriv (C'.Γ 0) x') - det2 e_x (deriv (C.Γ 0) x)) +
            det2 e_x' (deriv (C.Γ 0) x - deriv (C'.Γ 0) x') := by
        dsimp [det2]; ring
      rw [hbil, h1, h2]
    rw [hEq]
    have h1 : |((B_fam A').det)⁻¹ - ((B_fam A).det)⁻¹| ≤ K_B * d_arg :=
      ((hKB_lip A hA_mem A' hA'_mem).2.1).trans
        (mul_le_mul_of_nonneg_left hA_le_arg (by linarith only [hKB]))
    have h2 : |det2 e_x' (deriv (C.Γ 0) x - deriv (C'.Γ 0) x')| ≤ 2 * K_p' * L_a * d_arg := by
      have hsym : norm2 (deriv (C.Γ 0) x - deriv (C'.Γ 0) x') =
          norm2 (deriv (C'.Γ 0) x' - deriv (C.Γ 0) x) := by
        rw [← neg_sub, norm2_neg]
      calc |det2 e_x' (deriv (C.Γ 0) x - deriv (C'.Γ 0) x')|
          ≤ 2 * norm2 e_x' * norm2 (deriv (C.Γ 0) x - deriv (C'.Γ 0) x') := abs_det2R_le _ _
        _ ≤ 2 * K_p' * (L_a * d_arg) := by
            rw [hsym]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hex'_0 (by norm_num)) hvel_lip
              (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (by linarith only [hKp']))
        _ = _ := by ring
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  set C_det := C_pt * (1 - Real.exp (-(45 / 100) * χ₀))⁻¹
  have hCdet_nn : 0 ≤ C_det :=
    mul_nonneg (hCpt_nn _ _) (le_of_lt (inv_pos.mpr (sub_pos.mpr hrat45)))
  set C_e := K_B * K_p * (K_B + 2 * K_p' * L_a + C_det)
  have hCe_nn : 0 ≤ C_e :=
    mul_nonneg (mul_nonneg (by linarith only [hKB]) (by linarith only [hKp]))
      (add_nonneg (add_nonneg (by linarith only [hKB])
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKp'])) hLa_nn)) hCdet_nn)
  have he_diff_bd : norm2 (e_x' - e_x) ≤ C_e * d_arg := by
    have hcram : e_x' - e_x =
        ((B_fam A).det * det2 (e_x' - e_x) (deriv (C.Γ 0) x)) • e_x +
        ((B_fam A).det * det2 e_x (e_x' - e_x)) • deriv (C.Γ 0) x := by
      apply Prod.ext
      · have : (B_fam A).det * det2 (e_x' - e_x) (deriv (C.Γ 0) x) * e_x.1 +
            (B_fam A).det * det2 e_x (e_x' - e_x) * (deriv (C.Γ 0) x).1 =
            (e_x' - e_x).1 * ((B_fam A).det * det2 e_x (deriv (C.Γ 0) x)) := by
          dsimp [det2]; ring
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [this, hbr_x, mul_one]
      · have : (B_fam A).det * det2 (e_x' - e_x) (deriv (C.Γ 0) x) * e_x.2 +
            (B_fam A).det * det2 e_x (e_x' - e_x) * (deriv (C.Γ 0) x).2 =
            (e_x' - e_x).2 * ((B_fam A).det * det2 e_x (deriv (C.Γ 0) x)) := by
          dsimp [det2]; ring
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [this, hbr_x, mul_one]
    have hdet_ee : det2 e_x (e_x' - e_x) = det2 e_x e_x' := by dsimp [det2]; ring
    rw [hcram]
    refine (norm2_add_le _ _).trans ?_
    rw [norm2_smul, norm2_smul, hdet_ee, abs_mul, abs_mul]
    have ha : |(B_fam A).det| * |det2 (e_x' - e_x) (deriv (C.Γ 0) x)| * norm2 e_x ≤
        K_B * ((K_B + 2 * K_p' * L_a) * d_arg) * K_p :=
      mul_le_mul (mul_le_mul (hKB_pt A hA_mem).2.1 hdet_ey (abs_nonneg _) (by linarith only [hKB]))
        hex_0 (Real.sqrt_nonneg _)
        (mul_nonneg (by linarith only [hKB])
          (mul_nonneg (add_nonneg (by linarith only [hKB])
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKp'])) hLa_nn)) hd_arg_nn))
    have hb : |(B_fam A).det| * |det2 e_x e_x'| * norm2 (deriv (C.Γ 0) x) ≤
        K_B * (C_det * d_arg) * K_p :=
      mul_le_mul (mul_le_mul (hKB_pt A hA_mem).2.1 hdet_bd (abs_nonneg _) (by linarith only [hKB]))
        hyx_0 (Real.sqrt_nonneg _)
        (mul_nonneg (by linarith only [hKB]) (mul_nonneg hCdet_nn hd_arg_nn))
    calc _ ≤ K_B * ((K_B + 2 * K_p' * L_a) * d_arg) * K_p + K_B * (C_det * d_arg) * K_p :=
          add_le_add ha hb
      _ = C_e * d_arg := by dsimp [C_e]; ring
  have hc_diff_bd : |(B_fam A').det * det2 (curveCompSeq (B_fam A') C' 0 x') e_x' -
      (B_fam A).det * det2 (curveCompSeq (B_fam A) C 0 x) e_x| ≤
      (4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e) * d_arg := by
    set D_x := curveCompSeq (B_fam A) C 0 x
    set D_x' := curveCompSeq (B_fam A') C' 0 x'
    have hsp : (B_fam A').det * det2 D_x' e_x' - (B_fam A).det * det2 D_x e_x =
        (B_fam A').det * det2 (D_x' - D_x) e_x' +
        ((B_fam A').det - (B_fam A).det) * det2 D_x e_x' +
        (B_fam A).det * det2 D_x (e_x' - e_x) := by dsimp [det2]; ring
    rw [hsp]
    have h2L_nn : 0 ≤ 2 * (L_a * d_arg) := mul_nonneg (by norm_num) (mul_nonneg hLa_nn hd_arg_nn)
    have h2La_nn : 0 ≤ 2 * L_a := mul_nonneg (by norm_num) hLa_nn
    have h1 : |(B_fam A').det * det2 (D_x' - D_x) e_x'| ≤ 2 * K_B * L_a * K_p' * d_arg := by
      rw [abs_mul]
      calc |(B_fam A').det| * |det2 (D_x' - D_x) e_x'|
          ≤ K_B * (2 * (L_a * d_arg) * K_p') :=
            mul_le_mul (hKB_pt A' hA'_mem).2.1
              ((abs_det2R_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hcomp_lip (by norm_num))
                hex'_0 (Real.sqrt_nonneg _) h2L_nn))
              (abs_nonneg _) (by linarith only [hKB])
        _ = _ := by ring
    have h2 : |((B_fam A').det - (B_fam A).det) * det2 D_x e_x'| ≤
        2 * K_B * L_a * K_p' * d_arg := by
      rw [abs_mul]
      have hd_lip : |(B_fam A').det - (B_fam A).det| ≤ K_B * d_arg :=
        ((hKB_lip A hA_mem A' hA'_mem).1).trans
          (mul_le_mul_of_nonneg_left hA_le_arg (by linarith only [hKB]))
      calc |(B_fam A').det - (B_fam A).det| * |det2 D_x e_x'|
          ≤ (K_B * d_arg) * (2 * L_a * K_p') :=
            mul_le_mul hd_lip
              ((abs_det2R_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hDx_bd (by norm_num))
                hex'_0 (Real.sqrt_nonneg _) h2La_nn))
              (abs_nonneg _) (mul_nonneg (by linarith only [hKB]) hd_arg_nn)
        _ = _ := by ring
    have h3 : |(B_fam A).det * det2 D_x (e_x' - e_x)| ≤ 2 * K_B * L_a * C_e * d_arg := by
      rw [abs_mul]
      calc |(B_fam A).det| * |det2 D_x (e_x' - e_x)|
          ≤ K_B * (2 * L_a * (C_e * d_arg)) :=
            mul_le_mul (hKB_pt A hA_mem).2.1
              ((abs_det2R_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hDx_bd (by norm_num))
                he_diff_bd (Real.sqrt_nonneg _) h2La_nn))
              (abs_nonneg _) (by linarith only [hKB])
        _ = _ := by ring
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans
      (le_of_eq (by ring))
  have hClip_nn : ∀ i₁ i₂, 0 ≤ pairPastLipConst d R hB_ana hB_det (idx + 1) i₁ i₂ := by
    intro i₁ i₂
    dsimp only [pairPastLipConst]
    have hKp1 : 0 ≤ (((Denumerable.eqv (ℚ × ℕ)).symm i₁).2 + 1 : ℝ) := by
      have h0 := Nat.cast_nonneg (α := ℝ) ((Denumerable.eqv (ℚ × ℕ)).symm i₁).2
      linarith only [h0]
    have hKp2 : 0 ≤ (((Denumerable.eqv (ℚ × ℕ)).symm i₂).2 + 1 : ℝ) := by
      have h0 := Nat.cast_nonneg (α := ℝ) ((Denumerable.eqv (ℚ × ℕ)).symm i₂).2
      linarith only [h0]
    have hCd : 0 ≤ pairPastTermConst d R hB_ana hB_det (idx + 1) i₁ i₂ *
        (1 - Real.exp (-(45 / 100) * χ₀))⁻¹ :=
      mul_nonneg (hCpt_nn i₁ i₂) (le_of_lt (inv_pos.mpr (sub_pos.mpr hrat45)))
    have hKB0 : 0 ≤ K_B := by linarith only [hKB]
    have hCe_i : 0 ≤ K_B * (((Denumerable.eqv (ℚ × ℕ)).symm i₁).2 + 1 : ℝ) *
        (K_B + 2 * (((Denumerable.eqv (ℚ × ℕ)).symm i₂).2 + 1 : ℝ) * L_a +
          pairPastTermConst d R hB_ana hB_det (idx + 1) i₁ i₂ *
            (1 - Real.exp (-(45 / 100) * χ₀))⁻¹) :=
      mul_nonneg (mul_nonneg hKB0 hKp1)
        (add_nonneg (add_nonneg hKB0 (mul_nonneg (mul_nonneg (by norm_num) hKp2) hLa_nn)) hCd)
    exact add_nonneg (add_nonneg hCe_i
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKB0) hLa_nn) hKp2))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKB0) hLa_nn) hCe_i)
  have hClip_le_sum : pairPastLipConst d R hB_ana hB_det (idx + 1) idx_p idx_p' ≤
      pastLipOf d R hB_ana hB_det (idx + 1) M := by
    dsimp only [pastLipOf]
    have h1 : pairPastLipConst d R hB_ana hB_det (idx + 1) idx_p idx_p' ≤
        ∑ i₂ ∈ Finset.range M, pairPastLipConst d R hB_ana hB_det (idx + 1) idx_p i₂ :=
      Finset.single_le_sum (fun i₂ _ => hClip_nn idx_p i₂) (Finset.mem_range.mpr hp'_lt)
    have h2 : (∑ i₂ ∈ Finset.range M, pairPastLipConst d R hB_ana hB_det (idx + 1) idx_p i₂) ≤
        ∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
          pairPastLipConst d R hB_ana hB_det (idx + 1) i₁ i₂ :=
      Finset.single_le_sum (fun i₁ _ => Finset.sum_nonneg fun i₂ _ => hClip_nn i₁ i₂)
        (Finset.mem_range.mpr hp_lt)
    exact h1.trans h2
  have hCe_le_pair : C_e ≤ pairPastLipConst d R hB_ana hB_det (idx + 1) idx_p idx_p' := by
    dsimp only [pairPastLipConst]
    have hadd_nn : 0 ≤ 4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKB])) hLa_nn)
        (by linarith only [hKp']))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKB])) hLa_nn) hCe_nn)
    change C_e ≤ C_e + 4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e
    linarith only [hadd_nn]
  have hCc_le_pair : 4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e ≤
      pairPastLipConst d R hB_ana hB_det (idx + 1) idx_p idx_p' := by
    dsimp only [pairPastLipConst]
    change 4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e ≤
      C_e + 4 * K_B * L_a * K_p' + 2 * K_B * L_a * C_e
    linarith only [hCe_nn]
  refine ⟨hχ₀,
    Finset.sum_nonneg (fun i₁ _ => Finset.sum_nonneg fun i₂ _ => hCpt_nn i₁ i₂),
    Finset.sum_nonneg (fun i₁ _ => Finset.sum_nonneg fun i₂ _ => hClip_nn i₁ i₂),
    htel_eq, ?_, ?_, ?_⟩
  · intro l
    exact (hterm_pair l).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCpt_le_sum hd_arg_nn) (pow_nonneg (Real.exp_nonneg _) l))
  · exact he_diff_bd.trans (mul_le_mul_of_nonneg_right (hCe_le_pair.trans hClip_le_sum) hd_arg_nn)
  · exact hc_diff_bd.trans (mul_le_mul_of_nonneg_right (hCc_le_pair.trans hClip_le_sum) hd_arg_nn)

attribute [irreducible] pairPastTermConst pairPastLipConst pastLipOf

/-- Difference-quotient limits for `Real.sin` and `Real.cos` along a sequence `u_seq`
with `(u_seq n - u₀) / ρ_seq n → v₀` (`ρ_seq n ≠ 0`, `ρ_seq n → 0`). -/
lemma tendsto_sin_cos_diff_quot {ρ_seq u_seq : ℕ → ℝ} {u₀ v₀ : ℝ}
    (hρ_ne : ∀ n, ρ_seq n ≠ 0) (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    (hu_quot : Tendsto (fun n => (u_seq n - u₀) / ρ_seq n) atTop (𝓝 v₀)) :
    Tendsto u_seq atTop (𝓝 u₀) ∧
    Tendsto (fun n => (Real.sin (u_seq n) - Real.sin u₀) / ρ_seq n) atTop
      (𝓝 (Real.cos u₀ * v₀)) ∧
    Tendsto (fun n => (Real.cos (u_seq n) - Real.cos u₀) / ρ_seq n) atTop
      (𝓝 (-Real.sin u₀ * v₀)) := by
  have hu_sub : Tendsto (fun n => u_seq n - u₀) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n => ((u_seq n - u₀) / ρ_seq n) * ρ_seq n) atTop (𝓝 (v₀ * 0)) :=
      hu_quot.mul hρ_lim
    rw [mul_zero] at hmul
    exact hmul.congr fun n => div_mul_cancel₀ _ (hρ_ne n)
  have hu_lim : Tendsto u_seq atTop (𝓝 u₀) := by
    have h := hu_sub.add_const u₀
    rw [zero_add] at h
    exact h.congr fun n => sub_add_cancel (u_seq n) u₀
  have hsin_rem : ∀ x : ℝ, |Real.sin (u₀ + x) - Real.sin u₀ - Real.cos u₀ * x| ≤ x ^ 2 := by
    intro x
    let g : ℝ → ℝ := fun s => Real.sin (u₀ + s) - Real.sin u₀ - Real.cos u₀ * s
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ s : ℝ, HasDerivAt g (Real.cos (u₀ + s) - Real.cos u₀) s := by
      intro s
      have h1 : HasDerivAt (fun u => Real.sin (u₀ + u)) (Real.cos (u₀ + s)) s := by
        have hc := (Real.hasDerivAt_sin (u₀ + s)).comp s ((hasDerivAt_id s).const_add u₀)
        rw [mul_one] at hc; exact hc
      have h2 : HasDerivAt (fun u => Real.cos u₀ * u) (Real.cos u₀) s := by
        have hc := (hasDerivAt_id s).const_mul (Real.cos u₀)
        rw [mul_one] at hc; exact hc
      exact (h1.sub_const (Real.sin u₀)).sub h2
    have hmv : ‖g x - g 0‖ ≤ |x| * ‖x - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hderiv s).hasDerivWithinAt) (fun s hs => ?_) (convex_uIcc 0 x)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs]
      have hlip : |Real.cos (u₀ + s) - Real.cos u₀| ≤ |s| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (u₀ + s) u₀
      refine hlip.trans ?_
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
    simpa [g, hg0, Real.norm_eq_abs, sq] using hmv
  have hcos_rem : ∀ x : ℝ, |Real.cos (u₀ + x) - Real.cos u₀ - (-Real.sin u₀) * x| ≤ x ^ 2 := by
    intro x
    let g : ℝ → ℝ := fun s => Real.cos (u₀ + s) - Real.cos u₀ - (-Real.sin u₀) * s
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ s : ℝ, HasDerivAt g (-Real.sin (u₀ + s) - (-Real.sin u₀)) s := by
      intro s
      have h1 : HasDerivAt (fun u => Real.cos (u₀ + u)) (-Real.sin (u₀ + s)) s := by
        have hc := (Real.hasDerivAt_cos (u₀ + s)).comp s ((hasDerivAt_id s).const_add u₀)
        rw [mul_one] at hc; exact hc
      have h2 : HasDerivAt (fun u => (-Real.sin u₀) * u) (-Real.sin u₀) s := by
        have hc := (hasDerivAt_id s).const_mul (-Real.sin u₀)
        rw [mul_one] at hc; exact hc
      exact (h1.sub_const (Real.cos u₀)).sub h2
    have hmv : ‖g x - g 0‖ ≤ |x| * ‖x - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hderiv s).hasDerivWithinAt) (fun s hs => ?_) (convex_uIcc 0 x)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, show -Real.sin (u₀ + s) - (-Real.sin u₀) =
        Real.sin u₀ - Real.sin (u₀ + s) by ring]
      have hlip : |Real.sin u₀ - Real.sin (u₀ + s)| ≤ |s| := by
        simpa [Real.dist_eq, abs_neg] using Real.lipschitzWith_sin.dist_le_mul u₀ (u₀ + s)
      refine hlip.trans ?_
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
    simpa [g, hg0, Real.norm_eq_abs, sq] using hmv
  have hquot_of_rem : ∀ (f : ℝ → ℝ) (d₀ : ℝ),
      (∀ x : ℝ, |f (u₀ + x) - f u₀ - d₀ * x| ≤ x ^ 2) →
      Tendsto (fun n => (f (u_seq n) - f u₀) / ρ_seq n) atTop (𝓝 (d₀ * v₀)) := by
    intro f d₀ hrem
    let r_seq : ℕ → ℝ := fun n =>
      (f (u_seq n) - f u₀) / ρ_seq n - d₀ * ((u_seq n - u₀) / ρ_seq n)
    have hr_abs : ∀ n, ‖r_seq n‖ ≤ |(u_seq n - u₀) / ρ_seq n| * |u_seq n - u₀| := by
      intro n
      rw [Real.norm_eq_abs]
      have hρ0 : 0 < |ρ_seq n| := abs_pos.mpr (hρ_ne n)
      have heq : r_seq n = (f (u₀ + (u_seq n - u₀)) - f u₀ - d₀ * (u_seq n - u₀)) / ρ_seq n := by
        dsimp [r_seq]; rw [add_sub_cancel]; ring
      rw [heq, abs_div]
      calc |f (u₀ + (u_seq n - u₀)) - f u₀ - d₀ * (u_seq n - u₀)| / |ρ_seq n|
          ≤ (u_seq n - u₀) ^ 2 / |ρ_seq n| :=
            div_le_div_of_nonneg_right (hrem _) hρ0.le
        _ = |(u_seq n - u₀) / ρ_seq n| * |u_seq n - u₀| := by
            rw [abs_div, sq, ← abs_mul_abs_self (u_seq n - u₀)]; ring
    have hub_lim : Tendsto (fun n => |(u_seq n - u₀) / ρ_seq n| * |u_seq n - u₀|) atTop (𝓝 0) := by
      simpa using hu_quot.abs.mul hu_sub.abs
    have hr_lim : Tendsto r_seq atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hr_abs hub_lim)
    have hsum := hr_lim.add (hu_quot.const_mul d₀)
    rw [zero_add] at hsum
    exact hsum.congr fun n => by dsimp [r_seq]; ring
  exact ⟨hu_lim, hquot_of_rem Real.sin (Real.cos u₀) hsin_rem,
    hquot_of_rem Real.cos (-Real.sin u₀) hcos_rem⟩

/-- Backward orbit difference quotients `(ρ_seq n)⁻¹ • (z_{-k}^{(n)} - z_{-k})` converge
inductively to the inhomogeneous scale variation `scheduleVarPast A d i₀ z₀ V₀ a k`. -/
lemma past_orbit_diff_quot_tendsto {A : ℝ} {d : SineSchedule} (hA : 0 < A) (i₀ : ℤ)
    {A_seq ρ_seq : ℕ → ℝ} {z_seq : ℕ → ℝ × ℝ} {z₀ V₀ : ℝ × ℝ} {a : ℝ}
    (hρ_ne : ∀ n, ρ_seq n ≠ 0) (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    (hz_quot : Tendsto (fun n => (ρ_seq n)⁻¹ • (z_seq n - z₀)) atTop (𝓝 V₀))
    (hA_quot : Tendsto (fun n => (A_seq n - A) / (A * ρ_seq n)) atTop (𝓝 a)) :
    ∀ k : ℕ,
      Tendsto (fun n =>
        (ρ_seq n)⁻¹ • (scheduleLiftPast (A_seq n) d i₀ k (z_seq n) -
          scheduleLiftPast A d i₀ k z₀))
        atTop (𝓝 (scheduleVarPast A d i₀ z₀ V₀ a k)) := by
  have hA_q : Tendsto (fun n => (A_seq n - A) / ρ_seq n) atTop (𝓝 (a * A)) := by
    have h := hA_quot.mul_const A
    exact h.congr fun n => by
      have hAne : A ≠ 0 := hA.ne'
      field_simp [hAne]
  intro k
  induction k with
  | zero => exact hz_quot
  | succ k ih =>
    let w_n : ℕ → ℝ × ℝ := fun n => scheduleLiftPast (A_seq n) d i₀ k (z_seq n)
    let w : ℝ × ℝ := scheduleLiftPast A d i₀ k z₀
    let U : ℝ × ℝ := scheduleVarPast A d i₀ z₀ V₀ a k
    have ih1 : Tendsto (fun n => ((w_n n).1 - w.1) / ρ_seq n) atTop (𝓝 U.1) := by
      have h := continuous_fst.continuousAt.tendsto.comp ih
      exact h.congr fun n => by simp [w_n, w, inv_mul_eq_div]
    have ih2 : Tendsto (fun n => ((w_n n).2 - w.2) / ρ_seq n) atTop (𝓝 U.2) := by
      have h := continuous_snd.continuousAt.tendsto.comp ih
      exact h.congr fun n => by simp [w_n, w, inv_mul_eq_div]
    obtain ⟨hw2_lim, hsin_q, _⟩ := tendsto_sin_cos_diff_quot hρ_ne hρ_lim ih2
    set j : ℤ := -((k + 1 : ℕ) : ℤ)
    set c_k : ℝ := d.entry (i₀ + j).natAbs
    have hj_eq : i₀ - ((k + 1 : ℕ) : ℤ) = i₀ + j := sub_eq_add_neg _ _
    have hzj_fst : (scheduleTwoSidedOrb A d i₀ z₀ j).1 = w.2 := by
      have hneg : j = Int.negSucc k := rfl
      rw [hneg]; rfl
    have h2_lim : Tendsto (fun n =>
        2 * (((w_n n).2 - w.2) / ρ_seq n) +
        (((A_seq n - A) / ρ_seq n) * c_k) * Real.sin (w_n n).2 +
        (A * c_k) * ((Real.sin (w_n n).2 - Real.sin w.2) / ρ_seq n) -
        (((w_n n).1 - w.1) / ρ_seq n)) atTop
        (𝓝 (2 * U.2 + ((a * A) * c_k) * Real.sin w.2 +
          (A * c_k) * (Real.cos w.2 * U.2) - U.1)) :=
      (((ih2.const_mul 2).add
        ((hA_q.mul_const c_k).mul (Real.continuous_sin.continuousAt.tendsto.comp hw2_lim))).add
        (hsin_q.const_mul (A * c_k))).sub ih1
    have hprod := ih2.prodMk_nhds h2_lim
    have hU_eq : (U.2, 2 * U.2 + ((a * A) * c_k) * Real.sin w.2 +
        (A * c_k) * (Real.cos w.2 * U.2) - U.1) =
        scheduleVarPast A d i₀ z₀ V₀ a (k + 1) := by
      dsimp only [scheduleVarPast]
      change (U.2, 2 * U.2 + ((a * A) * c_k) * Real.sin w.2 +
          (A * c_k) * (Real.cos w.2 * U.2) - U.1) =
        matApp (scheduleLiftDeriv A d (i₀ + j) (scheduleTwoSidedOrb A d i₀ z₀ j))⁻¹
          (U - (a * A * c_k * Real.sin (scheduleTwoSidedOrb A d i₀ z₀ j).1, 0))
      rw [scheduleLiftDeriv_inv_eq_sl2Inv]
      apply Prod.ext
      · simp [sl2Inv, scheduleLiftDeriv, matApp]
      · simp [sl2Inv, scheduleLiftDeriv, matApp, c_k, hzj_fst]; ring
    rw [hU_eq] at hprod
    refine hprod.congr fun n => ?_
    dsimp only [scheduleLiftPast, scheduleLiftInv]
    rw [hj_eq]
    change (((w_n n).2 - w.2) / ρ_seq n,
      2 * (((w_n n).2 - w.2) / ρ_seq n) +
        (((A_seq n - A) / ρ_seq n) * c_k) * Real.sin (w_n n).2 +
        (A * c_k) * ((Real.sin (w_n n).2 - Real.sin w.2) / ρ_seq n) -
        (((w_n n).1 - w.1) / ρ_seq n)) =
      (ρ_seq n)⁻¹ • (((w_n n).2, 2 * (w_n n).2 + A_seq n * c_k * Real.sin (w_n n).2 - (w_n n).1) -
        (w.2, 2 * w.2 + A * c_k * Real.sin w.2 - w.1))
    apply Prod.ext
    · simp [inv_mul_eq_div]
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, inv_mul_eq_div]
      have hρ0 : ρ_seq n ≠ 0 := hρ_ne n
      field_simp [hρ0]; ring

/-- Complete `R23` Part 3 theorem: absolute convergence and linearity of `scheduleSignedSecant`,
Lipschitz dependence of `(e_x, c_x)` on `{mCutOf ≤ M}`, and signed secant convergence
`det2 e_x (e_seq n) / ρ_seq n → scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V a`. -/
theorem past_lipschitz_and_secant_part3 {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0) :
    ∀ (k M : ℕ) (A : ℝ) (i₀ : Fin d.period) (z_lift E Y : ℝ × ℝ) (χ : ℝ)
      (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
      (x : ℝ) (e_x : ℝ × ℝ) (χ_x : ℝ),
      0 < A → x ∈ Icc (-R) R →
      IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ →
      (B_fam A).det * det2 E Y = 1 →
      chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k →
      IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x →
      (B_fam A).det * det2 e_x (deriv (C.Γ 0) x) = 1 →
      (∀ (V : ℝ × ℝ) (a : ℝ),
        Summable (scheduleSecantTerm A d i₀.val (C.Γ 0 x) e_x V a)) ∧
      (∀ (V₁ V₂ : ℝ × ℝ) (a₁ a₂ c₁ c₂ : ℝ),
        scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x (c₁ • V₁ + c₂ • V₂) (c₁ * a₁ + c₂ * a₂) =
          c₁ * scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V₁ a₁ +
            c₂ * scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V₂ a₂) ∧
      (mCutOf d R hB_ana hB_det ((A, i₀, z_lift, E, Y), x) ≤ M →
        ∀ (A' : ℝ) (z_lift' E' Y' : ℝ × ℝ) (χ' : ℝ)
          (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
          (x' : ℝ) (e_x' : ℝ × ℝ) (χ_x' : ℝ),
          0 < A' → x' ∈ Icc (-R) R →
          IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ' →
          (B_fam A').det * det2 E' Y' = 1 →
          chartIdxOf d R hB_ana hB_det (A', i₀, z_lift', E', Y') = k →
          mCutOf d R hB_ana hB_det ((A', i₀, z_lift', E', Y'), x') ≤ M →
          IsScheduleRegular A' d (i₀, radianLiftProj (C'.Γ 0 x')) e_x' (deriv (C'.Γ 0) x') χ_x' →
          (B_fam A').det * det2 e_x' (deriv (C'.Γ 0) x') = 1 →
          let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
          let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
          let d_arg : ℝ := |A' - A| + norm2 (z_lift' - z_lift) +
            norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂) + |x' - x|
          norm2 (e_x' - e_x) ≤ pastLipOf d R hB_ana hB_det k M * d_arg ∧
          |(B_fam A').det * det2 (curveCompSeq (B_fam A') C' 0 x') e_x' -
              (B_fam A).det * det2 (curveCompSeq (B_fam A) C 0 x) e_x| ≤
            pastLipOf d R hB_ana hB_det k M * d_arg) ∧
      (mCutOf d R hB_ana hB_det ((A, i₀, z_lift, E, Y), x) ≤ M →
        ∀ (A_seq : ℕ → ℝ) (z_seq E_seq Y_seq : ℕ → ℝ × ℝ) (χ_seq : ℕ → ℝ)
          (C_seq : ∀ n, CanonicalStableCurve (A_seq n) d i₀.val (z_seq n)
            (E_seq n) (Y_seq n) (B_fam (A_seq n)).det)
          (x_seq ρ_seq : ℕ → ℝ) (e_seq : ℕ → ℝ × ℝ) (χx_seq : ℕ → ℝ)
          (V : ℝ × ℝ) (a : ℝ) (K_lip : ℝ),
          (∀ n, 0 < A_seq n ∧ x_seq n ∈ Icc (-R) R ∧ ρ_seq n ≠ 0 ∧
            IsScheduleRegular (A_seq n) d (i₀, radianLiftProj (z_seq n))
              (E_seq n) (Y_seq n) (χ_seq n) ∧
            (B_fam (A_seq n)).det * det2 (E_seq n) (Y_seq n) = 1 ∧
            chartIdxOf d R hB_ana hB_det (A_seq n, i₀, z_seq n, E_seq n, Y_seq n) = k ∧
            mCutOf d R hB_ana hB_det ((A_seq n, i₀, z_seq n, E_seq n, Y_seq n), x_seq n) ≤ M ∧
            IsScheduleRegular (A_seq n) d (i₀, radianLiftProj ((C_seq n).Γ 0 (x_seq n)))
              (e_seq n) (deriv ((C_seq n).Γ 0) (x_seq n)) (χx_seq n) ∧
            (B_fam (A_seq n)).det * det2 (e_seq n) (deriv ((C_seq n).Γ 0) (x_seq n)) = 1 ∧
            let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
            let q₂n : ℝ × ℝ := (iteratedDeriv 2 (fun s => ((C_seq n).Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => ((C_seq n).Γ 0 s).2) 0)
            |A_seq n - A| + norm2 (z_seq n - z_lift) +
              norm2 (deriv ((C_seq n).Γ 0) 0 - deriv (C.Γ 0) 0) +
              norm2 (q₂n - q₂) + |x_seq n - x| ≤ K_lip * |ρ_seq n|) →
          Tendsto ρ_seq atTop (𝓝 0) →
          Tendsto (fun n => (ρ_seq n)⁻¹ • ((C_seq n).Γ 0 (x_seq n) - C.Γ 0 x))
            atTop (𝓝 V) →
          Tendsto (fun n => (A_seq n - A) / (A * ρ_seq n)) atTop (𝓝 a) →
          Tendsto (fun n => det2 e_x (e_seq n) / ρ_seq n) atTop
            (𝓝 (scheduleSignedSecant A d i₀.val (C.Γ 0 x) e_x V a))) := by
  intro k M A i₀ z_lift E Y χ C x e_x χ_x hA hx hreg hbr hidx hreg_x hbr_x
  obtain ⟨hW_sum, hW_lin⟩ := scheduleSignedSecant_summable_and_linear hA (hB_det A hA) hreg_x hbr_x
  refine ⟨hW_sum, hW_lin, ?_, ?_⟩
  · intro hm A' z_lift' E' Y' χ' C' x' e_x' χ_x' hA' hx' hreg' hbr' hidx' hm' hreg_x' hbr_x'
    exact (past_pair_term_and_lip hR hB_ana hB_det C C' hA hA' hreg hreg' hbr hbr'
      hidx hidx' hx hx' hreg_x hbr_x hreg_x' hbr_x' hm hm').2.2.2.2.2
  · intro hm A_seq z_seq E_seq Y_seq χ_seq C_seq x_seq ρ_seq e_seq χx_seq V a K_lip
      hseq hρ_lim hz_quot hA_quot
    have hρ_ne : ∀ n, ρ_seq n ≠ 0 := fun n => (hseq n).2.2.1
    -- Self-pair at `(C, C)` gives `0 < chi0OfChart k`, `0 ≤ S_M`, `0 ≤ pastLipOf`
    obtain ⟨hχ₀, hSM_nn, hLpast_nn, h_u1, h_u2, h_u3, h_u4⟩ :=
      past_pair_term_and_lip hR hB_ana hB_det C C hA hA hreg hreg hbr hbr
        hidx hidx hx hx hreg_x hbr_x hreg_x hbr_x hm hm
    clear h_u1 h_u2 h_u3 h_u4
    set S_M := ∑ i₁ ∈ Finset.range M, ∑ i₂ ∈ Finset.range M,
      pairPastTermConst d R hB_ana hB_det k i₁ i₂
    set r := Real.exp (-(45 / 100) * chi0OfChart k)
    have hr_nn : 0 ≤ r := Real.exp_nonneg _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let term_n : ℕ → ℕ → ℝ := fun n l =>
      let j : ℤ := -((l + 1 : ℕ) : ℤ)
      let zj := scheduleTwoSidedOrb A d i₀.val (C.Γ 0 x) j
      let zj' := scheduleTwoSidedOrb (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) j
      let c_l := d.entry (i₀.val + j).natAbs
      let δm := (A_seq n * c_l * Real.cos zj'.1 - A * c_l * Real.cos zj.1) *
        (scheduleVecPast (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) (e_seq n) (l + 1)).1
      det2 (scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l) (δm, 0)
    have hpair_n : ∀ n : ℕ,
        det2 e_x (e_seq n) = ∑' l : ℕ, term_n n l ∧
        (∀ l : ℕ, |term_n n l| ≤ S_M * (max K_lip 0 * |ρ_seq n|) * r ^ l) ∧
        norm2 (e_seq n - e_x) ≤ pastLipOf d R hB_ana hB_det k M * (max K_lip 0 * |ρ_seq n|) := by
      intro n
      obtain ⟨hAn, hxn, _, hreg_n, hbr_n, hidx_n, hm_n, hreg_xn, hbr_xn, hd_arg_n⟩ := hseq n
      obtain ⟨_, _, _, htel_n, htb_n, hel_n, _⟩ :=
        past_pair_term_and_lip hR hB_ana hB_det C (C_seq n) hA hAn hreg hreg_n hbr hbr_n
          hidx hidx_n hx hxn hreg_x hbr_x hreg_xn hbr_xn hm hm_n
      have hd_le : |A_seq n - A| + norm2 (z_seq n - z_lift) +
          norm2 (deriv ((C_seq n).Γ 0) 0 - deriv (C.Γ 0) 0) +
          norm2 ((iteratedDeriv 2 (fun s => ((C_seq n).Γ 0 s).1) 0,
            iteratedDeriv 2 (fun s => ((C_seq n).Γ 0 s).2) 0) -
            (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
              iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) +
          |x_seq n - x| ≤ max K_lip 0 * |ρ_seq n| :=
        hd_arg_n.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      refine ⟨htel_n, fun l => ?_, hel_n.trans (mul_le_mul_of_nonneg_left hd_le hLpast_nn)⟩
      exact (htb_n l).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd_le hSM_nn) (pow_nonneg hr_nn l))
    -- Pointwise convergence of `A_seq`, `(C_seq n).Γ 0 (x_seq n)`, and `e_seq`
    have hA_q : Tendsto (fun n => (A_seq n - A) / ρ_seq n) atTop (𝓝 (a * A)) := by
      have h := hA_quot.mul_const A
      exact h.congr fun n => by have hAne : A ≠ 0 := hA.ne'; field_simp [hAne]
    have hA_lim : Tendsto A_seq atTop (𝓝 A) :=
      (tendsto_sin_cos_diff_quot hρ_ne hρ_lim hA_q).1
    have hz_lim : Tendsto (fun n => (C_seq n).Γ 0 (x_seq n)) atTop (𝓝 (C.Γ 0 x)) := by
      have hz1_q : Tendsto (fun n => (((C_seq n).Γ 0 (x_seq n)).1 - (C.Γ 0 x).1) / ρ_seq n)
          atTop (𝓝 V.1) := by
        have h := continuous_fst.continuousAt.tendsto.comp hz_quot
        exact h.congr fun n => by simp [inv_mul_eq_div]
      have hz2_q : Tendsto (fun n => (((C_seq n).Γ 0 (x_seq n)).2 - (C.Γ 0 x).2) / ρ_seq n)
          atTop (𝓝 V.2) := by
        have h := continuous_snd.continuousAt.tendsto.comp hz_quot
        exact h.congr fun n => by simp [inv_mul_eq_div]
      exact (tendsto_sin_cos_diff_quot hρ_ne hρ_lim hz1_q).1.prodMk_nhds
        (tendsto_sin_cos_diff_quot hρ_ne hρ_lim hz2_q).1
    have he_lim : Tendsto e_seq atTop (𝓝 e_x) := by
      have hub : Tendsto (fun n => pastLipOf d R hB_ana hB_det k M * (max K_lip 0 * |ρ_seq n|))
          atTop (𝓝 0) := by
        simpa using (hρ_lim.abs.const_mul (max K_lip 0)).const_mul (pastLipOf d R hB_ana hB_det k M)
      have he1_sub : Tendsto (fun n => (e_seq n).1 - e_x.1) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => by
            rw [Real.norm_eq_abs]
            have h1 : |(e_seq n - e_x).1| ≤ norm2 (e_seq n - e_x) := by
              rw [norm2, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (e_seq n - e_x).2])
            exact h1.trans (hpair_n n).2.2) hub)
      have he2_sub : Tendsto (fun n => (e_seq n).2 - e_x.2) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => by
            rw [Real.norm_eq_abs]
            have h2 : |(e_seq n - e_x).2| ≤ norm2 (e_seq n - e_x) := by
              rw [norm2, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (e_seq n - e_x).1])
            exact h2.trans (hpair_n n).2.2) hub)
      have he1 : Tendsto (fun n => (e_seq n).1) atTop (𝓝 e_x.1) := by
        have h := he1_sub.add_const e_x.1; rw [zero_add] at h
        exact h.congr fun n => sub_add_cancel _ _
      have he2 : Tendsto (fun n => (e_seq n).2) atTop (𝓝 e_x.2) := by
        have h := he2_sub.add_const e_x.2; rw [zero_add] at h
        exact h.congr fun n => sub_add_cancel _ _
      exact he1.prodMk_nhds he2
    -- Apply dominated convergence to `f n l := term_n n l / ρ_seq n`
    let bound : ℕ → ℝ := fun l => (S_M * max K_lip 0) * r ^ l
    have hbound_sum : Summable bound :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    have hterm_lim : ∀ l : ℕ,
        Tendsto (fun n => term_n n l / ρ_seq n) atTop
          (𝓝 (scheduleSecantTerm A d i₀.val (C.Γ 0 x) e_x V a l)) := by
      intro l
      set j : ℤ := -((l + 1 : ℕ) : ℤ)
      set c_l : ℝ := d.entry (i₀.val + j).natAbs
      set zj := scheduleTwoSidedOrb A d i₀.val (C.Γ 0 x) j
      set ej := scheduleVecPast A d i₀.val (C.Γ 0 x) e_x (l + 1)
      set ej_next := scheduleVecPast A d i₀.val (C.Γ 0 x) e_x l
      set Vj := scheduleVarPast A d i₀.val (C.Γ 0 x) V a (l + 1)
      have horb_q := past_orbit_diff_quot_tendsto (d := d) hA i₀.val hρ_ne hρ_lim hz_quot hA_quot (l + 1)
      have hneg : j = Int.negSucc l := rfl
      have hzj_q1 : Tendsto (fun n =>
          ((scheduleTwoSidedOrb (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) j).1 - zj.1) /
            ρ_seq n) atTop (𝓝 Vj.1) := by
        have h := continuous_fst.continuousAt.tendsto.comp horb_q
        exact h.congr fun n => by
          dsimp only [zj, Function.comp_apply]
          rw [hneg]; simp [scheduleTwoSidedOrb, inv_mul_eq_div]
      obtain ⟨hzj1_lim, _, hcos_q⟩ := tendsto_sin_cos_diff_quot hρ_ne hρ_lim hzj_q1
      have hdm_q : Tendsto (fun n =>
          (A_seq n * c_l *
              Real.cos (scheduleTwoSidedOrb (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) j).1 -
            A * c_l * Real.cos zj.1) / ρ_seq n) atTop
          (𝓝 (((a * A) * c_l) * Real.cos zj.1 + (A * c_l) * (-Real.sin zj.1 * Vj.1))) := by
        have h := ((hA_q.mul_const c_l).mul
          (Real.continuous_cos.continuousAt.tendsto.comp hzj1_lim)).add
          (hcos_q.const_mul (A * c_l))
        refine h.congr fun n => ?_
        dsimp only [Function.comp_apply]
        have hρ0 : ρ_seq n ≠ 0 := hρ_ne n
        field_simp [hρ0]; ring
      have hej_lim : Tendsto (fun n =>
          (scheduleVecPast (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) (e_seq n) (l + 1)).1)
          atTop (𝓝 ej.1) := by
        have h1 : Tendsto (fun n : ℕ => (A_seq n, ((C_seq n).Γ 0 (x_seq n), e_seq n)))
            atTop (𝓝 (A, (C.Γ 0 x, e_x))) :=
          hA_lim.prodMk_nhds (hz_lim.prodMk_nhds he_lim)
        have h2 := (continuous_scheduleVecPast_joint d i₀.val (l + 1)).continuousAt.tendsto.comp h1
        have h3 := continuous_fst.continuousAt.tendsto.comp h2
        exact h3.congr fun _ => rfl
      have hprod := (hdm_q.mul hej_lim).const_mul (-ej_next.2)
      have hsec_eq : -ej_next.2 *
          ((((a * A) * c_l) * Real.cos zj.1 + (A * c_l) * (-Real.sin zj.1 * Vj.1)) * ej.1) =
          scheduleSecantTerm A d i₀.val (C.Γ 0 x) e_x V a l := by
        dsimp only [scheduleSecantTerm, scheduleLiftDeriv2, det2]
        change -ej_next.2 *
            ((((a * A) * c_l) * Real.cos zj.1 + (A * c_l) * (-Real.sin zj.1 * Vj.1)) * ej.1) =
          ej_next.1 * ((0 : ℝ) + 0) -
            ej_next.2 * (-(A * c_l * Real.sin zj.1 * Vj.1 * ej.1) +
              a * A * c_l * Real.cos zj.1 * ej.1)
        ring
      rw [hsec_eq] at hprod
      refine hprod.congr fun n => ?_
      dsimp only [term_n, det2]
      have hρ0 : ρ_seq n ≠ 0 := hρ_ne n
      change -ej_next.2 *
          (((A_seq n * c_l *
                Real.cos (scheduleTwoSidedOrb (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) j).1 -
              A * c_l * Real.cos zj.1) / ρ_seq n) *
            (scheduleVecPast (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) (e_seq n) (l + 1)).1) =
        (ej_next.1 * 0 - ej_next.2 *
          ((A_seq n * c_l *
                Real.cos (scheduleTwoSidedOrb (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) j).1 -
              A * c_l * Real.cos zj.1) *
            (scheduleVecPast (A_seq n) d i₀.val ((C_seq n).Γ 0 (x_seq n)) (e_seq n) (l + 1)).1)) /
          ρ_seq n
      field_simp [hρ0]; ring
    have hdom_all : ∀ᶠ n in atTop, ∀ l, ‖term_n n l / ρ_seq n‖ ≤ bound l := by
      refine Eventually.of_forall fun n l => ?_
      rw [Real.norm_eq_abs, abs_div]
      have hρ_pos : 0 < |ρ_seq n| := abs_pos.mpr (hρ_ne n)
      calc |term_n n l| / |ρ_seq n|
          ≤ (S_M * (max K_lip 0 * |ρ_seq n|) * r ^ l) / |ρ_seq n| :=
            div_le_div_of_nonneg_right ((hpair_n n).2.1 l) hρ_pos.le
        _ = bound l := by
            dsimp [bound]
            have hne : |ρ_seq n| ≠ 0 := hρ_pos.ne'
            field_simp [hne]
    have htsum := tendsto_tsum_of_dominated_convergence
      (f := fun n l => term_n n l / ρ_seq n)
      (g := scheduleSecantTerm A d i₀.val (C.Γ 0 x) e_x V a)
      hbound_sum hterm_lim hdom_all
    rw [scheduleSignedSecant]
    refine htsum.congr fun n => ?_
    rw [tsum_div_const, ← (hpair_n n).1]

end SmallParameterStandardMap.Rigidity.R23
