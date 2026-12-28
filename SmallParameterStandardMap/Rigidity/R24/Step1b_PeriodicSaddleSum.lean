module

public import SmallParameterStandardMap.Rigidity.R24.Step1a2_ScaleVStarAndUnique
public import SmallParameterStandardMap.Rigidity.R24.Step1b1_PeriodicSpectralDecomp
public import SmallParameterStandardMap.Rigidity.R08
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Track 5 (`R24`, Stage 1b2): Nonzero Periodic Saddle Sum of `scaleResp`

Proves `periodic_sum_scaleResp_ne_zero` (`R24` L42–47): for `A > 0` outside `D_exc_1_R08 γ hγ`
and any periodic saddle return `(scheduleMap A d)^[n] p_tor = p_tor` with `d.period ∣ n` and
`2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace|`,
`∑ j ∈ Finset.range n, scaleResp A d ((scheduleMap A d)^[j] p_tor) ≠ 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

/-! ### 1. Differentiating along a holomorphic saddle branch -/

private lemma differentiableAt_real_of_analyticAt_complex {fC : ℂ → ℂ} {fR : ℝ → ℝ} {A : ℝ}
    (hAn : AnalyticAt ℂ fC (A : ℂ)) (hEq : ∀ᶠ (u : ℝ) in 𝓝 A, fC (u : ℂ) = (fR u : ℂ)) :
    DifferentiableAt ℝ fR A := by
  have h1 : DifferentiableAt ℝ (fun u : ℝ => (fC (u : ℂ)).re) A := by
    have hC : DifferentiableAt ℝ fC (A : ℂ) := hAn.differentiableAt.restrictScalars ℝ
    exact Complex.reCLM.differentiableAt.comp A (hC.comp A Complex.ofRealCLM.differentiableAt)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hEq] with u hu
  rw [hu, Complex.ofReal_re]

private lemma scheduleLiftIter_add_period_shift (u : ℝ) (d : SineSchedule) (i₀ n : ℕ)
    (hper_dvd : d.period ∣ n) (z : ℝ × ℝ) (k_q k_p : ℤ)
    (hper : scheduleLiftIter u d i₀ n z = (z.1 + k_q * (2 * Real.pi), z.2 + k_p * (2 * Real.pi)))
    (j : ℕ) :
    scheduleLiftIter u d i₀ (j + n) z =
      ((scheduleLiftIter u d i₀ j z).1 + ((k_q + (j : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi),
       (scheduleLiftIter u d i₀ j z).2 + ((k_p + (j : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi)) := by
  induction j with
  | zero => simpa [scheduleLiftIter] using hper
  | succ j ih =>
    have hstep : scheduleLiftIter u d i₀ (j + 1 + n) z =
        scheduleLift u d ((i₀ : ℤ) + (j + n : ℕ)) (scheduleLiftIter u d i₀ (j + n) z) := by
      rw [show j + 1 + n = (j + n) + 1 by omega]; rfl
    rw [hstep, ih]
    have hd_eq : d.entry ((i₀ : ℤ) + (j + n : ℕ)).natAbs = d.entry ((i₀ : ℤ) + (j : ℕ)).natAbs := by
      have h1 : ((i₀ : ℤ) + (j + n : ℕ)).natAbs = i₀ + j + n := by omega
      have h2 : ((i₀ : ℤ) + (j : ℕ)).natAbs = i₀ + j := by omega
      rw [h1, h2]
      obtain ⟨m, rfl⟩ := hper_dvd
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ =>
        simp only [SineSchedule.period, SineSchedule.entry] at *
        have : (i₀ + j + 2 * m) % 2 = (i₀ + j) % 2 := by omega
        simp [this]
    set m_q : ℤ := k_q + (j : ℤ) * (k_q - k_p)
    have hsin : Real.sin ((scheduleLiftIter u d i₀ j z).1 + (m_q : ℝ) * (2 * Real.pi)) =
        Real.sin (scheduleLiftIter u d i₀ j z).1 := by
      simpa [mul_comm (m_q : ℝ) (2 * Real.pi)] using Real.sin_add_int_mul_two_pi _ m_q
    change scheduleLift u d ((i₀ : ℤ) + (j + n : ℕ)) _ = _
    unfold scheduleLift
    rw [hd_eq, hsin]
    refine Prod.ext ?_ ?_
    · change 2 * ((scheduleLiftIter u d i₀ j z).1 + (m_q : ℝ) * (2 * Real.pi)) + _ -
        ((scheduleLiftIter u d i₀ j z).2 + ((k_p + (j : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi)) =
        (2 * (scheduleLiftIter u d i₀ j z).1 +
          u * d.entry ((i₀ : ℤ) + (j : ℕ)).natAbs * Real.sin (scheduleLiftIter u d i₀ j z).1 -
          (scheduleLiftIter u d i₀ j z).2) +
        ((k_q + ((j + 1 : ℕ) : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi)
      dsimp only [m_q]; push_cast; ring
    · change (scheduleLiftIter u d i₀ j z).1 + (m_q : ℝ) * (2 * Real.pi) =
        (scheduleLiftIter u d i₀ j z).1 +
          ((k_p + ((j + 1 : ℕ) : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi)
      dsimp only [m_q]; push_cast; ring

private lemma deriv_mul_matrix_entry {A : ℝ}
    {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ r s, DifferentiableAt ℝ (fun u => M u r s) A)
    (hN : ∀ r s, DifferentiableAt ℝ (fun u => N u r s) A) (r s : Fin 2) :
    deriv (fun u => (M u * N u) r s) A =
      ((Matrix.of fun a b => deriv (fun u => M u a b) A) * N A +
       M A * (Matrix.of fun a b => deriv (fun u => N u a b) A)) r s := by
  have heq : (fun u => (M u * N u) r s) = fun u =>
      M u r 0 * N u 0 s + M u r 1 * N u 1 s := funext fun u => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  have hd0 : HasDerivAt (fun u => M u r 0 * N u 0 s)
      (deriv (fun u => M u r 0) A * N A 0 s + M A r 0 * deriv (fun u => N u 0 s) A) A :=
    (hM r 0).hasDerivAt.mul (hN 0 s).hasDerivAt
  have hd1 : HasDerivAt (fun u => M u r 1 * N u 1 s)
      (deriv (fun u => M u r 1) A * N A 1 s + M A r 1 * deriv (fun u => N u 1 s) A) A :=
    (hM r 1).hasDerivAt.mul (hN 1 s).hasDerivAt
  have hd_add : HasDerivAt (fun u => M u r 0 * N u 0 s + M u r 1 * N u 1 s)
      ((deriv (fun u => M u r 0) A * N A 0 s + M A r 0 * deriv (fun u => N u 0 s) A) +
       (deriv (fun u => M u r 1) A * N A 1 s + M A r 1 * deriv (fun u => N u 1 s) A)) A :=
    hd0.add hd1
  rw [hd_add.deriv]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  ring

private lemma trace_adjugate_mul_deriv_eq_zero {A : ℝ}
    {T : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ r s, DifferentiableAt ℝ (fun u => T u r s) A)
    (hdet : ∀ u, (T u).det = 1) :
    (Matrix.adjugate (T A) * (Matrix.of fun r s => deriv (fun u => T u r s) A)).trace = 0 := by
  have hfn : (fun u => T u 0 0 * T u 1 1 - T u 0 1 * T u 1 0) = fun _ => (1 : ℝ) := funext fun u => by
    rw [← Matrix.det_fin_two]; exact hdet u
  have hd : HasDerivAt (fun u => T u 0 0 * T u 1 1 - T u 0 1 * T u 1 0)
      ((deriv (fun u => T u 0 0) A * T A 1 1 + T A 0 0 * deriv (fun u => T u 1 1) A) -
       (deriv (fun u => T u 0 1) A * T A 1 0 + T A 0 1 * deriv (fun u => T u 1 0) A)) A :=
    ((hT 0 0).hasDerivAt.mul (hT 1 1).hasDerivAt).sub ((hT 0 1).hasDerivAt.mul (hT 1 0).hasDerivAt)
  have hd0 : deriv (fun u => T u 0 0 * T u 1 1 - T u 0 1 * T u 1 0) A = 0 := by
    rw [hfn, deriv_const]
  have heq := hd.deriv.symm.trans hd0
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linarith

/-! ### 3. Main Theorem: Nonzero periodic saddle sum of `scaleResp` -/

theorem periodic_sum_scaleResp_ne_zero {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ} (hA : 0 < A)
    (hnot : A ∉ D_exc_1_R08 γ hγ)
    {i₀ : Fin d.period} {p_lift : ℝ × ℝ} {n : ℕ} (hn : 0 < n) (hper_dvd : d.period ∣ n)
    (hper_tor : (scheduleMap A d)^[n] (i₀, radianLiftProj p_lift) = (i₀, radianLiftProj p_lift))
    (hhyp : 2 < |(scheduleLiftDerivIter A d i₀.val n p_lift).trace|) :
    ∑ j ∈ Finset.range n, scaleResp A d ((scheduleMap A d)^[j] (i₀, radianLiftProj p_lift)) ≠ 0 := by
  set p_tor := (i₀, radianLiftProj p_lift)
  -- Step 1: Spectral decomposition and regularity of `p_tor`
  obtain ⟨hp_reg, σ, hsig_pos, hsig_lt1, hM_spec⟩ :=
    periodic_saddle_spectral_decomp hn hper_tor hhyp
  -- Step 2: Lift periodicity and holomorphic saddle branch `b`
  have hproj_per : radianLiftProj (scheduleLiftIter A d i₀.val n p_lift) = radianLiftProj p_lift := by
    have h := congrArg Prod.snd ((scheduleLiftIter_proj A d i₀ n p_lift).symm.trans hper_tor)
    exact h
  have hq_eq := congrArg Prod.fst hproj_per
  have hp_eq := congrArg Prod.snd hproj_per
  dsimp only [radianLiftProj] at hq_eq hp_eq
  rw [QuotientAddGroup.eq] at hq_eq hp_eq
  obtain ⟨k_q', hk_q'⟩ := hq_eq
  obtain ⟨k_p', hk_p'⟩ := hp_eq
  set k_q : ℤ := -k_q'
  set k_p : ℤ := -k_p'
  have hper_lift : scheduleLiftIter A d i₀.val n p_lift =
      (p_lift.1 + k_q * (2 * Real.pi), p_lift.2 + k_p * (2 * Real.pi)) := by
    refine Prod.ext ?_ ?_
    · dsimp only [k_q]; simp only [zsmul_eq_mul] at hk_q'; push_cast; linarith
    · dsimp only [k_p]; simp only [zsmul_eq_mul] at hk_p'; push_cast; linarith
  obtain ⟨b, hbA, hbi₀, hbn, hbkq, hbkp, hbzR⟩ :=
    exists_holomorphic_saddle_branch d A hA i₀ p_lift n hn hper_dvd k_q k_p hper_lift hhyp
  have hA_Ioo : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) := by
    rw [hbA]; exact ⟨by linarith [b.hr], by linarith [b.hr]⟩
  have hderiv_tr_ne : deriv b.rTrace A ≠ 0 :=
    D_exc_1_R08_deriv_ne_zero hγ hd b hA hnot hA_Ioo
  -- Step 3: Orbit functions `q_j(u)` and matrix functions `T_k(u)` along `b.zR`
  let q_fn : ℕ → ℝ → ℝ × ℝ := fun j u => scheduleLiftIter u d i₀.val j (b.zR u)
  let M_fn : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j u => scheduleLiftDeriv u d ((i₀.val : ℤ) + (j : ℕ)) (q_fn j u)
  let T_fn : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k u => scheduleLiftDerivIter u d i₀.val k (b.zR u)
  have hIoo_nhds : Ioo (b.A₀ - b.r) (b.A₀ + b.r) ∈ 𝓝 A := Ioo_mem_nhds hA_Ioo.1 hA_Ioo.2
  have hq_diff : ∀ j : ℕ, DifferentiableAt ℝ (fun u => (q_fn j u).1) A ∧
      DifferentiableAt ℝ (fun u => (q_fn j u).2) A := fun j => by
    have hball : (A : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by
      rw [hbA]; exact Metric.mem_ball_self b.hr
    have han := b.cIter_analyticAt j hball
    rw [hbi₀] at han
    refine ⟨differentiableAt_real_of_analyticAt_complex han.1 ?_,
      differentiableAt_real_of_analyticAt_complex han.2 ?_⟩
    · filter_upwards [hIoo_nhds] with u hu
      dsimp only [q_fn]; rw [b.zC_eq_ofReal hu, cScheduleLiftIter_ofReal]
    · filter_upwards [hIoo_nhds] with u hu
      dsimp only [q_fn]; rw [b.zC_eq_ofReal hu, cScheduleLiftIter_ofReal]
  have hq_at_A : ∀ j : ℕ, q_fn j A = scheduleLiftIter A d i₀.val j p_lift := fun j => by
    dsimp only [q_fn]; rw [hbzR]
  have hq_proj : ∀ j : ℕ, (⟨(i₀.val + j) % d.period, Nat.mod_lt _ d.period_pos⟩,
      radianLiftProj (q_fn j A)) = (scheduleMap A d)^[j] p_tor := fun j => by
    rw [hq_at_A j, scheduleLiftIter_proj A d i₀ j p_lift]
  have hq_per_u : ∀ u ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r),
      scheduleLiftIter u d i₀.val n (b.zR u) =
        ((b.zR u).1 + k_q * (2 * Real.pi), (b.zR u).2 + k_p * (2 * Real.pi)) := fun u hu => by
    have huball : (u : ℂ) ∈ Metric.ball (b.A₀ : ℂ) b.r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hperC := b.h_per (u : ℂ) huball
    rw [hbi₀, hbn, hbkq, hbkp, b.zC_eq_ofReal hu, cScheduleLiftIter_ofReal] at hperC
    refine Prod.ext ?_ ?_
    · have h1 := congrArg (fun p : ℂ × ℂ => p.1.re) hperC; simpa using h1
    · have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hperC; simpa using h2
  -- Step 4: Logarithmic orbit derivative `W j` satisfies the inhomogeneous recurrence & is `n`-periodic
  let W : ℕ → ℝ × ℝ := fun j =>
    (A * deriv (fun u => (q_fn j u).1) A, A * deriv (fun u => (q_fn j u).2) A)
  have hW_per : ∀ j : ℕ, W (j + n) = W j := fun j => by
    have h1 : (fun u => (q_fn (j + n) u).1) =ᶠ[𝓝 A]
        fun u => (q_fn j u).1 + ((k_q + (j : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi) := by
      filter_upwards [hIoo_nhds] with u hu
      exact congrArg Prod.fst (scheduleLiftIter_add_period_shift u d i₀.val n hper_dvd (b.zR u) k_q k_p (hq_per_u u hu) j)
    have h2 : (fun u => (q_fn (j + n) u).2) =ᶠ[𝓝 A]
        fun u => (q_fn j u).2 + ((k_p + (j : ℤ) * (k_q - k_p) : ℤ) : ℝ) * (2 * Real.pi) := by
      filter_upwards [hIoo_nhds] with u hu
      exact congrArg Prod.snd (scheduleLiftIter_add_period_shift u d i₀.val n hper_dvd (b.zR u) k_q k_p (hq_per_u u hu) j)
    refine Prod.ext ?_ ?_
    · dsimp only [W]; rw [h1.deriv_eq, ((hq_diff j).1.hasDerivAt.add_const _).deriv]
    · dsimp only [W]; rw [h2.deriv_eq, ((hq_diff j).2.hasDerivAt.add_const _).deriv]
  have hW_rec : ∀ j : ℕ,
      W (j + 1) = matApp (scheduleDerivMat A d ((scheduleMap A d)^[j] p_tor)) (W j) +
        scaleForcing A d ((scheduleMap A d)^[j] p_tor) := fun j => by
    have hd1 : HasDerivAt (fun u => (q_fn (j + 1) u).1)
        (2 * deriv (fun u => (q_fn j u).1) A +
          (1 * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.sin (q_fn j A).1 +
            A * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs *
              (Real.cos (q_fn j A).1 * deriv (fun u => (q_fn j u).1) A)) -
          deriv (fun u => (q_fn j u).2) A) A := by
      have hsin : HasDerivAt (fun u => Real.sin (q_fn j u).1)
          (Real.cos (q_fn j A).1 * deriv (fun u => (q_fn j u).1) A) A := by
        simpa [mul_comm] using (hq_diff j).1.hasDerivAt.sin
      have hterm : HasDerivAt (fun u => u * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.sin (q_fn j u).1)
          (1 * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.sin (q_fn j A).1 +
            A * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs *
              (Real.cos (q_fn j A).1 * deriv (fun u => (q_fn j u).1) A)) A :=
        ((hasDerivAt_id A).mul_const (d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs)).mul hsin
      exact (((hq_diff j).1.hasDerivAt.const_mul 2).add hterm).sub (hq_diff j).2.hasDerivAt
    have hd2 : deriv (fun u => (q_fn (j + 1) u).2) A = deriv (fun u => (q_fn j u).1) A := rfl
    have hdm : scheduleDerivMat A d ((scheduleMap A d)^[j] p_tor) = M_fn j A := by
      rw [← hq_proj j]; unfold scheduleDerivMat M_fn scheduleLiftDeriv
      have hmod : d.entry ((i₀.val + j) % d.period) = d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs := by
        rw [show ((i₀.val : ℤ) + (j : ℕ)).natAbs = i₀.val + j by omega]
        cases d with
        | constant => simp [SineSchedule.entry]
        | alternating γ => simp [SineSchedule.period, SineSchedule.entry]
      have hcos : cosRad (radianLiftProj (q_fn j A)).1 = Real.cos (q_fn j A).1 := rfl
      rw [hmod, hcos]
    have hsf : scaleForcing A d ((scheduleMap A d)^[j] p_tor) =
        (A * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.sin (q_fn j A).1, 0) := by
      rw [← hq_proj j]; unfold scaleForcing
      have hmod : d.entry ((i₀.val + j) % d.period) = d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs := by
        rw [show ((i₀.val : ℤ) + (j : ℕ)).natAbs = i₀.val + j by omega]
        cases d with
        | constant => simp [SineSchedule.entry]
        | alternating γ => simp [SineSchedule.period, SineSchedule.entry]
      have hsin : sineRad (radianLiftProj (q_fn j A)).1 = Real.sin (q_fn j A).1 := rfl
      rw [hmod, hsin]
    rw [hdm, hsf]
    refine Prod.ext ?_ ?_
    · dsimp only [W, M_fn, scheduleLiftDeriv, matApp]
      rw [hd1.deriv]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Prod.fst_add]
      ring
    · dsimp only [W, M_fn, scheduleLiftDeriv, matApp]
      rw [hd2]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Prod.snd_add]
      ring
  -- Extend `W` periodically to `ℤ` and identify with `scaleVStar` via `subexp_inhomog_unique`
  let W_Z : ℤ → ℝ × ℝ := fun j => W (j % (n : ℤ)).toNat
  have hW_Z_nat : ∀ k : ℕ, W_Z (k : ℤ) = W k := fun k => by
    dsimp only [W_Z]
    have hmod_eq : ((k : ℤ) % (n : ℤ)).toNat = k % n := by omega
    rw [hmod_eq]
    have hper_mul : ∀ q r : ℕ, W (r + q * n) = W r := fun q r => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hW_per, ih]
    have := hper_mul (k / n) (k % n)
    rw [add_comm, mul_comm, Nat.div_add_mod] at this
    exact this.symm
  have horb_per : ∀ j : ℤ, orbitAt A d p_tor j = (scheduleMap A d)^[(j % (n : ℤ)).toNat] p_tor := fun j => by
    have hper_z : ∀ k : ℤ, orbitAt A d p_tor (k + (n : ℤ)) = orbitAt A d p_tor k := fun k => by
      rw [add_comm, orbitAt_add, show orbitAt A d p_tor (n : ℤ) = (scheduleMap A d)^[n] p_tor by simp [orbitAt], hper_tor]
    have hper_mul : ∀ q : ℤ, ∀ r : ℤ, orbitAt A d p_tor (r + q * (n : ℤ)) = orbitAt A d p_tor r := fun q r => by
      induction q using Int.induction_on with
      | zero => simp
      | succ q ih =>
        rw [show r + ((q : ℤ) + 1) * (n : ℤ) = (r + (q : ℤ) * (n : ℤ)) + (n : ℤ) by ring, hper_z, ih]
      | pred q ih =>
        have h1 := hper_z (r + (-(q : ℤ) - 1) * (n : ℤ))
        rw [show r + (-(q : ℤ) - 1) * (n : ℤ) + (n : ℤ) = r + -(q : ℤ) * (n : ℤ) by ring] at h1
        exact h1.symm.trans ih
    have hdiv : j = j % (n : ℤ) + (j / (n : ℤ)) * (n : ℤ) := by
      have h1 := Int.emod_add_mul_ediv j (n : ℤ); linarith
    have hnn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (Int.natCast_ne_zero.mpr hn.ne')
    conv_lhs => rw [hdiv, hper_mul]
    simp only [orbitAt, hnn, ↓reduceIte]
  have hW_eq_VStar : ∀ j : ℕ, W j = scaleVStar A d ((scheduleMap A d)^[j] p_tor) := by
    have hp_reg' : p_tor ∈ scheduleRegSet A d := hp_reg
    have huniq := subexp_inhomog_unique hp_reg' (W := W_Z)
      (fun j => by
        set r := (j % (n : ℤ)).toNat
        have hnn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (Int.natCast_ne_zero.mpr hn.ne')
        have hlt : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j (Int.natCast_pos.mpr hn)
        have hr_eq : (r : ℤ) = j % (n : ℤ) := Int.toNat_of_nonneg hnn
        have hr_lt : r < n := by omega
        have hmod1 : (j + 1) % (n : ℤ) = ((r + 1 : ℕ) : ℤ) % (n : ℤ) := by
          rw [Int.add_emod, ← hr_eq, Int.add_emod, Nat.cast_add, Nat.cast_one]; simp
        have hstep_mod : ((j + 1) % (n : ℤ)).toNat = (r + 1) % n := by
          rw [hmod1]; omega
        have hWZ1 : W_Z (j + 1) = W (r + 1) := by
          dsimp only [W_Z]; rw [hstep_mod]
          by_cases hlast : r + 1 < n
          · rw [Nat.mod_eq_of_lt hlast]
          · have hreq : r + 1 = n := by omega
            rw [hreq, Nat.mod_self]; simpa using (hW_per 0).symm
        rw [hWZ1, horb_per j]
        exact hW_rec r)
      (fun ε hε => by
        refine ⟨∑ r ∈ Finset.range n, norm2 (W r), fun j => ?_⟩
        have hnn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (Int.natCast_ne_zero.mpr hn.ne')
        have hlt : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j (Int.natCast_pos.mpr hn)
        have hr_lt : (j % (n : ℤ)).toNat < n := by omega
        have hle : norm2 (W_Z j) ≤ ∑ r ∈ Finset.range n, norm2 (W r) := by
          dsimp only [W_Z]
          exact Finset.single_le_sum (f := fun r => norm2 (W r)) (fun _ _ => norm2_nonneg' _)
            (Finset.mem_range.mpr hr_lt)
        have hexp : 1 ≤ Real.exp (ε * |(j : ℝ)|) := Real.one_le_exp (by positivity)
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range n, norm2 (W r) :=
          Finset.sum_nonneg fun _ _ => norm2_nonneg' _
        calc norm2 (W_Z j) ≤ (∑ r ∈ Finset.range n, norm2 (W r)) * 1 := by linarith
          _ ≤ (∑ r ∈ Finset.range n, norm2 (W r)) * Real.exp (ε * |(j : ℝ)|) :=
              mul_le_mul_of_nonneg_left hexp hsum_nn)
    intro j
    rw [← hW_Z_nat j, huniq (j : ℤ)]
    simp [orbitAt]
  -- Step 5: Differentiate `T_fn k u` and telescope `adjugate (T_fn n A) * X_n`
  have hM_diff : ∀ j r s, DifferentiableAt ℝ (fun u => M_fn j u r s) A := fun j r s => by
    fin_cases r <;> fin_cases s
    · simp only [M_fn, scheduleLiftDeriv, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      exact (differentiableAt_const _).add
        (((differentiableAt_id.mul (differentiableAt_const _))).mul
          (Real.differentiableAt_cos.comp A (hq_diff j).1))
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have hT_diff : ∀ k r s, DifferentiableAt ℝ (fun u => T_fn k u r s) A := fun k => by
    induction k with
    | zero => intro r s; exact differentiableAt_const _
    | succ k ih =>
      intro r s
      have heq : (fun u => T_fn (k + 1) u r s) = fun u =>
          M_fn k u r 0 * T_fn k u 0 s + M_fn k u r 1 * T_fn k u 1 s := funext fun u => by
        simp [T_fn, M_fn, q_fn, scheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two]
      rw [heq]
      exact ((hM_diff k r 0).mul (ih 0 s)).add ((hM_diff k r 1).mul (ih 1 s))
  let B_mat : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => Matrix.of fun r s => A * deriv (fun u => M_fn j u r s) A
  let X_mat : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k => Matrix.of fun r s => A * deriv (fun u => T_fn k u r s) A
  have hB_eq : ∀ j : ℕ, B_mat j =
      !![scaleAlpha A d ((scheduleMap A d)^[j] p_tor) (W j), 0; 0, 0] := fun j => by
    ext r s; fin_cases r <;> fin_cases s
    · change A * deriv (fun u => M_fn j u 0 0) A = scaleAlpha A d ((scheduleMap A d)^[j] p_tor) (W j)
      have h00 : (fun u => M_fn j u 0 0) =
          fun u => 2 + u * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.cos (q_fn j u).1 :=
        funext fun u => by simp [M_fn, scheduleLiftDeriv]
      rw [h00]
      have hcos : HasDerivAt (fun u => Real.cos (q_fn j u).1)
          (-Real.sin (q_fn j A).1 * deriv (fun u => (q_fn j u).1) A) A := by
        simpa [mul_comm] using (hq_diff j).1.hasDerivAt.cos
      have hd : HasDerivAt (fun u => 2 + u * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.cos (q_fn j u).1)
          (1 * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs * Real.cos (q_fn j A).1 +
            A * d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs *
              (-Real.sin (q_fn j A).1 * deriv (fun u => (q_fn j u).1) A)) A := by
        have hmul := ((hasDerivAt_id A).mul_const (d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs)).mul hcos
        simpa using hmul.const_add (2 : ℝ)
      rw [hd.deriv, ← hq_proj j]
      unfold scaleAlpha
      have hmod : d.entry ((i₀.val + j) % d.period) = d.entry ((i₀.val : ℤ) + (j : ℕ)).natAbs := by
        rw [show ((i₀.val : ℤ) + (j : ℕ)).natAbs = i₀.val + j by omega]
        cases d with
        | constant => simp [SineSchedule.entry]
        | alternating γ => simp [SineSchedule.period, SineSchedule.entry]
      have hcosA : cosRad (radianLiftProj (q_fn j A)).1 = Real.cos (q_fn j A).1 := rfl
      have hsinA : sineRad (radianLiftProj (q_fn j A)).1 = Real.sin (q_fn j A).1 := rfl
      rw [hmod, hcosA, hsinA]; dsimp only [W]; ring
    · simp [B_mat, M_fn, scheduleLiftDeriv]
    · simp [B_mat, M_fn, scheduleLiftDeriv]
    · simp [B_mat, M_fn, scheduleLiftDeriv]
  have hT_det : ∀ k u, (T_fn k u).det = 1 := fun k u => by
    induction k with
    | zero => simp [T_fn, scheduleLiftDerivIter]
    | succ k ih =>
      rw [show T_fn (k + 1) u = M_fn k u * T_fn k u from rfl, Matrix.det_mul, ih, mul_one]
      simp [M_fn, scheduleLiftDeriv, Matrix.det_fin_two]
  have hM_det : ∀ j u, (M_fn j u).det = 1 := fun j u => by
    simp [M_fn, scheduleLiftDeriv, Matrix.det_fin_two]
  have hX_rec : ∀ k : ℕ, X_mat (k + 1) = B_mat k * T_fn k A + M_fn k A * X_mat k := fun k => by
    ext r s
    have hd := deriv_mul_matrix_entry (hM_diff k) (hT_diff k) r s
    change A * deriv (fun u => (M_fn k u * T_fn k u) r s) A = _
    rw [hd]
    simp only [B_mat, X_mat, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    ring
  have hT_tele : ∀ k : ℕ,
      Matrix.adjugate (T_fn k A) * X_mat k =
        ∑ j ∈ Finset.range k,
          Matrix.adjugate (T_fn j A) * (Matrix.adjugate (M_fn j A) * B_mat j) * T_fn j A := fun k => by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      ext r s; simp [X_mat, T_fn, scheduleLiftDerivIter]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, hX_rec k, Matrix.mul_add]
      have hadj_prod : Matrix.adjugate (T_fn (k + 1) A) =
          Matrix.adjugate (T_fn k A) * Matrix.adjugate (M_fn k A) := by
        rw [show T_fn (k + 1) A = M_fn k A * T_fn k A from rfl, Matrix.adjugate_mul_distrib]
      have hMM : Matrix.adjugate (M_fn k A) * M_fn k A = 1 := by
        rw [Matrix.adjugate_mul, hM_det k A, one_smul]
      rw [hadj_prod]
      have hterm1 : (Matrix.adjugate (T_fn k A) * Matrix.adjugate (M_fn k A)) * (B_mat k * T_fn k A) =
          Matrix.adjugate (T_fn k A) * (Matrix.adjugate (M_fn k A) * B_mat k) * T_fn k A := by
        simp only [Matrix.mul_assoc]
      have hterm2 : (Matrix.adjugate (T_fn k A) * Matrix.adjugate (M_fn k A)) * (M_fn k A * X_mat k) =
          Matrix.adjugate (T_fn k A) * X_mat k := by
        calc (Matrix.adjugate (T_fn k A) * Matrix.adjugate (M_fn k A)) * (M_fn k A * X_mat k)
            = Matrix.adjugate (T_fn k A) * ((Matrix.adjugate (M_fn k A) * M_fn k A) * X_mat k) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.adjugate (T_fn k A) * X_mat k := by rw [hMM, Matrix.one_mul]
      rw [hterm1, hterm2, add_comm]
  -- Step 6: Project onto `projMatS A d p_tor` and take trace
  have htr_proj : (projMatS A d p_tor * (Matrix.adjugate (T_fn n A) * X_mat n)).trace =
      ∑ j ∈ Finset.range n, scaleResp A d ((scheduleMap A d)^[j] p_tor) := by
    rw [hT_tele n, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hTk_eq : T_fn j A = cocycleStep A d p_tor 0 (j : ℤ) := by
      dsimp only [T_fn]; rw [hbzR, scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ j p_lift]
      simp [cocycleStep, orbitAt_zero, p_tor]
    have hconj : T_fn j A * projMatS A d p_tor * Matrix.adjugate (T_fn j A) =
        projMatS A d ((scheduleMap A d)^[j] p_tor) := by
      have hreg_j : (scheduleMap A d)^[j] p_tor ∈ scheduleRegSet A d := by
        simpa [orbitAt] using scheduleRegSet_orbitAt hp_reg (j : ℤ)
      have h1 : T_fn j A * projMatS A d p_tor =
          projMatAlong (matApp (T_fn j A) (unitU A d p_tor)) (matApp (T_fn j A) (unitS A d p_tor)) * T_fn j A :=
        cocycleStep_mul_projMatAlong (hT_det j A)
      have hcol_u : det2 (matApp (T_fn j A) (unitU A d p_tor)) (unitU A d ((scheduleMap A d)^[j] p_tor)) = 0 := by
        rw [hTk_eq]; simpa [orbitAt] using cocycleStep_unitU_collinear hp_reg 0 (j : ℤ)
      have hcol_s : det2 (matApp (T_fn j A) (unitS A d p_tor)) (unitS A d ((scheduleMap A d)^[j] p_tor)) = 0 := by
        rw [hTk_eq]; simpa [orbitAt] using cocycleStep_unitS_collinear hp_reg 0 (j : ℤ)
      have hu_ne : unitU A d ((scheduleMap A d)^[j] p_tor) ≠ 0 := fun h0 => by
        have := (unitU_unitS_spec hreg_j).1; rw [h0] at this; simp [norm2, normSq2] at this
      have hs_ne : unitS A d ((scheduleMap A d)^[j] p_tor) ≠ 0 := fun h0 => by
        have := (unitU_unitS_spec hreg_j).2.1; rw [h0] at this; simp [norm2, normSq2] at this
      obtain ⟨cu, hcu⟩ := exists_smul_of_det2_zero hu_ne hcol_u
      obtain ⟨cs, hcs⟩ := exists_smul_of_det2_zero hs_ne hcol_s
      have hdet_ne : det2 (matApp (T_fn j A) (unitU A d p_tor)) (matApp (T_fn j A) (unitS A d p_tor)) ≠ 0 := by
        rw [det2_matApp_eq, hT_det j A, one_mul]; exact (unitU_unitS_spec hp_reg).2.2.1
      have hcu_ne : cu ≠ 0 := fun h0 => hdet_ne (by rw [hcu, h0, zero_smul]; simp [det2])
      have hcs_ne : cs ≠ 0 := fun h0 => hdet_ne (by rw [hcs, h0, zero_smul]; simp [det2])
      have hproj_eq : projMatAlong (matApp (T_fn j A) (unitU A d p_tor)) (matApp (T_fn j A) (unitS A d p_tor)) =
          projMatS A d ((scheduleMap A d)^[j] p_tor) := by
        rw [hcu, hcs, projMatAlong_scale_invariant hcu_ne hcs_ne]; rfl
      rw [h1, hproj_eq, Matrix.mul_assoc, Matrix.mul_adjugate, hT_det j A, one_smul, Matrix.mul_one]
    have hcyc : (projMatS A d p_tor * (Matrix.adjugate (T_fn j A) * (Matrix.adjugate (M_fn j A) * B_mat j) * T_fn j A)).trace =
        (projMatS A d ((scheduleMap A d)^[j] p_tor) * (Matrix.adjugate (M_fn j A) * B_mat j)).trace := by
      rw [← hconj]
      calc (projMatS A d p_tor * (Matrix.adjugate (T_fn j A) * (Matrix.adjugate (M_fn j A) * B_mat j) * T_fn j A)).trace
          = ((projMatS A d p_tor * Matrix.adjugate (T_fn j A) * (Matrix.adjugate (M_fn j A) * B_mat j)) * T_fn j A).trace := by
              simp only [Matrix.mul_assoc]
        _ = (T_fn j A * (projMatS A d p_tor * Matrix.adjugate (T_fn j A) * (Matrix.adjugate (M_fn j A) * B_mat j))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((T_fn j A * projMatS A d p_tor * Matrix.adjugate (T_fn j A)) * (Matrix.adjugate (M_fn j A) * B_mat j)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, hB_eq j, hW_eq_VStar j]
    have hreg_j : (scheduleMap A d)^[j] p_tor ∈ scheduleRegSet A d := by
      simpa [orbitAt] using scheduleRegSet_orbitAt hp_reg (j : ℤ)
    unfold scaleResp; simp only [hreg_j, ↓reduceIte]
    simp only [M_fn, scheduleLiftDeriv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  -- Step 7: Combine `T_fn n A = σ⁻¹ • 1 + (σ - σ⁻¹) • projMatS` with `tr(adj T_n * X_n) = 0`
  have htr_adj0 : (Matrix.adjugate (T_fn n A) * X_mat n).trace = 0 := by
    have h0 := trace_adjugate_mul_deriv_eq_zero (hT_diff n) (hT_det n)
    have hX_smul : X_mat n = A • (Matrix.of fun r s => deriv (fun u => T_fn n u r s) A) := by
      ext r s; simp [X_mat]
    rw [hX_smul, Matrix.mul_smul, Matrix.trace_smul, h0, smul_zero]
  have htr_X_eq : (X_mat n).trace = A * deriv b.rTrace A := by
    have hr_eq : b.rTrace = fun u => T_fn n u 0 0 + T_fn n u 1 1 := funext fun u => by
      simp only [SaddleBranch.rTrace, T_fn, hbi₀, hbn, Matrix.trace_fin_two]
    have hd_tr : HasDerivAt (fun u => T_fn n u 0 0 + T_fn n u 1 1)
        (deriv (fun u => T_fn n u 0 0) A + deriv (fun u => T_fn n u 1 1) A) A :=
      (hT_diff n 0 0).hasDerivAt.add (hT_diff n 1 1).hasDerivAt
    rw [hr_eq, hd_tr.deriv]
    simp only [X_mat, Matrix.trace_fin_two, Matrix.of_apply]; ring
  have hTn_eq : T_fn n A = scheduleLiftDerivIter A d i₀.val n p_lift := by
    dsimp only [T_fn]; rw [hbzR]
  have hX_from_spec : (X_mat n).trace =
      (σ - σ⁻¹) * (projMatS A d p_tor * (Matrix.adjugate (T_fn n A) * X_mat n)).trace := by
    have hmul : T_fn n A * (Matrix.adjugate (T_fn n A) * X_mat n) = X_mat n := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, hT_det n A, one_smul, Matrix.one_mul]
    conv_lhs => rw [← hmul]; arg 1; arg 1; rw [hTn_eq, hM_spec]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_adj0, smul_zero, zero_add]
    rfl
  intro hsum0
  rw [htr_proj, hsum0, mul_zero] at hX_from_spec
  rw [htr_X_eq] at hX_from_spec
  exact mul_ne_zero hA.ne' hderiv_tr_ne hX_from_spec

end SmallParameterStandardMap.Rigidity.R24
