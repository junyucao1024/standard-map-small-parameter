module

public import SmallParameterStandardMap.Rigidity.R08.Step2b3a_GroupSharing
public import SmallParameterStandardMap.Rigidity.R08.Step2b3b_KicksAndOrbits
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

@[expose] public section

/-!
# Track 5 (`R08`, Stage 3a1, `≤ 600` lines): Holomorphic Saddle Branches via Complex IFT

1. Complexified scheduled sine lift `cScheduleLift`, `cScheduleLiftIter`, `cScheduleLiftDeriv`,
   `cScheduleLiftDerivIter` with exact real coincidence, conjugation equivariance, determinant `1`,
   `ContDiff ℂ ⊤`, and partial Fréchet derivative computation.
2. Explicit block-lower-triangular `ContinuousLinearEquiv` for `D(A, Φ(A, z))` whenever `tr M ≠ 2`.
3. **Complex IFT Continuation** (`exists_holomorphic_saddle_branch`, `R08` L93): yields a
   holomorphic, real-on-`ℝ`, locally unique `SaddleBranch d` around any real saddle periodic point.
4. Cyclic sine recurrence along any `SaddleBranch d`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open scoped Topology
open Filter Set

/-! ### 1. Complexified scheduled sine lift and Jacobian -/

section ComplexScheduledLift

def cScheduleLift (A : ℂ) (d : SineSchedule) (i : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (2 * z.1 + A * (d.entry i.natAbs : ℂ) * Complex.sin z.1 - z.2, z.1)
def cScheduleLiftIter (A : ℂ) (d : SineSchedule) (i₀ : ℤ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, z => z
  | n + 1, z => cScheduleLift A d (i₀ + n) (cScheduleLiftIter A d i₀ n z)
def cScheduleLiftDeriv (A : ℂ) (d : SineSchedule) (i : ℤ) (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 + A * (d.entry i.natAbs : ℂ) * Complex.cos z.1, -1; 1, 0]
def cScheduleLiftDerivIter (A : ℂ) (d : SineSchedule) (i₀ : ℤ) :
    ℕ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, z =>
    cScheduleLiftDeriv A d (i₀ + n) (cScheduleLiftIter A d i₀ n z) *
      cScheduleLiftDerivIter A d i₀ n z
def cMatApp (M : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
def cMatCLM (M : Matrix (Fin 2) (Fin 2) ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := cMatApp M
       map_add' := fun u v => by ext <;> simp [cMatApp] <;> ring
       map_smul' := fun c u => by ext <;> simp [cMatApp] <;> ring } : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))

lemma cMatApp_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) :
    cMatApp (M * N) v = cMatApp M (cMatApp N v) := by
  ext <;> simp [cMatApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma cScheduleLiftIter_ofReal (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℝ × ℝ) :
    cScheduleLiftIter (A : ℂ) d i₀ n ((z.1 : ℂ), (z.2 : ℂ)) =
      (((scheduleLiftIter A d i₀ n z).1 : ℂ), ((scheduleLiftIter A d i₀ n z).2 : ℂ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cScheduleLiftIter, scheduleLiftIter, ih, cScheduleLift, scheduleLift,
      Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]

lemma cScheduleLiftDerivIter_ofReal (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℝ × ℝ) :
    cScheduleLiftDerivIter (A : ℂ) d i₀ n ((z.1 : ℂ), (z.2 : ℂ)) =
      (scheduleLiftDerivIter A d i₀ n z).map Complex.ofReal := by
  induction n with
  | zero =>
    apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
      simp [cScheduleLiftDerivIter, scheduleLiftDerivIter]
  | succ n ih =>
    simp only [cScheduleLiftDerivIter, scheduleLiftDerivIter, ih, cScheduleLiftIter_ofReal]
    apply Matrix.ext; intro r s
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;>
      simp [cScheduleLiftDeriv, scheduleLiftDeriv, Complex.ofReal_cos]

lemma cScheduleLiftIter_conj (A : ℂ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℂ × ℂ) :
    cScheduleLiftIter (starRingEnd ℂ A) d i₀ n (starRingEnd ℂ z.1, starRingEnd ℂ z.2) =
      (starRingEnd ℂ (cScheduleLiftIter A d i₀ n z).1,
       starRingEnd ℂ (cScheduleLiftIter A d i₀ n z).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cScheduleLiftIter, ih, cScheduleLift, map_sub, map_add, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.sin_conj]

lemma cScheduleLiftDerivIter_det (A : ℂ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℂ × ℂ) :
    (cScheduleLiftDerivIter A d i₀ n z).det = 1 := by
  induction n with
  | zero => simp [cScheduleLiftDerivIter]
  | succ n ih =>
    rw [cScheduleLiftDerivIter, Matrix.det_mul, ih, mul_one, Matrix.det_fin_two]
    simp [cScheduleLiftDeriv]

lemma cScheduleLiftDerivIter_eq_matListProdF (A : ℂ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℂ × ℂ) :
    cScheduleLiftDerivIter A d i₀ n z =
      matListProdF (List.ofFn fun j : Fin n =>
        !![2 + A * (d.entry (i₀ + (n - 1 - j.val)).natAbs : ℂ) *
            Complex.cos (cScheduleLiftIter A d i₀ (n - 1 - j.val) z).1, -1; 1, 0]) := by
  induction n with
  | zero => simp [cScheduleLiftDerivIter, matListProdF]
  | succ n ih =>
    rw [cScheduleLiftDerivIter, ih, List.ofFn_succ, matListProdF]
    congr 1
    · simp [cScheduleLiftDeriv]
    · congr 1; congr 1; funext j
      have hsub : n + 1 - 1 - j.succ.val = n - 1 - j.val := by simp [Fin.val_succ]; omega
      have hsubZ : ((n + 1 : ℕ) : ℤ) - 1 - (j.succ.val : ℤ) = (n : ℤ) - 1 - (j.val : ℤ) := by
        simp [Fin.val_succ]; omega
      simp only [hsub, hsubZ]

lemma contDiff_cScheduleLiftIter (d : SineSchedule) (i₀ : ℤ) (n : ℕ) :
    ContDiff ℂ ⊤ (fun p : ℂ × (ℂ × ℂ) => cScheduleLiftIter p.1 d i₀ n p.2) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    have h1 := contDiff_fst.comp ih
    have h2 := contDiff_snd.comp ih
    have hsin := Complex.contDiff_sin.comp h1
    exact ((((contDiff_const.mul h1).add ((contDiff_fst.mul contDiff_const).mul hsin)).sub h2)).prodMk h1

lemma hasFDerivAt_cScheduleLiftIter_z (A : ℂ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℂ × ℂ) :
    HasFDerivAt (fun w : ℂ × ℂ => cScheduleLiftIter A d i₀ n w)
      (cMatCLM (cScheduleLiftDerivIter A d i₀ n z)) z := by
  induction n with
  | zero =>
    have hlin : cMatCLM (1 : Matrix (Fin 2) (Fin 2) ℂ) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; ext <;> simp [cMatCLM, cMatApp]
    rw [show (fun w : ℂ × ℂ => cScheduleLiftIter A d i₀ 0 w) = id from rfl,
      cScheduleLiftDerivIter, hlin]
    exact hasFDerivAt_id z
  | succ n ih =>
    set w₀ := cScheduleLiftIter A d i₀ n z
    have hstep : HasFDerivAt (cScheduleLift A d (i₀ + n))
        (cMatCLM (cScheduleLiftDeriv A d (i₀ + n) w₀)) w₀ := by
      have hf1 : HasFDerivAt (fun w : ℂ × ℂ => w.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) w₀ := hasFDerivAt_fst
      have hf2 : HasFDerivAt (fun w : ℂ × ℂ => w.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) w₀ := hasFDerivAt_snd
      have hsin : HasFDerivAt (fun w : ℂ × ℂ => Complex.sin w.1)
          ((Complex.cos w₀.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) w₀ :=
        (Complex.hasDerivAt_sin w₀.1).comp_hasFDerivAt w₀ hf1
      have hprod := ((((hf1.const_mul (2 : ℂ)).add
        (hsin.const_mul (A * (d.entry (i₀ + n).natAbs : ℂ)))).sub hf2)).prodMk hf1
      refine hprod.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      ext
      · simp [cMatCLM, cMatApp, cScheduleLiftDeriv]; ring
      · simp [cMatCLM, cMatApp, cScheduleLiftDeriv]
    refine (hstep.comp z ih).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    ext <;> simp [cMatCLM, cScheduleLiftDerivIter, cMatApp_mul, w₀]

/-- Explicit continuous linear equivalence for a block-lower-triangular derivative
`L(dA, dz) = (dA, dA • v + (M - I) dz)` whenever `det M = 1` and `tr M ≠ 2`. -/
private def blockLowerTriangEquiv (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det = 1) (htr : M.trace ≠ 2) (L : (ℂ × (ℂ × ℂ)) →L[ℂ] (ℂ × (ℂ × ℂ)))
    (hL_fst : ∀ dA dz, (L (dA, dz)).1 = dA)
    (hL_z : ∀ dz, (L (0, dz)).2 = (cMatApp M dz - dz)) :
    (ℂ × (ℂ × ℂ)) ≃L[ℂ] (ℂ × (ℂ × ℂ)) := by
  let Δ : ℂ := 2 - M.trace
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr htr.symm
  let N : Matrix (Fin 2) (Fin 2) ℂ := M - 1
  have hNdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = Δ := by
    rw [Matrix.det_fin_two] at hdet
    dsimp only [Δ, N]; rw [Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
    linear_combination hdet
  let Ninv : Matrix (Fin 2) (Fin 2) ℂ := Δ⁻¹ • !![N 1 1, -N 0 1; -N 1 0, N 0 0]
  have hmulR : N * Ninv = 1 := by
    apply Matrix.ext; intro r s; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s
    · show N 0 0 * (Δ⁻¹ * N 1 1) + N 0 1 * (Δ⁻¹ * -N 1 0) = 1; field_simp [hΔ]; linear_combination hNdet
    · show N 0 0 * (Δ⁻¹ * -N 0 1) + N 0 1 * (Δ⁻¹ * N 0 0) = 0; ring
    · show N 1 0 * (Δ⁻¹ * N 1 1) + N 1 1 * (Δ⁻¹ * -N 1 0) = 0; ring
    · show N 1 0 * (Δ⁻¹ * -N 0 1) + N 1 1 * (Δ⁻¹ * N 0 0) = 1; field_simp [hΔ]; linear_combination hNdet
  have hmulL : Ninv * N = 1 := by
    apply Matrix.ext; intro r s; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s
    · show (Δ⁻¹ * N 1 1) * N 0 0 + (Δ⁻¹ * -N 0 1) * N 1 0 = 1; field_simp [hΔ]; linear_combination hNdet
    · show (Δ⁻¹ * N 1 1) * N 0 1 + (Δ⁻¹ * -N 0 1) * N 1 1 = 0; ring
    · show (Δ⁻¹ * -N 1 0) * N 0 0 + (Δ⁻¹ * N 0 0) * N 1 0 = 0; ring
    · show (Δ⁻¹ * -N 1 0) * N 0 1 + (Δ⁻¹ * N 0 0) * N 1 1 = 1; field_simp [hΔ]; linear_combination hNdet
  have hNapp : ∀ dz, cMatApp N dz = cMatApp M dz - dz := fun dz => by
    ext <;> simp [N, cMatApp] <;> ring
  let v : ℂ × ℂ := (L (1, (0, 0))).2
  have hL_all : ∀ dA dz, L (dA, dz) = (dA, dA • v + cMatApp N dz) := fun dA dz => by
    have hsplit : (dA, dz) = dA • ((1 : ℂ), (0, 0)) + (0, dz) := by ext <;> simp
    rw [hsplit, map_add, map_smul]; ext <;> simp [hL_fst, v, hL_z, hNapp]
  let Linv : (ℂ × (ℂ × ℂ)) →L[ℂ] (ℂ × (ℂ × ℂ)) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun p => (p.1, cMatApp Ninv (p.2 - p.1 • v))
         map_add' := fun p q => by ext <;> simp [cMatApp, add_smul] <;> ring
         map_smul' := fun c p => by ext <;> simp [cMatApp, mul_smul] <;> ring } :
        (ℂ × (ℂ × ℂ)) →ₗ[ℂ] (ℂ × (ℂ × ℂ)))
  exact
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap, invFun := Linv
          left_inv := fun ⟨dA, dz⟩ => by
            change Linv (L (dA, dz)) = (dA, dz); rw [hL_all]
            change (dA, cMatApp Ninv (dA • v + cMatApp N dz - dA • v)) = (dA, dz)
            rw [add_sub_cancel_left, ← cMatApp_mul, hmulL]; ext <;> simp [cMatApp]
          right_inv := fun ⟨dA, dw⟩ => by
            change L (dA, cMatApp Ninv (dw - dA • v)) = (dA, dw)
            rw [hL_all, ← cMatApp_mul, hmulR]; ext <;> simp [cMatApp] }
      continuous_toFun := L.continuous, continuous_invFun := Linv.continuous }

/-- **Holomorphic Saddle Branch Structure (`R08` L93)**. -/
structure SaddleBranch (d : SineSchedule) where
  A₀ : ℝ
  r : ℝ
  ε : ℝ
  hr : 0 < r
  hε : 0 < ε
  hA₀_sub : 0 < A₀ - r
  i₀ : Fin d.period
  n : ℕ
  hn : 0 < n
  hper_dvd : d.period ∣ n
  k_q : ℤ
  k_p : ℤ
  zC : ℂ → ℂ × ℂ
  h_an : ∀ A ∈ Metric.ball (A₀ : ℂ) r,
    AnalyticAt ℂ (fun w => (zC w).1) A ∧ AnalyticAt ℂ (fun w => (zC w).2) A
  h_per : ∀ A ∈ Metric.ball (A₀ : ℂ) r,
    cScheduleLiftIter A d i₀.val n (zC A) =
      ((zC A).1 + (k_q : ℂ) * (2 * Real.pi), (zC A).2 + (k_p : ℂ) * (2 * Real.pi))
  h_real : ∀ A ∈ Ioo (A₀ - r) (A₀ + r), (zC (A : ℂ)).1.im = 0 ∧ (zC (A : ℂ)).2.im = 0
  h_hyp : ∀ A ∈ Ioo (A₀ - r) (A₀ + r),
    2 < |(scheduleLiftDerivIter A d i₀.val n ((zC (A : ℂ)).1.re, (zC (A : ℂ)).2.re)).trace|
  h_uniq : ∀ A ∈ Ioo (A₀ - r) (A₀ + r), ∀ w : ℝ × ℝ,
    dist w ((zC (A₀ : ℂ)).1.re, (zC (A₀ : ℂ)).2.re) < ε →
    scheduleLiftIter A d i₀.val n w = (w.1 + k_q * (2 * Real.pi), w.2 + k_p * (2 * Real.pi)) →
    w = ((zC (A : ℂ)).1.re, (zC (A : ℂ)).2.re)

def SaddleBranch.cTrace {d : SineSchedule} (b : SaddleBranch d) (A : ℂ) : ℂ :=
  (cScheduleLiftDerivIter A d b.i₀.val b.n (b.zC A)).trace
def SaddleBranch.zR {d : SineSchedule} (b : SaddleBranch d) (A : ℝ) : ℝ × ℝ :=
  ((b.zC (A : ℂ)).1.re, (b.zC (A : ℂ)).2.re)
def SaddleBranch.rTrace {d : SineSchedule} (b : SaddleBranch d) (A : ℝ) : ℝ :=
  (scheduleLiftDerivIter A d b.i₀.val b.n (b.zR A)).trace
def SaddleBranch.cPhase {d : SineSchedule} (b : SaddleBranch d) (j : Fin b.n) (A : ℂ) : ℂ :=
  (cScheduleLiftIter A d b.i₀.val j.val (b.zC A)).1

lemma SaddleBranch.zC_eq_ofReal {d : SineSchedule} (b : SaddleBranch d) {A : ℝ}
    (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    b.zC (A : ℂ) = (((b.zR A).1 : ℂ), ((b.zR A).2 : ℂ)) := by
  obtain ⟨h1, h2⟩ := b.h_real A hA
  exact Prod.ext (Complex.ext rfl (by simp [h1])) (Complex.ext rfl (by simp [h2]))

lemma SaddleBranch.cTrace_ofReal {d : SineSchedule} (b : SaddleBranch d) {A : ℝ}
    (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    b.cTrace (A : ℂ) = (b.rTrace A : ℂ) := by
  rw [SaddleBranch.cTrace, b.zC_eq_ofReal hA, cScheduleLiftDerivIter_ofReal,
    SaddleBranch.rTrace, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.map_apply, Matrix.map_apply, Complex.ofReal_add]

lemma SaddleBranch.cIter_analyticAt {d : SineSchedule} (b : SaddleBranch d) (k : ℕ)
    {A : ℂ} (hA : A ∈ Metric.ball (b.A₀ : ℂ) b.r) :
    AnalyticAt ℂ (fun u => (cScheduleLiftIter u d b.i₀.val k (b.zC u)).1) A ∧
    AnalyticAt ℂ (fun u => (cScheduleLiftIter u d b.i₀.val k (b.zC u)).2) A := by
  induction k with
  | zero => exact b.h_an A hA
  | succ k ih =>
    refine ⟨(((analyticAt_const.mul ih.1).add
      ((analyticAt_id.mul analyticAt_const).mul
        ((Complex.differentiable_sin.analyticAt _).comp ih.1))).sub ih.2), ih.1⟩

lemma SaddleBranch.cPhase_analyticAt {d : SineSchedule} (b : SaddleBranch d) (j : Fin b.n)
    {A : ℂ} (hA : A ∈ Metric.ball (b.A₀ : ℂ) b.r) : AnalyticAt ℂ (b.cPhase j) A :=
  (b.cIter_analyticAt j.val hA).1

lemma SaddleBranch.cTrace_analyticAt {d : SineSchedule} (b : SaddleBranch d)
    {A : ℂ} (hA : A ∈ Metric.ball (b.A₀ : ℂ) b.r) : AnalyticAt ℂ b.cTrace A := by
  have hprod : ∀ k : ℕ, ∀ r s : Fin 2,
      AnalyticAt ℂ (fun u => cScheduleLiftDerivIter u d b.i₀.val k (b.zC u) r s) A := by
    intro k; induction k with
    | zero => intro r s; exact analyticAt_const
    | succ k ih =>
      intro r s
      have hstep : ∀ u v : Fin 2, AnalyticAt ℂ (fun w =>
          cScheduleLiftDeriv w d (b.i₀.val + k) (cScheduleLiftIter w d b.i₀.val k (b.zC w)) u v) A := by
        intro u v; fin_cases u <;> fin_cases v
        · exact analyticAt_const.add ((analyticAt_id.mul analyticAt_const).mul
            ((Complex.differentiable_cos.analyticAt _).comp (b.cIter_analyticAt k hA).1))
        · exact analyticAt_const
        · exact analyticAt_const
        · exact analyticAt_const
      simp only [cScheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hstep r 0).mul (ih 0 s)).add ((hstep r 1).mul (ih 1 s))
  rw [show b.cTrace = fun u => cScheduleLiftDerivIter u d b.i₀.val b.n (b.zC u) 0 0 +
      cScheduleLiftDerivIter u d b.i₀.val b.n (b.zC u) 1 1 from funext fun _ => Matrix.trace_fin_two _]
  exact (hprod b.n 0 0).add (hprod b.n 1 1)

/-- **Complex IFT Continuation (`R08` L93)**. -/
theorem exists_holomorphic_saddle_branch (d : SineSchedule) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (i₀ : Fin d.period) (z_lift : ℝ × ℝ) (n : ℕ) (hn : 0 < n) (hper_dvd : d.period ∣ n)
    (k_q k_p : ℤ)
    (hper : scheduleLiftIter A₀ d i₀.val n z_lift =
      (z_lift.1 + k_q * (2 * Real.pi), z_lift.2 + k_p * (2 * Real.pi)))
    (hhyp : 2 < |(scheduleLiftDerivIter A₀ d i₀.val n z_lift).trace|) :
    ∃ b : SaddleBranch d,
      b.A₀ = A₀ ∧ b.i₀ = i₀ ∧ b.n = n ∧ b.k_q = k_q ∧ b.k_p = k_p ∧ b.zR A₀ = z_lift := by
  let shift : ℂ × ℂ := ((k_q : ℂ) * (2 * Real.pi), (k_p : ℂ) * (2 * Real.pi))
  let H : (ℂ × (ℂ × ℂ)) → (ℂ × (ℂ × ℂ)) := fun p =>
    (p.1, cScheduleLiftIter p.1 d i₀.val n p.2 - p.2 - shift)
  have hH_smooth : ContDiff ℂ ⊤ H :=
    contDiff_fst.prodMk (((contDiff_cScheduleLiftIter d i₀.val n).sub contDiff_snd).sub contDiff_const)
  have hH_strict : ∀ p, HasStrictFDerivAt H (fderiv ℂ H p) p := fun p =>
    hH_smooth.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hH_fst : ∀ p dA dz, (fderiv ℂ H p (dA, dz)).1 = dA := fun p dA dz => by
    have h1 : HasFDerivAt (fun q : ℂ × (ℂ × ℂ) => (H q).1) (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)) p :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × (ℂ × ℂ) => (H q).1)
        ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (fderiv ℂ H p)) p :=
      (hasFDerivAt_fst (p := H p)).comp p (hH_strict p).hasFDerivAt
    exact congrArg (fun L => L (dA, dz)) (h2.unique h1)
  have hH_z : ∀ p dz, (fderiv ℂ H p (0, dz)).2 =
      cMatApp (cScheduleLiftDerivIter p.1 d i₀.val n p.2) dz - dz := fun p dz => by
    let ι : (ℂ × ℂ) → (ℂ × (ℂ × ℂ)) := fun w => (p.1, w)
    have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hHι : HasFDerivAt (fun w => H (ι w)) ((fderiv ℂ H p).comp (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ))) p.2 :=
      (hH_strict p).hasFDerivAt.comp p.2 hι
    have hcomp1 : HasFDerivAt (fun w => (H (ι w)).2)
        ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp
          ((fderiv ℂ H p).comp (ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ)))) p.2 :=
      (hasFDerivAt_snd (p := H (ι p.2))).comp p.2 hHι
    have hcomp2 : HasFDerivAt (fun w => (H (ι w)).2)
        (cMatCLM (cScheduleLiftDerivIter p.1 d i₀.val n p.2) - ContinuousLinearMap.id ℂ (ℂ × ℂ)) p.2 :=
      ((hasFDerivAt_cScheduleLiftIter_z p.1 d i₀.val n p.2).sub (hasFDerivAt_id p.2)).sub_const shift
    exact congrArg (fun L => L dz) (hcomp1.unique hcomp2)
  let p₀ : ℂ × (ℂ × ℂ) := ((A₀ : ℂ), ((z_lift.1 : ℂ), (z_lift.2 : ℂ)))
  have hHp₀ : H p₀ = ((A₀ : ℂ), ((0 : ℂ), (0 : ℂ))) := by
    simp only [H, p₀, shift, cScheduleLiftIter_ofReal, hper]
    ext <;> simp
  have htr₀_ne : (cScheduleLiftDerivIter p₀.1 d i₀.val n p₀.2).trace ≠ 2 := by
    rw [show p₀ = ((A₀ : ℂ), ((z_lift.1 : ℂ), (z_lift.2 : ℂ))) from rfl,
      cScheduleLiftDerivIter_ofReal, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply,
      ← Complex.ofReal_add, ← Matrix.trace_fin_two]
    intro h2
    have hR : (scheduleLiftDerivIter A₀ d i₀.val n z_lift).trace = 2 :=
      Complex.ofReal_injective (by simpa using h2)
    rw [hR, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hhyp; linarith
  let E₀ : (ℂ × (ℂ × ℂ)) ≃L[ℂ] (ℂ × (ℂ × ℂ)) :=
    blockLowerTriangEquiv (cScheduleLiftDerivIter p₀.1 d i₀.val n p₀.2)
      (cScheduleLiftDerivIter_det p₀.1 d i₀.val n p₀.2) htr₀_ne (fderiv ℂ H p₀)
      (hH_fst p₀) (hH_z p₀)
  have hf₀ : HasStrictFDerivAt H (E₀ : (ℂ × (ℂ × ℂ)) →L[ℂ] (ℂ × (ℂ × ℂ))) p₀ := hH_strict p₀
  let e := hf₀.toOpenPartialHomeomorph H
  have hcont_tr : Continuous (fun p : ℂ × (ℂ × ℂ) => (cScheduleLiftDerivIter p.1 d i₀.val n p.2).trace) := by
    have hmat : ∀ k : ℕ, ∀ r s : Fin 2,
        Continuous (fun p : ℂ × (ℂ × ℂ) => cScheduleLiftDerivIter p.1 d i₀.val k p.2 r s) := by
      intro k; induction k with
      | zero => intro r s; exact continuous_const
      | succ k ih =>
        intro r s
        have hstep : ∀ u v : Fin 2, Continuous (fun p : ℂ × (ℂ × ℂ) =>
            cScheduleLiftDeriv p.1 d (i₀.val + k) (cScheduleLiftIter p.1 d i₀.val k p.2) u v) := by
          intro u v; fin_cases u <;> fin_cases v
          · exact continuous_const.add ((continuous_fst.mul continuous_const).mul
              (Complex.continuous_cos.comp (continuous_fst.comp (contDiff_cScheduleLiftIter d i₀.val k).continuous)))
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
        simp only [cScheduleLiftDerivIter, Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hstep r 0).mul (ih 0 s)).add ((hstep r 1).mul (ih 1 s))
    rw [show (fun p : ℂ × (ℂ × ℂ) => (cScheduleLiftDerivIter p.1 d i₀.val n p.2).trace) =
        fun p => cScheduleLiftDerivIter p.1 d i₀.val n p.2 0 0 +
          cScheduleLiftDerivIter p.1 d i₀.val n p.2 1 1 from funext fun _ => Matrix.trace_fin_two _]
    exact (hmat n 0 0).add (hmat n 1 1)
  let U_good : Set (ℂ × (ℂ × ℂ)) :=
    e.source ∩ {p | (cScheduleLiftDerivIter p.1 d i₀.val n p.2).trace ≠ 2} ∩
      {p | 2 < ‖(cScheduleLiftDerivIter p.1 d i₀.val n p.2).trace‖}
  have hU_open : IsOpen U_good :=
    (e.open_source.inter (isOpen_ne.preimage hcont_tr)).inter
      (isOpen_lt continuous_const (continuous_norm.comp hcont_tr))
  have hp₀_U : p₀ ∈ U_good := by
    refine ⟨⟨hf₀.mem_toOpenPartialHomeomorph_source, htr₀_ne⟩, ?_⟩
    show 2 < ‖(cScheduleLiftDerivIter (A₀ : ℂ) d i₀.val n ((z_lift.1 : ℂ), (z_lift.2 : ℂ))).trace‖
    rw [cScheduleLiftDerivIter_ofReal, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply,
      ← Complex.ofReal_add, ← Matrix.trace_fin_two, Complex.norm_real]
    exact hhyp
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_U
  let zero2 : ℂ × ℂ := (0, 0)
  have hmem_tgt₀ : ((A₀ : ℂ), zero2) ∈ e.target := hHp₀ ▸ hf₀.image_mem_toOpenPartialHomeomorph_target
  have hcont_symm : ContinuousAt (fun A : ℂ => e.symm (A, zero2)) (A₀ : ℂ) :=
    (e.continuousAt_symm hmem_tgt₀).comp (f := fun A : ℂ => (A, zero2))
      (continuousAt_id.prodMk continuousAt_const)
  have hsymm_p₀ : e.symm ((A₀ : ℂ), zero2) = p₀ := by
    rw [← hHp₀]; exact e.left_inv hf₀.mem_toOpenPartialHomeomorph_source
  have hopen_tgt : IsOpen {A : ℂ | (A, zero2) ∈ e.target} :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hev_ball : ∀ᶠ A in 𝓝 (A₀ : ℂ), (A, zero2) ∈ e.target ∧ e.symm (A, zero2) ∈ Metric.ball p₀ δ :=
    Filter.Eventually.and (hopen_tgt.mem_nhds hmem_tgt₀)
      (hcont_symm.eventually (Metric.isOpen_ball.mem_nhds (hsymm_p₀ ▸ Metric.mem_ball_self hδ_pos)))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev_ball
  let r : ℝ := min r₁ (min (A₀ / 2) (δ / 2))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (half_pos hA₀) (half_pos hδ_pos))
  let zC : ℂ → ℂ × ℂ := fun A => (e.symm (A, zero2)).2
  have hball_sub : ∀ A ∈ Metric.ball (A₀ : ℂ) r,
      (A, zero2) ∈ e.target ∧ e.symm (A, zero2) ∈ Metric.ball p₀ δ := fun A hA =>
    hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp hA) (min_le_left _ _))
  have hH_symm : ∀ A ∈ Metric.ball (A₀ : ℂ) r, H (e.symm (A, zero2)) = (A, zero2) := fun A hA =>
    e.right_inv (hball_sub A hA).1
  have hsymm_eq : ∀ A ∈ Metric.ball (A₀ : ℂ) r, e.symm (A, zero2) = (A, zC A) := fun A hA => by
    have hfst : (e.symm (A, zero2)).1 = A := congrArg Prod.fst (hH_symm A hA)
    exact Prod.ext hfst rfl
  have hzC_diff : ∀ A ∈ Metric.ball (A₀ : ℂ) r, DifferentiableAt ℂ zC A := fun A hA => by
    set p := e.symm (A, zero2)
    have hpU : p ∈ U_good := hball_U (hball_sub A hA).2
    let Ep : (ℂ × (ℂ × ℂ)) ≃L[ℂ] (ℂ × (ℂ × ℂ)) :=
      blockLowerTriangEquiv (cScheduleLiftDerivIter p.1 d i₀.val n p.2)
        (cScheduleLiftDerivIter_det p.1 d i₀.val n p.2) hpU.1.2 (fderiv ℂ H p)
        (hH_fst p) (hH_z p)
    have hfp : HasStrictFDerivAt e (Ep : (ℂ × (ℂ × ℂ)) →L[ℂ] (ℂ × (ℂ × ℂ))) p := hH_strict p
    have hsymm_sd : HasStrictFDerivAt e.symm (Ep.symm : (ℂ × (ℂ × ℂ)) →L[ℂ] (ℂ × (ℂ × ℂ))) (A, zero2) :=
      e.hasStrictFDerivAt_symm (hball_sub A hA).1 hfp
    have harg : HasFDerivAt (fun w : ℂ => (w, zero2))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) A :=
      (hasFDerivAt_id A).prodMk (hasFDerivAt_const zero2 A)
    have hcomp := (hasFDerivAt_snd (p := e.symm (A, zero2))).comp A (hsymm_sd.hasFDerivAt.comp A harg)
    exact hcomp.differentiableAt
  have hzC_an : ∀ A ∈ Metric.ball (A₀ : ℂ) r,
      AnalyticAt ℂ (fun w => (zC w).1) A ∧ AnalyticAt ℂ (fun w => (zC w).2) A := fun A hA => by
    have hev1 : ∀ᶠ w in 𝓝 A, DifferentiableAt ℂ (fun u => (zC u).1) w :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hA) fun w hw =>
        (hasFDerivAt_fst (p := zC w)).differentiableAt.comp w (hzC_diff w hw)
    have hev2 : ∀ᶠ w in 𝓝 A, DifferentiableAt ℂ (fun u => (zC u).2) w :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hA) fun w hw =>
        (hasFDerivAt_snd (p := zC w)).differentiableAt.comp w (hzC_diff w hw)
    exact ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr hev1,
           Complex.analyticAt_iff_eventually_differentiableAt.mpr hev2⟩
  have hreal_ball : ∀ A : ℝ, A ∈ Ioo (A₀ - r) (A₀ + r) → (A : ℂ) ∈ Metric.ball (A₀ : ℂ) r := fun A hA => by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
  have hzC_real : ∀ A ∈ Ioo (A₀ - r) (A₀ + r), (zC (A : ℂ)).1.im = 0 ∧ (zC (A : ℂ)).2.im = 0 := fun A hA => by
    have hAb := hreal_ball A hA
    have hp_ball : ((A : ℂ), zC (A : ℂ)) ∈ Metric.ball p₀ δ := hsymm_eq (A : ℂ) hAb ▸ (hball_sub (A : ℂ) hAb).2
    let p_conj : ℂ × (ℂ × ℂ) := ((A : ℂ), (starRingEnd ℂ (zC (A : ℂ)).1, starRingEnd ℂ (zC (A : ℂ)).2))
    have hp_conj_ball : p_conj ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp_ball ⊢
      have h2 := hp_ball.2; rw [Prod.dist_eq, max_lt_iff] at h2 ⊢
      have hconj_dist : ∀ (w : ℂ) (x : ℝ), dist (starRingEnd ℂ w) (x : ℂ) = dist w (x : ℂ) := fun w x => by
        rw [Complex.dist_eq, Complex.dist_eq]
        conv_lhs => rw [← Complex.conj_ofReal x, ← map_sub]
        exact Complex.norm_conj _
      exact ⟨hp_ball.1, ⟨by simpa [p_conj, p₀, hconj_dist] using h2.1,
                         by simpa [p_conj, p₀, hconj_dist] using h2.2⟩⟩
    have hH_conj : H p_conj = H ((A : ℂ), zC (A : ℂ)) := by
      have hH_cur := hH_symm (A : ℂ) hAb; rw [hsymm_eq (A : ℂ) hAb] at hH_cur
      rw [hH_cur]
      have hzero : cScheduleLiftIter (A : ℂ) d i₀.val n (zC (A : ℂ)) - zC (A : ℂ) - shift = zero2 :=
        congrArg Prod.snd hH_cur
      have hconj_step : cScheduleLiftIter (A : ℂ) d i₀.val n p_conj.2 =
          (starRingEnd ℂ (cScheduleLiftIter (A : ℂ) d i₀.val n (zC (A : ℂ))).1,
           starRingEnd ℂ (cScheduleLiftIter (A : ℂ) d i₀.val n (zC (A : ℂ))).2) := by
        simpa [Complex.conj_ofReal] using cScheduleLiftIter_conj (A : ℂ) d i₀.val n (zC (A : ℂ))
      have h1 : (cScheduleLiftIter (A : ℂ) d i₀.val n (zC (A : ℂ))).1 - (zC (A : ℂ)).1 - shift.1 = 0 :=
        congrArg Prod.fst hzero
      have h2 : (cScheduleLiftIter (A : ℂ) d i₀.val n (zC (A : ℂ))).2 - (zC (A : ℂ)).2 - shift.2 = 0 :=
        congrArg Prod.snd hzero
      have hsh1 : starRingEnd ℂ shift.1 = shift.1 := by simp [shift, map_ofNat]
      have hsh2 : starRingEnd ℂ shift.2 = shift.2 := by simp [shift, map_ofNat]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change (cScheduleLiftIter (A : ℂ) d i₀.val n p_conj.2).1 - p_conj.2.1 - shift.1 = 0
        rw [hconj_step, ← hsh1, ← map_sub, ← map_sub, h1, map_zero]
      · change (cScheduleLiftIter (A : ℂ) d i₀.val n p_conj.2).2 - p_conj.2.2 - shift.2 = 0
        rw [hconj_step, ← hsh2, ← map_sub, ← map_sub, h2, map_zero]
    have heq : p_conj = ((A : ℂ), zC (A : ℂ)) :=
      e.injOn (hball_U hp_conj_ball).1.1 (hball_U hp_ball).1.1 hH_conj
    have h1 := congrArg (fun q : ℂ × (ℂ × ℂ) => q.2.1.im) heq
    have h2 := congrArg (fun q : ℂ × (ℂ × ℂ) => q.2.2.im) heq
    simp only [p_conj, Complex.conj_im] at h1 h2; exact ⟨by linarith, by linarith⟩
  refine ⟨{
    A₀ := A₀, r := r, ε := δ, hr := hr_pos, hε := hδ_pos
    hA₀_sub := by have : r ≤ A₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
    i₀ := i₀, n := n, hn := hn, hper_dvd := hper_dvd, k_q := k_q, k_p := k_p, zC := zC
    h_an := hzC_an
    h_per := fun A hA => by
      have h1 := congrArg Prod.snd (hH_symm A hA); rw [hsymm_eq A hA] at h1
      have h11 : (cScheduleLiftIter A d i₀.val n (zC A)).1 - (zC A).1 - shift.1 = 0 := congrArg Prod.fst h1
      have h12 : (cScheduleLiftIter A d i₀.val n (zC A)).2 - (zC A).2 - shift.2 = 0 := congrArg Prod.snd h1
      exact Prod.ext (by linear_combination h11) (by linear_combination h12)
    h_real := hzC_real
    h_hyp := fun A hA => by
      have hAb := hreal_ball A hA
      have hpU : ((A : ℂ), zC (A : ℂ)) ∈ U_good := hsymm_eq (A : ℂ) hAb ▸ hball_U (hball_sub (A : ℂ) hAb).2
      have hz_eq : zC (A : ℂ) = (((zC (A : ℂ)).1.re : ℂ), ((zC (A : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl (by simp [(hzC_real A hA).1])) (Complex.ext rfl (by simp [(hzC_real A hA).2]))
      have h2 : 2 < ‖(cScheduleLiftDerivIter (A : ℂ) d i₀.val n (zC (A : ℂ))).trace‖ := hpU.2
      rw [hz_eq, cScheduleLiftDerivIter_ofReal A d i₀.val n ((zC (A : ℂ)).1.re, (zC (A : ℂ)).2.re),
        Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← Complex.ofReal_add,
        ← Matrix.trace_fin_two, Complex.norm_real] at h2; exact h2
    h_uniq := fun A hA w hw hper_w => by
      have hAb := hreal_ball A hA
      have hz₀ : ((zC (A₀ : ℂ)).1.re, (zC (A₀ : ℂ)).2.re) = z_lift := by
        have h0 : zC (A₀ : ℂ) = p₀.2 := congrArg Prod.snd hsymm_p₀; simp [h0, p₀]
      rw [hz₀] at hw
      let pw : ℂ × (ℂ × ℂ) := ((A : ℂ), ((w.1 : ℂ), (w.2 : ℂ)))
      have hpw_ball : pw ∈ Metric.ball p₀ δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨lt_trans (Metric.mem_ball.mp hAb)
          (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ_pos)), ?_⟩
        rw [Prod.dist_eq, max_lt_iff] at hw ⊢
        exact ⟨by simpa [pw, p₀, Complex.dist_eq, ← Complex.ofReal_sub, Real.dist_eq] using hw.1,
               by simpa [pw, p₀, Complex.dist_eq, ← Complex.ofReal_sub, Real.dist_eq] using hw.2⟩
      have hHpw : H pw = ((A : ℂ), zero2) := by
        simp only [H, pw, shift, zero2, cScheduleLiftIter_ofReal, hper_w]; ext <;> simp
      have hp_cur := hH_symm (A : ℂ) hAb; rw [hsymm_eq (A : ℂ) hAb] at hp_cur
      have heq := e.injOn (hball_U hpw_ball).1.1
        (hball_U (hsymm_eq (A : ℂ) hAb ▸ (hball_sub (A : ℂ) hAb).2)).1.1 (hHpw.trans hp_cur.symm)
      exact Prod.ext (by simpa [pw] using congrArg (fun q : ℂ × (ℂ × ℂ) => q.2.1.re) heq)
                     (by simpa [pw] using congrArg (fun q : ℂ × (ℂ × ℂ) => q.2.2.re) heq) },
    rfl, rfl, rfl, rfl, rfl, by
      have h0 : zC (A₀ : ℂ) = p₀.2 := congrArg Prod.snd hsymm_p₀; simp [SaddleBranch.zR, h0, p₀]⟩

/-! ### 2. Cyclic sine recurrence along a `SaddleBranch` -/

/-- Cyclic shift permutation `j ↦ (j + 1) mod n` on `Fin n`. -/
def finNext {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun j := ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv j := Fin.ext (by
    dsimp only
    by_cases h : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show j.val + 1 + n - 1 = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj : j.val + 1 = n := by omega
      rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
  right_inv j := Fin.ext (by
    dsimp only
    by_cases h : j.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < n), show j.val - 1 + 1 = j.val by omega,
        Nat.mod_eq_of_lt j.isLt])

/-- Cyclic sine recurrence `Δ x_j + 2π c_j = A * d_{i₀ + j} * sin(x_j)` along a `SaddleBranch`. -/
lemma SaddleBranch.cPhase_cyclic_recurrence {d : SineSchedule} (b : SaddleBranch d) :
    ∃ c_shift : Fin b.n → ℤ, ∀ (j : Fin b.n) (A : ℂ), A ∈ Metric.ball (b.A₀ : ℂ) b.r →
      b.cPhase (finNext b.hn j) A + b.cPhase ((finNext b.hn).symm j) A - 2 * b.cPhase j A +
        (c_shift j : ℂ) * (2 * Real.pi) =
        A * (d.entry (b.i₀.val + j.val) : ℂ) * Complex.sin (b.cPhase j A) := by
  let c_shift : Fin b.n → ℤ := fun j =>
    (if j.val + 1 = b.n then b.k_q else 0) - (if j.val = 0 then b.k_p else 0)
  refine ⟨c_shift, fun j A hA => ?_⟩
  have hper := b.h_per A hA
  have hstep_snd : ∀ k : ℕ, (cScheduleLiftIter A d b.i₀.val (k + 1) (b.zC A)).2 =
      (cScheduleLiftIter A d b.i₀.val k (b.zC A)).1 := fun _ => rfl
  have hstep_fst : ∀ k : ℕ, (cScheduleLiftIter A d b.i₀.val (k + 1) (b.zC A)).1 +
      (cScheduleLiftIter A d b.i₀.val k (b.zC A)).2 -
      2 * (cScheduleLiftIter A d b.i₀.val k (b.zC A)).1 =
      A * (d.entry (b.i₀.val + k) : ℂ) *
        Complex.sin (cScheduleLiftIter A d b.i₀.val k (b.zC A)).1 := fun k => by
    have hnat : ((b.i₀.val : ℤ) + (k : ℤ)).natAbs = b.i₀.val + k := by omega
    simp only [cScheduleLiftIter, cScheduleLift, hnat]; ring
  have hnext : b.cPhase (finNext b.hn j) A +
      (if j.val + 1 = b.n then (b.k_q : ℂ) * (2 * Real.pi) else 0) =
      (cScheduleLiftIter A d b.i₀.val (j.val + 1) (b.zC A)).1 := by
    by_cases h : j.val + 1 = b.n
    · have hfn : finNext b.hn j = ⟨0, b.hn⟩ := Fin.ext (by simp [finNext, h])
      rw [hfn, ite_eq_left h, h]; exact (congrArg Prod.fst hper).symm
    · have hfn : (finNext b.hn j).val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right h, add_zero]; simp only [SaddleBranch.cPhase, hfn]
  have hprev : b.cPhase ((finNext b.hn).symm j) A -
      (if j.val = 0 then (b.k_p : ℂ) * (2 * Real.pi) else 0) =
      (cScheduleLiftIter A d b.i₀.val j.val (b.zC A)).2 := by
    by_cases h : j.val = 0
    · have hfn : ((finNext b.hn).symm j).val = b.n - 1 := by
        simp [finNext, h, Nat.mod_eq_of_lt (by omega : b.n - 1 < b.n)]
      rw [ite_eq_left h, SaddleBranch.cPhase, hfn]
      have hn1 : b.n - 1 + 1 = b.n := by omega
      have h2 := congrArg Prod.snd hper; rw [← hn1, hstep_snd] at h2
      rw [h]; change (cScheduleLiftIter A d b.i₀.val (b.n - 1) (b.zC A)).1 - _ = (b.zC A).2
      linear_combination h2
    · have hfn : ((finNext b.hn).symm j).val = j.val - 1 := by
        simp only [finNext, Equiv.coe_fn_symm_mk]
        rw [show j.val + b.n - 1 = (j.val - 1) + b.n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right h, sub_zero, SaddleBranch.cPhase, hfn]
      have hj1 : j.val - 1 + 1 = j.val := by omega
      conv_rhs => rw [← hj1, hstep_snd]
  have hcs : (c_shift j : ℂ) * (2 * Real.pi) =
      (if j.val + 1 = b.n then (b.k_q : ℂ) * (2 * Real.pi) else 0) -
      (if j.val = 0 then (b.k_p : ℂ) * (2 * Real.pi) else 0) := by
    dsimp only [c_shift]; split_ifs <;> push_cast <;> ring
  rw [hcs]; dsimp only [SaddleBranch.cPhase] at hnext hprev ⊢
  linear_combination hnext + hprev + hstep_fst j.val

end ComplexScheduledLift

end SmallParameterStandardMap.Rigidity.R08
