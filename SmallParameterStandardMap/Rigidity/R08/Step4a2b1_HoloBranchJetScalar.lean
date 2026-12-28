module

public import SmallParameterStandardMap.Rigidity.R08.Step4a2a_RealJetReduction
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4a2b1, `≤ 600` lines): Local Holomorphic Branch Jet Scalar

For any holomorphic `SaddleBranch d`:
1. Complex branch coefficients `cM`, `cG`, `cJ` and monodromy identification `cMonodromy_eq`.
2. Analyticity of finite sums/products, `det (M z)`, `cyclicOp`, and `(M z)⁻¹ *ᵥ v z`.
3. `exists_holo_jetScalar_on_branch`: constructs local holomorphic `(lamC, yC, wC, SC)` on
   `Metric.ball (b.A₀ : ℂ) r₁` matching the real `jetScalar` on `Ioo (b.A₀ - r₁) (b.A₀ + r₁)`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology Matrix
open scoped BigOperators

/-! ### 1. Complex branch coefficients and monodromy -/

section ComplexBranchCoeffs

def SaddleBranch.cM {d : SineSchedule} (b : SaddleBranch d) (z : ℂ) (k : Fin b.n) : ℂ :=
  2 + z * (d.entry (b.i₀.val + k.val) : ℂ) * Complex.cos (b.cPhase k z)

def SaddleBranch.cG {d : SineSchedule} (b : SaddleBranch d) (z : ℂ) (k : Fin b.n) : ℂ :=
  -(z * (d.entry (b.i₀.val + k.val) : ℂ) * Complex.sin (b.cPhase k z))

def SaddleBranch.cJ {d : SineSchedule} (b : SaddleBranch d) (z : ℂ) (k : Fin b.n) : ℂ :=
  -(z * (d.entry (b.i₀.val + k.val) : ℂ) * Complex.cos (b.cPhase k z))

lemma SaddleBranch.cM_analyticAt {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {z : ℂ} (hz : z ∈ Metric.ball (b.A₀ : ℂ) b.r) :
    AnalyticAt ℂ (fun w => b.cM w k) z :=
  analyticAt_const.add ((analyticAt_id.mul analyticAt_const).mul
    ((Complex.differentiable_cos.analyticAt _).comp (b.cPhase_analyticAt k hz)))

lemma SaddleBranch.cG_analyticAt {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {z : ℂ} (hz : z ∈ Metric.ball (b.A₀ : ℂ) b.r) :
    AnalyticAt ℂ (fun w => b.cG w k) z :=
  ((analyticAt_id.mul analyticAt_const).mul
    ((Complex.differentiable_sin.analyticAt _).comp (b.cPhase_analyticAt k hz))).neg

lemma SaddleBranch.cJ_analyticAt {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {z : ℂ} (hz : z ∈ Metric.ball (b.A₀ : ℂ) b.r) :
    AnalyticAt ℂ (fun w => b.cJ w k) z :=
  ((analyticAt_id.mul analyticAt_const).mul
    ((Complex.differentiable_cos.analyticAt _).comp (b.cPhase_analyticAt k hz))).neg

lemma SaddleBranch.cPhase_ofReal {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {A : ℝ} (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    b.cPhase k (A : ℂ) = ((scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1 : ℂ) := by
  simp only [SaddleBranch.cPhase, b.zC_eq_ofReal hA, cScheduleLiftIter_ofReal]

lemma SaddleBranch.cM_ofReal {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {A : ℝ} (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    b.cM (A : ℂ) k =
      ((2 + A * d.entry (b.i₀.val + k.val) *
        Real.cos (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1 : ℝ) : ℂ) := by
  simp only [SaddleBranch.cM, b.cPhase_ofReal k hA, Complex.ofReal_cos,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]

lemma SaddleBranch.cG_ofReal {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {A : ℝ} (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    b.cG (A : ℂ) k =
      ((-(A * d.entry (b.i₀.val + k.val) *
        Real.sin (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1) : ℝ) : ℂ) := by
  simp only [SaddleBranch.cG, b.cPhase_ofReal k hA, Complex.ofReal_sin,
    Complex.ofReal_neg, Complex.ofReal_mul]

lemma SaddleBranch.cJ_ofReal {d : SineSchedule} (b : SaddleBranch d) (k : Fin b.n)
    {A : ℝ} (hA : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r)) :
    b.cJ (A : ℂ) k =
      ((-(A * d.entry (b.i₀.val + k.val) *
        Real.cos (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1) : ℝ) : ℂ) := by
  simp only [SaddleBranch.cJ, b.cPhase_ofReal k hA, Complex.ofReal_cos,
    Complex.ofReal_neg, Complex.ofReal_mul]

lemma SaddleBranch.cMonoPrefix_eq {d : SineSchedule} (b : SaddleBranch d) (z : ℂ) :
    ∀ k : ℕ, (hk : k ≤ b.n) →
      cyclicMonoPrefix (b.cM z) k hk = cScheduleLiftDerivIter z d b.i₀.val k (b.zC z) := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [cyclicMonoPrefix, cScheduleLiftDerivIter, ih (Nat.le_of_succ_le hk)]
    have hnat : ((b.i₀.val : ℤ) + (k : ℤ)).natAbs = b.i₀.val + k := by omega
    simp only [stepMat, cScheduleLiftDeriv, SaddleBranch.cM, SaddleBranch.cPhase, hnat]

lemma SaddleBranch.cMonodromy_eq {d : SineSchedule} (b : SaddleBranch d) (z : ℂ) :
    cyclicMonodromy (b.cM z) = cScheduleLiftDerivIter z d b.i₀.val b.n (b.zC z) :=
  b.cMonoPrefix_eq z b.n le_rfl

lemma SaddleBranch.cMonodromy_trace {d : SineSchedule} (b : SaddleBranch d) (z : ℂ) :
    (cyclicMonodromy (b.cM z)).trace = b.cTrace z := by
  rw [b.cMonodromy_eq z, SaddleBranch.cTrace]

end ComplexBranchCoeffs

/-! ### 2. Analyticity of finite sums, products, determinants, and linear solves -/

section AnalyticMatrix

lemma analyticAt_finset_sum {ι : Type*} {z₀ : ℂ} {s : Finset ι} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z₀)
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma analyticAt_finset_prod {ι : Type*} {z₀ : ℂ} {s : Finset ι} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀)
  | insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z :=
      funext fun z => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma analyticAt_matrix_det {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {z₀ : ℂ}
    (hM : ∀ i j : Fin n, AnalyticAt ℂ (fun z => M z i j) z₀) :
    AnalyticAt ℂ (fun z => (M z).det) z₀ := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M z (σ i) i :=
    funext fun z => by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact analyticAt_finset_sum fun σ _ =>
    analyticAt_const.mul (analyticAt_finset_prod fun i _ => hM (σ i) i)

lemma analyticAt_matrix_inv_mulVec {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {v : ℂ → Fin n → ℂ} {z₀ : ℂ}
    (hM : ∀ i j : Fin n, AnalyticAt ℂ (fun z => M z i j) z₀)
    (hv : ∀ i : Fin n, AnalyticAt ℂ (fun z => v z i) z₀)
    (hdet : (M z₀).det ≠ 0) :
    ∀ i : Fin n, AnalyticAt ℂ (fun z => ((M z)⁻¹ *ᵥ v z) i) z₀ := by
  have hdet_an : AnalyticAt ℂ (fun z => (M z).det) z₀ := analyticAt_matrix_det hM
  have hadj_an : ∀ i j : Fin n, AnalyticAt ℂ (fun z => (M z).adjugate i j) z₀ := fun i j => by
    have heq : (fun z => (M z).adjugate i j) =
        fun z => ((M z).updateRow j (Pi.single i 1)).det :=
      funext fun z => Matrix.adjugate_apply (M z) i j
    rw [heq]
    refine analyticAt_matrix_det fun r c => ?_
    by_cases h : r = j
    · subst h; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne h]; exact hM r c
  intro i
  have heq : (fun z => ((M z)⁻¹ *ᵥ v z) i) =
      fun z => ((M z).det)⁻¹ * ∑ j : Fin n, (M z).adjugate i j * v z j := funext fun z => by
    rw [Matrix.inv_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']; ring
  rw [heq]
  exact (hdet_an.inv hdet).mul (analyticAt_finset_sum fun j _ => (hadj_an i j).mul (hv j))

lemma analyticAt_cyclicOp_entry {n : ℕ} (hn : 0 < n)
    {m : ℂ → Fin n → ℂ} {θ : ℂ → ℂ} {z₀ : ℂ}
    (hm : ∀ k, AnalyticAt ℂ (fun z => m z k) z₀)
    (hθ : AnalyticAt ℂ θ z₀) (hθ0 : θ z₀ ≠ 0) :
    ∀ i j : Fin n, AnalyticAt ℂ (fun z => cyclicOp hn (m z) (θ z) i j) z₀ := by
  intro i j
  have heq : (fun z => cyclicOp hn (m z) (θ z) i j) = fun z =>
      (if j = finNext hn i then (if i.val + 1 = n then θ z else 1) else 0) +
      (if j = (finNext hn).symm i then (if i.val = 0 then (θ z)⁻¹ else 1) else 0) -
      (if j = i then m z i else 0) := rfl
  rw [heq]
  refine (AnalyticAt.add ?_ ?_).sub ?_
  · by_cases h1 : j = finNext hn i
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val + 1 = n
      · simp only [h2, ↓reduceIte]; exact hθ
      · simp only [h2, ↓reduceIte]; exact analyticAt_const
    · simp only [h1, ↓reduceIte]; exact analyticAt_const
  · by_cases h1 : j = (finNext hn).symm i
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = 0
      · simp only [h2, ↓reduceIte]; exact hθ.inv hθ0
      · simp only [h2, ↓reduceIte]; exact analyticAt_const
    · simp only [h1, ↓reduceIte]; exact analyticAt_const
  · by_cases h1 : j = i
    · simp only [h1, ↓reduceIte]; exact hm i
    · simp only [h1, ↓reduceIte]; exact analyticAt_const

end AnalyticMatrix

/-! ### 3. Local holomorphic eigenvalue, eigenvectors, and `jetScalar` -/

section HoloBranchJetScalar

/-- Cayley-Hamilton eigenvector identity for a `2 × 2` determinant-1 matrix. -/
private lemma sl2_mul_col_eigenvector {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (hdet : M.det = 1) (μ : K) (hμ0 : μ ≠ 0)
    (htr : μ + μ⁻¹ = M.trace) (c : Fin 2) :
    M *ᵥ (fun r => (M - μ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K)) r c) =
      μ • (fun r => (M - μ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K)) r c) := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  have hμ : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  funext r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases r <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h01, h10]
  · linear_combination M 0 0 * (-htr) - hdet + hμ
  · linear_combination M 0 1 * (-htr)
  · linear_combination M 1 0 * (-htr)
  · linear_combination M 1 1 * (-htr) - hdet + hμ

/-- Local holomorphic eigenvalue, normalized eigenvectors, and `jetScalar` on a `SaddleBranch`. -/
theorem exists_holo_jetScalar_on_branch {d : SineSchedule} (b : SaddleBranch d) :
    ∃ (r₁ : ℝ) (_ : 0 < r₁) (_ : r₁ ≤ b.r)
      (lamC : ℂ → ℂ) (yC wC : ℂ → Fin b.n → ℂ) (SC : ℂ → ℂ),
      AnalyticOnNhd ℂ lamC (Metric.ball (b.A₀ : ℂ) r₁) ∧
      (∀ k : Fin b.n, AnalyticOnNhd ℂ (fun z => yC z k) (Metric.ball (b.A₀ : ℂ) r₁)) ∧
      (∀ k : Fin b.n, AnalyticOnNhd ℂ (fun z => wC z k) (Metric.ball (b.A₀ : ℂ) r₁)) ∧
      AnalyticOnNhd ℂ SC (Metric.ball (b.A₀ : ℂ) r₁) ∧
      (∀ z ∈ Metric.ball (b.A₀ : ℂ) r₁,
        lamC z ≠ 0 ∧ lamC z ≠ 1 ∧ lamC z ^ 2 + lamC z + 1 ≠ 0 ∧
        lamC z + (lamC z)⁻¹ = b.cTrace z ∧
        cyclicOp b.hn (b.cM z) (lamC z) *ᵥ yC z = 0 ∧
        cyclicOp b.hn (b.cM z) (lamC z)⁻¹ *ᵥ wC z = 0 ∧
        (cyclicOp b.hn (b.cM z) 1).det ≠ 0 ∧
        (cyclicOp b.hn (b.cM z) (lamC z ^ 2)).det ≠ 0 ∧
        cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 0 *
          cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 1 -
        cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 1 *
          cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 0 = 1 ∧
        SC z = jetScalar b.hn (b.cM z) (b.cG z) (b.cJ z) (lamC z) (yC z) (wC z)) ∧
      (∀ A ∈ Ioo (b.A₀ - r₁) (b.A₀ + r₁), ∀ (lam : ℝ) (y w : Fin b.n → ℝ),
        |lam| < 1 → lam + lam⁻¹ = b.rTrace A →
        let mR : Fin b.n → ℝ := fun k =>
          2 + A * d.entry (b.i₀.val + k.val) *
            Real.cos (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1
        let gR : Fin b.n → ℝ := fun k =>
          -(A * d.entry (b.i₀.val + k.val) *
            Real.sin (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1)
        let jR : Fin b.n → ℝ := fun k =>
          -(A * d.entry (b.i₀.val + k.val) *
            Real.cos (scheduleLiftIter A d b.i₀.val k.val (b.zR A)).1)
        cyclicOp b.hn mR lam *ᵥ y = 0 →
        cyclicOp b.hn mR lam⁻¹ *ᵥ w = 0 →
        cyclicState b.hn lam⁻¹ w ⟨0, b.hn⟩ 0 * cyclicState b.hn lam y ⟨0, b.hn⟩ 1 -
          cyclicState b.hn lam⁻¹ w ⟨0, b.hn⟩ 1 * cyclicState b.hn lam y ⟨0, b.hn⟩ 0 = 1 →
        SC (A : ℂ) = ((jetScalar b.hn mR gR jR lam y w : ℝ) : ℂ)) := by
  let z₀ : ℂ := (b.A₀ : ℂ)
  have hA₀_mem : b.A₀ ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) := ⟨by linarith [b.hr], by linarith [b.hr]⟩
  have hz₀_ball : z₀ ∈ Metric.ball (b.A₀ : ℂ) b.r := by simp [z₀, b.hr]
  have hhyp0 : 2 < |b.rTrace b.A₀| := b.h_hyp b.A₀ hA₀_mem
  have hdisc0_pos : 0 < (b.rTrace b.A₀) ^ 2 - 4 := by
    have : 4 < (b.rTrace b.A₀) ^ 2 := by nlinarith [sq_abs (b.rTrace b.A₀)]
    linarith
  let disc : ℂ → ℂ := fun z => (b.cTrace z) ^ 2 - 4
  have hdisc0 : disc z₀ = (((b.rTrace b.A₀) ^ 2 - 4 : ℝ) : ℂ) := by
    simp only [disc, z₀, b.cTrace_ofReal hA₀_mem, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have hdisc0_slit : disc z₀ ∈ Complex.slitPlane := by
    rw [hdisc0]; left; rw [Complex.ofReal_re]; exact hdisc0_pos
  have hdisc_an : AnalyticOnNhd ℂ disc (Metric.ball z₀ b.r) := fun z hz =>
    ((b.cTrace_analyticAt hz).pow 2).sub analyticAt_const
  let sqD : ℂ → ℂ := fun z => Complex.exp ((1 / 2 : ℂ) * Complex.log (disc z))
  let lamC : ℂ → ℂ := fun z => (b.cTrace z + sqD z) / 2
  have hlog_an : AnalyticAt ℂ Complex.log (disc z₀) :=
    DifferentiableOn.analyticAt (fun w hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
      (Complex.isOpen_slitPlane.mem_nhds hdisc0_slit)
  have hsqD_an0 : AnalyticAt ℂ sqD z₀ :=
    (Complex.differentiable_exp.analyticAt _).comp
      (analyticAt_const.mul (hlog_an.comp (hdisc_an z₀ hz₀_ball)))
  have hlam_an0 : AnalyticAt ℂ lamC z₀ :=
    ((b.cTrace_analyticAt hz₀_ball).add hsqD_an0).div analyticAt_const two_ne_zero
  have hsqD_sq : ∀ᶠ z in 𝓝 z₀, sqD z ^ 2 = disc z := by
    have hne : ∀ᶠ z in 𝓝 z₀, disc z ≠ 0 :=
      (hdisc_an z₀ hz₀_ball).continuousAt.eventually_ne
        (by rw [hdisc0]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hdisc0_pos))
    filter_upwards [hne] with z hz
    dsimp only [sqD]
    rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (disc z) + (1 / 2 : ℂ) * Complex.log (disc z) =
      Complex.log (disc z) by ring, Complex.exp_log hz]
  have hlam0_real_val : lamC z₀ = (((b.rTrace b.A₀ + Real.sqrt ((b.rTrace b.A₀) ^ 2 - 4)) / 2 : ℝ) : ℂ) := by
    have hsq0 : sqD z₀ = ((Real.sqrt ((b.rTrace b.A₀) ^ 2 - 4) : ℝ) : ℂ) := by
      dsimp only [sqD]; rw [hdisc0, ← Complex.ofReal_log (le_of_lt hdisc0_pos),
        show (1 / 2 : ℂ) * (Real.log ((b.rTrace b.A₀) ^ 2 - 4) : ℂ) =
          ((Real.log ((b.rTrace b.A₀) ^ 2 - 4) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdisc0_pos]; ring_nf
    simp only [lamC, z₀, b.cTrace_ofReal hA₀_mem, hsq0, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_ofNat]
  have hlam0_abs_gt1 : 1 < |(b.rTrace b.A₀ + Real.sqrt ((b.rTrace b.A₀) ^ 2 - 4)) / 2| ∨
      |(b.rTrace b.A₀ + Real.sqrt ((b.rTrace b.A₀) ^ 2 - 4)) / 2| < 1 := by
    set t := b.rTrace b.A₀; set s := Real.sqrt (t ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc0_pos
    have hs_sq : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc0_pos)
    rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at hhyp0; linarith) with ht | ht
    · right
      have ht2 : t < -2 := by rw [abs_of_neg ht] at hhyp0; linarith
      have hs_lt : s < -t := by nlinarith
      have hprod : ((t + s) / 2) * ((t - s) / 2) = 1 := by nlinarith
      have hneg : (t + s) / 2 < 0 := by linarith
      have hgt : -1 < (t + s) / 2 := by
        have hlt : (t - s) / 2 < -1 := by linarith
        nlinarith
      rw [abs_of_neg hneg]; linarith
    · left
      have ht2 : 2 < t := by rw [abs_of_pos ht] at hhyp0; linarith
      rw [abs_of_pos (by linarith)]; linarith
  have hlam0_ne0 : lamC z₀ ≠ 0 := by
    have hprod : lamC z₀ * ((b.cTrace z₀ - sqD z₀) / 2) = 1 := by
      have h0 := hsqD_sq.self_of_nhds
      dsimp only [lamC, disc] at h0 ⊢; linear_combination -h0 / 4
    exact left_ne_zero_of_mul_eq_one hprod
  have hlam0_ne_inv : lamC z₀ ≠ (lamC z₀)⁻¹ := by
    rw [hlam0_real_val]
    set r0 := (b.rTrace b.A₀ + Real.sqrt ((b.rTrace b.A₀) ^ 2 - 4)) / 2
    intro h
    have hr0_ne : r0 ≠ 0 := fun h0 => hlam0_ne0 (by rw [hlam0_real_val, h0]; simp)
    have h1 : r0 = r0⁻¹ := Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using h)
    have hsq : r0 ^ 2 = 1 := by
      have := congrArg (· * r0) h1; rw [inv_mul_cancel₀ hr0_ne, ← sq] at this; exact this
    have habs : |r0| = 1 := by
      have hsq2 : |r0| ^ 2 = 1 := by rw [sq_abs, hsq]
      nlinarith [abs_nonneg r0]
    rcases hlam0_abs_gt1 with h1 | h1 <;> linarith
  have hlam0_ne1 : lamC z₀ ≠ 1 := fun h1 => hlam0_ne_inv (by rw [h1, _root_.inv_one])
  have hlam0_sq_ne : lamC z₀ ^ 2 + lamC z₀ + 1 ≠ 0 := by
    rw [hlam0_real_val]
    set r0 := (b.rTrace b.A₀ + Real.sqrt ((b.rTrace b.A₀) ^ 2 - 4)) / 2
    intro h; have hR : r0 ^ 2 + r0 + 1 = 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (r0 + 1 / 2)]
  -- Pick nonzero columns of `M(z₀) - lam⁻¹ I` and `M(z₀) - lam I`
  let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z => cyclicMonodromy (b.cM z)
  have hM_det : ∀ z, (M z).det = 1 := fun z => by
    dsimp only [M]; rw [b.cMonodromy_eq z]; exact cScheduleLiftDerivIter_det z d b.i₀.val b.n (b.zC z)
  have hM_an : ∀ r s : Fin 2, AnalyticOnNhd ℂ (fun z => M z r s) (Metric.ball z₀ b.r) := fun r s z hz => by
    have hpre : ∀ k : ℕ, (hk : k ≤ b.n) → ∀ u v : Fin 2,
        AnalyticAt ℂ (fun w => cyclicMonoPrefix (b.cM w) k hk u v) z := by
      intro k; induction k with
      | zero => intro _ _ _; exact analyticAt_const
      | succ k ih =>
        intro hk u v; simp only [cyclicMonoPrefix, Matrix.mul_apply, Fin.sum_univ_two]
        have hst : ∀ a c : Fin 2, AnalyticAt ℂ (fun w => stepMat (b.cM w ⟨k, hk⟩) a c) z := fun a c => by
          fin_cases a <;> fin_cases c
          · exact b.cM_analyticAt ⟨k, hk⟩ hz
          · exact analyticAt_const
          · exact analyticAt_const
          · exact analyticAt_const
        exact ((hst u 0).mul (ih (Nat.le_of_succ_le hk) 0 v)).add
          ((hst u 1).mul (ih (Nat.le_of_succ_le hk) 1 v))
    exact hpre b.n le_rfl r s
  have hlam_tr_ev : ∀ᶠ z in 𝓝 z₀, lamC z ≠ 0 ∧ lamC z + (lamC z)⁻¹ = b.cTrace z := by
    filter_upwards [hsqD_sq] with z hsq
    have hprod : lamC z * ((b.cTrace z - sqD z) / 2) = 1 := by
      dsimp only [lamC, disc] at hsq ⊢; linear_combination -hsq / 4
    have hne : lamC z ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    refine ⟨hne, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hprod]; dsimp only [lamC]; ring
  have hlam0_tr : lamC z₀ + (lamC z₀)⁻¹ = b.cTrace z₀ := hlam_tr_ev.self_of_nhds.2
  have hcol_y : ∃ cy : Fin 2, (fun r => (M z₀ - (lamC z₀)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r cy) ≠ 0 := by
    by_contra h; push Not at h
    have hzero : M z₀ = (lamC z₀)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.ext fun r c => sub_eq_zero.mp (congrFun (h c) r)
    have htr : (M z₀).trace = 2 * (lamC z₀)⁻¹ := by rw [hzero, Matrix.trace_fin_two]; simp; ring
    have htr2 : (M z₀).trace = b.cTrace z₀ := b.cMonodromy_trace z₀
    exact hlam0_ne_inv (by linear_combination hlam0_tr - htr2 + htr)
  have hcol_w : ∃ cw : Fin 2, (fun r => (M z₀ - lamC z₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r cw) ≠ 0 := by
    by_contra h; push Not at h
    have hzero : M z₀ = lamC z₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.ext fun r c => sub_eq_zero.mp (congrFun (h c) r)
    have htr : (M z₀).trace = 2 * lamC z₀ := by rw [hzero, Matrix.trace_fin_two]; simp; ring
    have htr2 : (M z₀).trace = b.cTrace z₀ := b.cMonodromy_trace z₀
    exact hlam0_ne_inv (by linear_combination -hlam0_tr + htr2 - htr)
  obtain ⟨cy, hcy⟩ := hcol_y
  obtain ⟨cw, hcw⟩ := hcol_w
  let vy : ℂ → Fin 2 → ℂ := fun z r => (M z - (lamC z)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r cy
  let vw : ℂ → Fin 2 → ℂ := fun z r => (M z - lamC z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) r cw
  let Δ : ℂ → ℂ := fun z => vw z 0 * vy z 1 - vw z 1 * vy z 0
  have hΔ0_ne : Δ z₀ ≠ 0 := by
    have hMy : M z₀ *ᵥ vy z₀ = lamC z₀ • vy z₀ :=
      sl2_mul_col_eigenvector (M z₀) (hM_det z₀) (lamC z₀) hlam0_ne0
        (by rw [b.cMonodromy_trace]; exact hlam0_tr) cy
    have hMw : M z₀ *ᵥ vw z₀ = (lamC z₀)⁻¹ • vw z₀ := by
      have h := sl2_mul_col_eigenvector (M z₀) (hM_det z₀) (lamC z₀)⁻¹ (inv_ne_zero hlam0_ne0)
        (by rw [inv_inv, add_comm, b.cMonodromy_trace]; exact hlam0_tr) cw
      simpa only [inv_inv] using h
    intro hΔ0
    have hΔ0' : vw z₀ 0 * vy z₀ 1 - vw z₀ 1 * vy z₀ 0 = 0 := hΔ0
    have hcollin : ∀ r : Fin 2, vw z₀ 0 * vy z₀ r = vy z₀ 0 * vw z₀ r ∧
        vw z₀ 1 * vy z₀ r = vy z₀ 1 * vw z₀ r := fun r => by
      fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor
      · ring
      · linear_combination -hΔ0'
      · linear_combination hΔ0'
      · ring
    have hprop : ∀ a c : ℂ, a • vy z₀ = c • vw z₀ → a = 0 ∧ c = 0 := fun a c hac => by
      have h1 : (lamC z₀ * a) • vy z₀ = ((lamC z₀)⁻¹ * c) • vw z₀ := by
        have hMab := congrArg (M z₀ *ᵥ ·) hac
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hMy, hMw, smul_smul, smul_smul,
          mul_comm a, mul_comm c] at hMab
        exact hMab
      have h2 : ∀ r : Fin 2, ((lamC z₀ - (lamC z₀)⁻¹) * a) * vy z₀ r = 0 := fun r => by
        have h1r := congrFun h1 r; have hacr := congrFun hac r
        simp only [Pi.smul_apply, smul_eq_mul] at h1r hacr
        linear_combination h1r - (lamC z₀)⁻¹ * hacr
      have ha0 : a = 0 := by
        by_contra ha
        have hcoeff : (lamC z₀ - (lamC z₀)⁻¹) * a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hlam0_ne_inv) ha
        apply hcy; ext r; exact (mul_eq_zero.mp (h2 r)).resolve_left hcoeff
      have hc0 : c = 0 := by
        rw [ha0, zero_smul] at hac
        by_contra hc
        apply hcw; ext r; exact (mul_eq_zero.mp (congrFun hac.symm r)).resolve_left hc
      exact ⟨ha0, hc0⟩
    have h0 := hprop (vw z₀ 0) (vy z₀ 0) (funext fun r => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact (hcollin r).1)
    have h1 := hprop (vw z₀ 1) (vy z₀ 1) (funext fun r => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact (hcollin r).2)
    apply hcw; ext r; fin_cases r
    · exact h0.1
    · exact h1.1
  let yC : ℂ → Fin b.n → ℂ := fun z k => (cyclicMonoPrefix (b.cM z) k.val (le_of_lt k.isLt) *ᵥ vy z) 0
  let wC : ℂ → Fin b.n → ℂ := fun z k => (Δ z)⁻¹ * (cyclicMonoPrefix (b.cM z) k.val (le_of_lt k.isLt) *ᵥ vw z) 0
  have hvy_an : ∀ r : Fin 2, AnalyticAt ℂ (fun z => vy z r) z₀ := fun r =>
    (hM_an r cy z₀ hz₀_ball).sub ((hlam_an0.inv hlam0_ne0).mul analyticAt_const)
  have hvw_an : ∀ r : Fin 2, AnalyticAt ℂ (fun z => vw z r) z₀ := fun r =>
    (hM_an r cw z₀ hz₀_ball).sub (hlam_an0.mul analyticAt_const)
  have hΔ_an : AnalyticAt ℂ Δ z₀ :=
    ((hvw_an 0).mul (hvy_an 1)).sub ((hvw_an 1).mul (hvy_an 0))
  have hpre_an0 : ∀ k : Fin b.n, ∀ r s : Fin 2,
      AnalyticAt ℂ (fun z => cyclicMonoPrefix (b.cM z) k.val (le_of_lt k.isLt) r s) z₀ := fun k => by
    have hgen : ∀ m : ℕ, (hm : m ≤ b.n) → ∀ r s : Fin 2,
        AnalyticAt ℂ (fun z => cyclicMonoPrefix (b.cM z) m hm r s) z₀ := by
      intro m; induction m with
      | zero => intro _ _ _; exact analyticAt_const
      | succ m ih =>
        intro hm r s; simp only [cyclicMonoPrefix, Matrix.mul_apply, Fin.sum_univ_two]
        have hst : ∀ a c : Fin 2, AnalyticAt ℂ (fun w => stepMat (b.cM w ⟨m, hm⟩) a c) z₀ := fun a c => by
          fin_cases a <;> fin_cases c
          · exact b.cM_analyticAt ⟨m, hm⟩ hz₀_ball
          · exact analyticAt_const
          · exact analyticAt_const
          · exact analyticAt_const
        exact ((hst r 0).mul (ih (Nat.le_of_succ_le hm) 0 s)).add
          ((hst r 1).mul (ih (Nat.le_of_succ_le hm) 1 s))
    exact hgen k.val (le_of_lt k.isLt)
  have hyC_an0 : ∀ k : Fin b.n, AnalyticAt ℂ (fun z => yC z k) z₀ := fun k => by
    dsimp only [yC]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hpre_an0 k 0 0).mul (hvy_an 0)).add ((hpre_an0 k 0 1).mul (hvy_an 1))
  have hwC_an0 : ∀ k : Fin b.n, AnalyticAt ℂ (fun z => wC z k) z₀ := fun k => by
    dsimp only [wC]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (hΔ_an.inv hΔ0_ne).mul (((hpre_an0 k 0 0).mul (hvw_an 0)).add ((hpre_an0 k 0 1).mul (hvw_an 1)))
  let SC : ℂ → ℂ := fun z => jetScalar b.hn (b.cM z) (b.cG z) (b.cJ z) (lamC z) (yC z) (wC z)
  have hdet0 : (cyclicOp b.hn (b.cM z₀) 1).det ≠ 0 ∧ (cyclicOp b.hn (b.cM z₀) (lamC z₀ ^ 2)).det ≠ 0 :=
    cyclicOp_one_and_sq_det_ne_zero b.hn (b.cM z₀) hlam0_ne0
      (by rw [b.cMonodromy_trace]; exact hlam0_tr.symm) hlam0_ne1 hlam0_sq_ne
  have hSC_an0 : AnalyticAt ℂ SC z₀ := by
    have hA2_an := analyticAt_cyclicOp_entry b.hn (fun k => b.cM_analyticAt k hz₀_ball)
      (hlam_an0.pow 2) (pow_ne_zero 2 hlam0_ne0)
    have hA1_an := analyticAt_cyclicOp_entry b.hn (fun k => b.cM_analyticAt k hz₀_ball)
      analyticAt_const one_ne_zero
    have ha_an := analyticAt_matrix_inv_mulVec hA2_an
      (fun k => ((b.cG_analyticAt k hz₀_ball).mul ((hyC_an0 k).pow 2)).div analyticAt_const two_ne_zero)
      hdet0.2
    have hu_an := analyticAt_matrix_inv_mulVec hA1_an
      (fun k => (b.cG_analyticAt k hz₀_ball).mul ((hyC_an0 k).mul (hwC_an0 k)))
      hdet0.1
    dsimp only [SC, jetScalar]
    exact analyticAt_finset_sum fun k _ =>
      ((b.cG_analyticAt k hz₀_ball).mul
        ((((hyC_an0 k).mul (hwC_an0 k)).mul (hu_an k)).add (((hwC_an0 k).pow 2).mul (ha_an k)))).add
      (((b.cJ_analyticAt k hz₀_ball).mul (((hyC_an0 k).mul (hwC_an0 k)).pow 2)).div analyticAt_const two_ne_zero)
  have hev_all : ∀ᶠ z in 𝓝 z₀,
      z ∈ Metric.ball z₀ b.r ∧
      AnalyticAt ℂ lamC z ∧
      (∀ k : Fin b.n, AnalyticAt ℂ (fun w => yC w k) z) ∧
      (∀ k : Fin b.n, AnalyticAt ℂ (fun w => wC w k) z) ∧
      AnalyticAt ℂ SC z ∧
      lamC z ≠ 0 ∧ lamC z ≠ 1 ∧ lamC z ^ 2 + lamC z + 1 ≠ 0 ∧
      lamC z + (lamC z)⁻¹ = b.cTrace z ∧
      Δ z ≠ 0 := by
    have hy_ev : ∀ᶠ z in 𝓝 z₀, ∀ k : Fin b.n, AnalyticAt ℂ (fun w => yC w k) z :=
      eventually_all.mpr fun k => (hyC_an0 k).eventually_analyticAt
    have hw_ev : ∀ᶠ z in 𝓝 z₀, ∀ k : Fin b.n, AnalyticAt ℂ (fun w => wC w k) z :=
      eventually_all.mpr fun k => (hwC_an0 k).eventually_analyticAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀_ball,
      hlam_an0.eventually_analyticAt, hy_ev, hw_ev, hSC_an0.eventually_analyticAt,
      hlam_tr_ev,
      hlam_an0.continuousAt.eventually_ne hlam0_ne1,
      ((hlam_an0.pow 2).add hlam_an0 |>.add analyticAt_const).continuousAt.eventually_ne hlam0_sq_ne,
      hΔ_an.continuousAt.eventually_ne hΔ0_ne] with
      z hzB hlamA hyA hwA hSCA htr hne1 hsq hΔne
    exact ⟨hzB, hlamA, hyA, hwA, hSCA, htr.1, hne1, hsq, htr.2, hΔne⟩
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  let r₁ : ℝ := min r₁' b.r
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos b.hr
  have hr₁_le : r₁ ≤ b.r := min_le_right _ _
  have hr₁_le' : r₁ ≤ r₁' := min_le_left _ _
  have hmem : ∀ z ∈ Metric.ball z₀ r₁, z ∈ Metric.ball z₀ r₁' :=
    fun z hz => Metric.ball_subset_ball hr₁_le' hz
  have hprops : ∀ z ∈ Metric.ball z₀ r₁,
      lamC z ≠ 0 ∧ lamC z ≠ 1 ∧ lamC z ^ 2 + lamC z + 1 ≠ 0 ∧
      lamC z + (lamC z)⁻¹ = b.cTrace z ∧
      cyclicOp b.hn (b.cM z) (lamC z) *ᵥ yC z = 0 ∧
      cyclicOp b.hn (b.cM z) (lamC z)⁻¹ *ᵥ wC z = 0 ∧
      (cyclicOp b.hn (b.cM z) 1).det ≠ 0 ∧
      (cyclicOp b.hn (b.cM z) (lamC z ^ 2)).det ≠ 0 ∧
      cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 0 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 1 -
      cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 1 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 0 = 1 ∧
      SC z = jetScalar b.hn (b.cM z) (b.cG z) (b.cJ z) (lamC z) (yC z) (wC z) := fun z hz => by
    obtain ⟨_, _, _, _, _, hne0, hne1, hsq, htr, hΔne⟩ := hr₁'_sub z (hmem z hz)
    have hMy : M z *ᵥ vy z = lamC z • vy z :=
      sl2_mul_col_eigenvector (M z) (hM_det z) (lamC z) hne0
        (by rw [b.cMonodromy_trace]; exact htr) cy
    have hMw : M z *ᵥ vw z = (lamC z)⁻¹ • vw z := by
      have h := sl2_mul_col_eigenvector (M z) (hM_det z) (lamC z)⁻¹ (inv_ne_zero hne0)
        (by rw [inv_inv, add_comm, b.cMonodromy_trace]; exact htr) cw
      simpa only [inv_inv] using h
    have hy_ev := cyclicOp_ker_of_eigenvector b.hn (b.cM z) hne0 hMy
    have hMw_scaled : M z *ᵥ ((Δ z)⁻¹ • vw z) = (lamC z)⁻¹ • ((Δ z)⁻¹ • vw z) := by
      rw [Matrix.mulVec_smul, hMw, smul_comm]
    have hw_ev := cyclicOp_ker_of_eigenvector b.hn (b.cM z) (inv_ne_zero hne0) hMw_scaled
    have hwC_eq : wC z = fun k => (cyclicMonoPrefix (b.cM z) k.val (le_of_lt k.isLt) *ᵥ ((Δ z)⁻¹ • vw z)) 0 :=
      funext fun k => by simp only [wC, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hdetz := cyclicOp_one_and_sq_det_ne_zero b.hn (b.cM z) hne0
      (by rw [b.cMonodromy_trace]; exact htr.symm) hne1 hsq
    have hwr : cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 0 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 1 -
        cyclicState b.hn (lamC z)⁻¹ (wC z) ⟨0, b.hn⟩ 1 *
        cyclicState b.hn (lamC z) (yC z) ⟨0, b.hn⟩ 0 = 1 := by
      rw [hwC_eq, hw_ev.2.1, hy_ev.2.1]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : (Δ z)⁻¹ * vw z 0 * vy z 1 - (Δ z)⁻¹ * vw z 1 * vy z 0 = (Δ z)⁻¹ * Δ z := by
        dsimp only [Δ]; ring
      rw [this, inv_mul_cancel₀ hΔne]
    exact ⟨hne0, hne1, hsq, htr, hy_ev.1, hwC_eq ▸ hw_ev.1, hdetz.1, hdetz.2, hwr, rfl⟩
  refine ⟨r₁, hr₁_pos, hr₁_le, lamC, yC, wC, SC,
    fun z hz => (hr₁'_sub z (hmem z hz)).2.1,
    fun k z hz => (hr₁'_sub z (hmem z hz)).2.2.1 k,
    fun k z hz => (hr₁'_sub z (hmem z hz)).2.2.2.1 k,
    fun z hz => (hr₁'_sub z (hmem z hz)).2.2.2.2.1,
    hprops, ?_⟩
  intro A hA lam y w hlam_lt hlam_tr mR gR jR hyR hwR hwrR
  have hA_ball : (A : ℂ) ∈ Metric.ball z₀ r₁ := by
    rw [Metric.mem_ball, Complex.dist_eq, show (A : ℂ) - z₀ = ((A - b.A₀ : ℝ) : ℂ) by simp [z₀],
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
  have hA_b : A ∈ Ioo (b.A₀ - b.r) (b.A₀ + b.r) := ⟨by linarith [hA.1], by linarith [hA.2]⟩
  obtain ⟨hne0, hne1, hsq, htr, hyC_ker, hwC_ker, hd1, hd2, hwrC, hSC_eq⟩ := hprops (A : ℂ) hA_ball
  have hlamR_ne0 : lam ≠ 0 := by
    intro h0; rw [h0, zero_add, _root_.inv_zero] at hlam_tr
    have hh := b.h_hyp A hA_b; change 2 < |b.rTrace A| at hh; rw [← hlam_tr, abs_zero] at hh; linarith
  have hlamR_ne1 : lam ≠ 1 := fun h1 => by rw [h1, abs_one] at hlam_lt; exact lt_irrefl 1 hlam_lt
  have hlamR_sq : lam ^ 2 + lam + 1 ≠ 0 := fun h => by nlinarith [sq_nonneg (lam + 1 / 2)]
  have hdetR := cyclicOp_one_and_sq_det_ne_zero b.hn mR hlamR_ne0
    (by
      have hM_eq : cyclicMonodromy mR = scheduleLiftDerivIter A d b.i₀.val b.n (b.zR A) := by
        have hpre : ∀ k : ℕ, (hk : k ≤ b.n) →
            cyclicMonoPrefix mR k hk = scheduleLiftDerivIter A d b.i₀.val k (b.zR A) := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk; simp only [cyclicMonoPrefix, scheduleLiftDerivIter, ih (Nat.le_of_succ_le hk)]
            have hnat : ((b.i₀.val : ℤ) + (k : ℤ)).natAbs = b.i₀.val + k := by omega
            simp only [stepMat, scheduleLiftDeriv, mR, hnat]
        exact hpre b.n le_rfl
      rw [hM_eq]; exact hlam_tr.symm)
    hlamR_ne1 hlamR_sq
  have hm_map : Complex.ofRealHom ∘ mR = b.cM (A : ℂ) := funext fun k => (b.cM_ofReal k hA_b).symm
  have hg_map : Complex.ofRealHom ∘ gR = b.cG (A : ℂ) := funext fun k => (b.cG_ofReal k hA_b).symm
  have hj_map : Complex.ofRealHom ∘ jR = b.cJ (A : ℂ) := funext fun k => (b.cJ_ofReal k hA_b).symm
  have hmap_S := jetScalar_map Complex.ofRealHom b.hn mR gR jR lam y w hdetR.1 hdetR.2
  rw [hm_map, hg_map, hj_map] at hmap_S
  rw [hSC_eq]; change jetScalar _ _ _ _ _ _ _ = Complex.ofRealHom (jetScalar _ _ _ _ _ _ _); rw [hmap_S]
  simp only [Complex.ofRealHom_eq_coe]
  have hy_map : cyclicOp b.hn (b.cM (A : ℂ)) (lam : ℂ) *ᵥ (Complex.ofRealHom ∘ y) = 0 := funext fun k => by
    have h1 := congrArg Complex.ofRealHom (congrFun hyR k)
    simpa only [cyclicOp_mulVec, Function.comp_apply, Pi.zero_apply, map_sub, map_add, map_mul,
      apply_ite Complex.ofRealHom, map_one, map_inv₀, map_zero, Complex.ofRealHom_eq_coe,
      b.cM_ofReal k hA_b] using h1
  have hw_map : cyclicOp b.hn (b.cM (A : ℂ)) (lam : ℂ)⁻¹ *ᵥ (Complex.ofRealHom ∘ w) = 0 := funext fun k => by
    have h1 := congrArg Complex.ofRealHom (congrFun hwR k)
    simpa only [cyclicOp_mulVec, Function.comp_apply, Pi.zero_apply, map_sub, map_add, map_mul,
      apply_ite Complex.ofRealHom, map_one, map_inv₀, map_zero, Complex.ofRealHom_eq_coe,
      b.cM_ofReal k hA_b] using h1
  have hwr_map : cyclicState b.hn (lam : ℂ)⁻¹ (Complex.ofRealHom ∘ w) ⟨0, b.hn⟩ 0 *
      cyclicState b.hn (lam : ℂ) (Complex.ofRealHom ∘ y) ⟨0, b.hn⟩ 1 -
      cyclicState b.hn (lam : ℂ)⁻¹ (Complex.ofRealHom ∘ w) ⟨0, b.hn⟩ 1 *
      cyclicState b.hn (lam : ℂ) (Complex.ofRealHom ∘ y) ⟨0, b.hn⟩ 0 = 1 := by
    have h1 := congrArg Complex.ofRealHom hwrR
    simpa only [cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Function.comp_apply, map_sub, map_mul, map_inv₀, map_one, Complex.ofRealHom_eq_coe] using h1
  have hroots : lamC (A : ℂ) = (lam : ℂ) ∨ lamC (A : ℂ) = (lam : ℂ)⁻¹ := by
    have htr_eq : lamC (A : ℂ) + (lamC (A : ℂ))⁻¹ = (lam : ℂ) + (lam : ℂ)⁻¹ := by
      rw [htr, b.cTrace_ofReal hA_b, ← hlam_tr]; push_cast; rfl
    have hfac : (lamC (A : ℂ) - (lam : ℂ)) * (lamC (A : ℂ) - (lam : ℂ)⁻¹) = 0 := by
      have h1 := congrArg (· * lamC (A : ℂ)) htr_eq
      rw [add_mul, inv_mul_cancel₀ hne0] at h1
      have h2 : (lam : ℂ) * (lam : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlamR_ne0)
      linear_combination h1 + h2
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact sub_eq_zero.mp h
  have hlamC_ne_inv : lamC (A : ℂ) ≠ (lamC (A : ℂ))⁻¹ := by
    intro h
    have h2 : (lamC (A : ℂ)) ^ 2 = 1 := by
      have := congrArg (· * lamC (A : ℂ)) h; rw [inv_mul_cancel₀ hne0, ← sq] at this; exact this
    have htr2 : b.cTrace (A : ℂ) ^ 2 = 4 := by rw [← htr, ← h]; linear_combination 4 * h2
    have htrR2 : b.rTrace A ^ 2 = 4 := by rw [b.cTrace_ofReal hA_b] at htr2; exact_mod_cast htr2
    have hh := b.h_hyp A hA_b; change 2 < |b.rTrace A| at hh; nlinarith [sq_abs (b.rTrace A)]
  rcases hroots with hroot | hroot
  · rw [hroot] at hyC_ker hwC_ker hwrC hlamC_ne_inv ⊢
    exact jetScalar_eq_of_normalized b.hn (b.cM (A : ℂ)) (b.cG (A : ℂ)) (b.cJ (A : ℂ))
      (Complex.ofReal_ne_zero.mpr hlamR_ne0) hlamC_ne_inv hy_map hw_map hyC_ker hwC_ker hwr_map hwrC
  · rw [hroot] at hyC_ker hwC_ker hwrC hlamC_ne_inv ⊢
    have hlamC_inv_ne : (lam : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hlamR_ne0)
    rw [← jetScalar_swap_inv b.hn (b.cM (A : ℂ)) (b.cG (A : ℂ)) (b.cJ (A : ℂ))
      (lam : ℂ) (Complex.ofRealHom ∘ y) (Complex.ofRealHom ∘ w)]
    have hneg_wr : cyclicState b.hn (lam : ℂ)⁻¹⁻¹ (fun i => -((Complex.ofRealHom ∘ y) i)) ⟨0, b.hn⟩ 0 *
        cyclicState b.hn (lam : ℂ)⁻¹ (Complex.ofRealHom ∘ w) ⟨0, b.hn⟩ 1 -
        cyclicState b.hn (lam : ℂ)⁻¹⁻¹ (fun i => -((Complex.ofRealHom ∘ y) i)) ⟨0, b.hn⟩ 1 *
        cyclicState b.hn (lam : ℂ)⁻¹ (Complex.ofRealHom ∘ w) ⟨0, b.hn⟩ 0 = 1 := by
      simp only [inv_inv, cyclicState, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte] at hwr_map ⊢
      linear_combination hwr_map
    have hneg_ker : cyclicOp b.hn (b.cM (A : ℂ)) (lam : ℂ)⁻¹⁻¹ *ᵥ (fun i => -((Complex.ofRealHom ∘ y) i)) = 0 := by
      rw [inv_inv, show (fun i => -((Complex.ofRealHom ∘ y) i)) = -(Complex.ofRealHom ∘ y) from rfl,
        Matrix.mulVec_neg, hy_map, neg_zero]
    exact jetScalar_eq_of_normalized b.hn (b.cM (A : ℂ)) (b.cG (A : ℂ)) (b.cJ (A : ℂ))
      hlamC_inv_ne hlamC_ne_inv hw_map hneg_ker hyC_ker hwC_ker hneg_wr hwrC

end HoloBranchJetScalar
end SmallParameterStandardMap.Rigidity.R08
