module

public import SmallParameterStandardMap.Convergence.R22.Step4b1_OutwardPastSumLim

@[expose] public section

/-!
# R22 Step 4b2a: Inverse-Step Secant Identity & Integer-Shift Canonical Transport (`R22` L134–136)

Proves the algebraic and canonical-transport foundations for the sampled line derivative:
1. `invStepDerivMat`, `invStepDerivMatD`, `invStepDerivMat_eq_inv_scheduleLiftDeriv`, and
   `neg_det2_conj_invStepDerivMatD_eq`: exact identity matching the negative outward local-form
   summand `-det2 (B e_next) (B * DA_inv[v] * B⁻¹ * (B e_cur))` with
   `B.det * det2 e_cur (scheduleLiftDeriv2 A d idx z_next v_next e_next)`.
2. `scheduleVarPast_zero_eq_vecPast`, `canonVecOrb`, `canonCurve_orb_eq_twoSided`,
   `canonVecOrb_step`, `canonCurve_deriv_step`, and `scheduleSignedSecant_shift_one_canon`.
3. `canonPhysStepMat`, `canonPhysTransferToZero`, and `canonPhysTransferToZero_secant`: exact
   transport of `(E_k, E_k')` from any integer shift `k ∈ ℤ` (both positive and negative) to `0`,
   preserving summability and `det2 E_phys E_phys' = B.det * scheduleSignedSecant ... 0`.
-/

namespace SmallParameterStandardMap.R22.Step4b

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step4a
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Inverse-Step Derivative Algebraic Identity (`R22` L134–136) -/

/-- Outward (inverse-step) Jacobian matrix of `scheduleLiftInv A d idx` at `z = (q, p)`:
`!![0, 1; -1, 2 + A d_idx cos p] = (scheduleLiftDeriv A d idx (scheduleLiftInv A d idx z))⁻¹`. -/
def invStepDerivMat (A : ℝ) (d : SineSchedule) (idx : ℤ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 2 + A * d.entry idx.natAbs * Real.cos z.2]

/-- Spatial directional derivative of `invStepDerivMat A d idx` at `z` in direction `v`:
`!![0, 0; 0, -A d_idx sin(z.2) v.2]`. -/
def invStepDerivMatD (A : ℝ) (d : SineSchedule) (idx : ℤ) (z v : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, -(A * d.entry idx.natAbs * Real.sin z.2 * v.2)]

lemma invStepDerivMat_eq_inv_scheduleLiftDeriv (A : ℝ) (d : SineSchedule) (idx : ℤ) (z : ℝ × ℝ) :
    invStepDerivMat A d idx z = (scheduleLiftDeriv A d idx (scheduleLiftInv A d idx z))⁻¹ := by
  have hdet : (scheduleLiftDeriv A d idx (scheduleLiftInv A d idx z)).det = 1 := by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext a b; fin_cases a <;> fin_cases b <;> simp [invStepDerivMat, scheduleLiftDeriv, scheduleLiftInv]

/-- **Exact outward-to-inward secant identity (`R22` L134–136):**
`-det2 (B e_next) (B * DA_inv[v_rad] * B⁻¹ * (B e_cur)) = B.det * det2 e_cur (D²f_idx(z_next)[v_next, e_next])`. -/
lemma neg_det2_conj_invStepDerivMatD_eq {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (A : ℝ) (d : SineSchedule) (idx : ℤ) (z_cur e_cur v_rad : ℝ × ℝ) :
    let z_next := scheduleLiftInv A d idx z_cur
    let M_inv := invStepDerivMat A d idx z_cur
    let e_next := matApp M_inv e_cur
    let v_next := matApp M_inv v_rad
    let DA_phys := B * invStepDerivMatD A d idx z_cur v_rad * B⁻¹;
    -det2 (matApp B e_next) (matApp DA_phys (matApp B e_cur)) =
      B.det * det2 e_cur (scheduleLiftDeriv2 A d idx z_next v_next e_next) := by
  intro z_next M_inv e_next v_next DA_phys
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hB_inv_app : ∀ v, matApp B⁻¹ (matApp B v) = v := fun v => by
    rw [← matApp_mul, hBL, matApp_one]
  have hDA_app : matApp DA_phys (matApp B e_cur) =
      matApp B (matApp (invStepDerivMatD A d idx z_cur v_rad) e_cur) := by
    dsimp only [DA_phys]
    rw [matApp_mul, matApp_mul, hB_inv_app]
  have hdetB : ∀ u w : ℝ × ℝ, det2 (matApp B u) (matApp B w) = B.det * det2 u w := fun u w => by
    unfold det2 matApp; simp [Matrix.det_fin_two]; ring
  rw [hDA_app, hdetB]
  have halg : -det2 e_next (matApp (invStepDerivMatD A d idx z_cur v_rad) e_cur) =
      det2 e_cur (scheduleLiftDeriv2 A d idx z_next v_next e_next) := by
    dsimp only [z_next, M_inv, e_next, v_next, scheduleLiftInv, invStepDerivMat, invStepDerivMatD,
      scheduleLiftDeriv2, det2, matApp]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [← mul_neg, halg]

/-- For `a = 0`, `scheduleVarPast` coincides identically with `scheduleVecPast`. -/
lemma scheduleVarPast_zero_eq_vecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ v₀ : ℝ × ℝ) :
    ∀ m : ℕ, scheduleVarPast A d i₀ z₀ v₀ 0 m = scheduleVecPast A d i₀ z₀ v₀ m
  | 0 => rfl
  | m + 1 => by
    dsimp only [scheduleVarPast, scheduleVecPast]
    rw [scheduleVarPast_zero_eq_vecPast A d i₀ z₀ v₀ m]
    have h0 : scheduleVecPast A d i₀ z₀ v₀ m -
        ((0 : ℝ) * A * d.entry (i₀ + -((m + 1 : ℕ) : ℤ)).natAbs *
          Real.sin (scheduleTwoSidedOrb A d i₀ z₀ (-((m + 1 : ℕ) : ℤ))).1, (0 : ℝ)) =
        scheduleVecPast A d i₀ z₀ v₀ m := Prod.ext (by simp) (by simp)
    rw [h0]

/-! ## 2. Canonical Curve Tangent Transport & Integer-Shift Secant Transport (`R22` L136) -/

lemma scheduleLift_hasDerivAt_along_curve {A : ℝ} {d : SineSchedule} {j : ℤ}
    {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => scheduleLift A d j (γ s))
      (matApp (scheduleLiftDeriv A d j (γ t)) γ') t ∧
    (∀ a b : Fin 2, HasDerivAt (fun s => scheduleLiftDeriv A d j (γ s) a b)
      ((!![-(A * d.entry j.natAbs * Real.sin (γ t).1 * γ'.1), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) a b) t) := by
  have h1 : HasDerivAt (fun s => (γ s).1) γ'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun s => (γ s).2) γ'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  refine ⟨?_, ?_⟩
  · have hsin : HasDerivAt (fun s => Real.sin (γ s).1) (Real.cos (γ t).1 * γ'.1) t := h1.sin
    have hf1 : HasDerivAt (fun s => (scheduleLift A d j (γ s)).1)
        ((2 + A * d.entry j.natAbs * Real.cos (γ t).1) * γ'.1 + (-1) * γ'.2) t := by
      have h := (((h1.const_mul 2).sub h2).add (hsin.const_mul (A * d.entry j.natAbs)))
      have hfun : (fun s => (scheduleLift A d j (γ s)).1) =
          (fun s => 2 * (γ s).1 - (γ s).2 + A * d.entry j.natAbs * Real.sin (γ s).1) := by
        ext s; simp [scheduleLift]; ring
      rw [hfun]; convert h using 1; ring
    have hf2 : HasDerivAt (fun s => (scheduleLift A d j (γ s)).2) (1 * γ'.1 + 0 * γ'.2) t := by
      simpa [scheduleLift] using h1
    simpa [matApp, scheduleLiftDeriv] using hf1.prodMk hf2
  · intro a b
    have hcos : HasDerivAt (fun s => Real.cos (γ s).1) (-(Real.sin (γ t).1) * γ'.1) t := h1.cos
    fin_cases a <;> fin_cases b
    · have h := (hasDerivAt_const t (2 : ℝ)).add (hcos.const_mul (A * d.entry j.natAbs))
      simp only [Fin.zero_eta, Fin.isValue, scheduleLiftDeriv, Matrix.of_apply, Matrix.cons_val_zero]
      have hfun : (fun s => 2 + A * d.entry j.natAbs * Real.cos (γ s).1) =
          (fun _ => (2 : ℝ)) + (fun s => A * d.entry j.natAbs * Real.cos (γ s).1) := rfl
      rw [hfun]; convert h using 1; ring
    · simpa [scheduleLiftDeriv] using hasDerivAt_const t (-1 : ℝ)
    · simpa [scheduleLiftDeriv] using hasDerivAt_const t (1 : ℝ)
    · simpa [scheduleLiftDeriv] using hasDerivAt_const t (0 : ℝ)

/-- Two-sided tangent transport `E_orb : ℤ → ℝ × ℝ` along `C.Γ · t` starting from `E_t` at `0`. -/
def canonVecOrb {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult) (t : ℝ) (E_t : ℝ × ℝ) : ℤ → ℝ × ℝ
  | Int.ofNat n => matApp (scheduleLiftDerivIter A d i₀ n (C.Γ 0 t)) E_t
  | Int.negSucc k => scheduleVecPast A d i₀ (C.Γ 0 t) E_t (k + 1)

lemma canonCurve_orb_eq_twoSided {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult) (t : ℝ) :
    ∀ j : ℤ, C.Γ j t = scheduleTwoSidedOrb A d i₀ (C.Γ 0 t) j := by
  have hinv : ∀ (idx : ℤ) (w : ℝ × ℝ), scheduleLiftInv A d idx (scheduleLift A d idx w) = w :=
    fun idx w => by unfold scheduleLiftInv scheduleLift; ext <;> simp
  intro j; cases j with
  | ofNat n =>
    induction n with
    | zero => simp [scheduleTwoSidedOrb, scheduleLiftIter]
    | succ n ih =>
      have ih' : C.Γ (n : ℤ) t = scheduleLiftIter A d i₀ n (C.Γ 0 t) := ih
      show C.Γ ((n : ℤ) + 1) t = scheduleLift A d (i₀ + (n : ℤ)) (scheduleLiftIter A d i₀ n (C.Γ 0 t))
      rw [C.transport (n : ℤ) t, ih']
  | negSucc k =>
    induction k with
    | zero =>
      show C.Γ (-1) t = scheduleLiftInv A d (i₀ - 1) (C.Γ 0 t)
      have h := C.transport (-1) t
      rw [show (-1 : ℤ) + 1 = 0 by omega] at h
      rw [h, show i₀ + (-1 : ℤ) = i₀ - 1 by ring, hinv]
    | succ k ih =>
      have ih' : C.Γ (Int.negSucc k) t = scheduleLiftPast A d i₀ (k + 1) (C.Γ 0 t) := ih
      show C.Γ (Int.negSucc (k + 1)) t = scheduleLiftInv A d (i₀ - ((k + 2 : ℕ) : ℤ))
        (scheduleLiftPast A d i₀ (k + 1) (C.Γ 0 t))
      have h := C.transport (Int.negSucc (k + 1)) t
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega] at h
      rw [← ih', h, show i₀ + Int.negSucc (k + 1) = i₀ - ((k + 2 : ℕ) : ℤ) by omega, hinv]

lemma canonVecOrb_step {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult) (t : ℝ) (E_t : ℝ × ℝ) (j : ℤ) :
    canonVecOrb C t E_t (j + 1) =
      matApp (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t)) (canonVecOrb C t E_t j) := by
  have hdet : ∀ idx w, (scheduleLiftDeriv A d idx w).det = 1 := fun idx w => by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  cases j with
  | ofNat n =>
    change matApp (scheduleLiftDerivIter A d i₀ (n + 1) (C.Γ 0 t)) E_t =
      matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (C.Γ (n : ℤ) t))
        (matApp (scheduleLiftDerivIter A d i₀ n (C.Γ 0 t)) E_t)
    rw [canonCurve_orb_eq_twoSided C t (n : ℤ)]
    dsimp only [scheduleLiftDerivIter, scheduleTwoSidedOrb]; rw [matApp_mul]
  | negSucc k =>
    cases k with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by omega]
      change matApp (scheduleLiftDerivIter A d i₀ 0 (C.Γ 0 t)) E_t =
        matApp (scheduleLiftDeriv A d (i₀ + (-1 : ℤ)) (C.Γ (-1) t))
          (scheduleVecPast A d i₀ (C.Γ 0 t) E_t 1)
      simp only [scheduleLiftDerivIter, matApp_one]
      dsimp only [scheduleVecPast]; rw [canonCurve_orb_eq_twoSided C t (-1), ← matApp_mul]
      have hidx : i₀ + (-1 : ℤ) = i₀ + -((1 : ℕ) : ℤ) := by omega
      have h1 : (-1 : ℤ) = -((1 : ℕ) : ℤ) := by omega
      rw [hidx, h1, Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one), matApp_one]
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
      change scheduleVecPast A d i₀ (C.Γ 0 t) E_t (k + 1) =
        matApp (scheduleLiftDeriv A d (i₀ + Int.negSucc (k + 1)) (C.Γ (Int.negSucc (k + 1)) t))
          (scheduleVecPast A d i₀ (C.Γ 0 t) E_t (k + 2))
      dsimp only [scheduleVecPast]
      rw [canonCurve_orb_eq_twoSided C t (Int.negSucc (k + 1)), ← matApp_mul]
      have h1 : Int.negSucc (k + 1) = -((k + 2 : ℕ) : ℤ) := by omega
      rw [h1, Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one), matApp_one]

lemma canonCurve_deriv_step {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult) (j : ℤ) (t : ℝ) :
    deriv (C.Γ (j + 1)) t =
      matApp (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t)) (deriv (C.Γ j) t) := by
  have hda : HasDerivAt (C.Γ j) (deriv (C.Γ j) t) t := (C.analytic j t trivial).differentiableAt.hasDerivAt
  have h1 := (scheduleLift_hasDerivAt_along_curve (A := A) (d := d) (j := i₀ + j) hda).1
  have hfun : C.Γ (j + 1) = fun s => scheduleLift A d (i₀ + j) (C.Γ j s) := funext (C.transport j)
  rw [hfun]; exact h1.deriv

lemma scheduleSignedSecant_shift_one_canon {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ}
    {mult : ℝ} (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult) (t : ℝ) (E_t : ℝ × ℝ) (j : ℤ) :
    (Summable (scheduleSecantTerm A d (i₀ + j) (C.Γ j t) (canonVecOrb C t E_t j) (deriv (C.Γ j) t) 0) ↔
     Summable (scheduleSecantTerm A d (i₀ + (j + 1)) (C.Γ (j + 1) t)
       (canonVecOrb C t E_t (j + 1)) (deriv (C.Γ (j + 1)) t) 0)) ∧
    (Summable (scheduleSecantTerm A d (i₀ + j) (C.Γ j t) (canonVecOrb C t E_t j) (deriv (C.Γ j) t) 0) →
      scheduleSignedSecant A d (i₀ + (j + 1)) (C.Γ (j + 1) t)
          (canonVecOrb C t E_t (j + 1)) (deriv (C.Γ (j + 1)) t) 0 =
        scheduleSignedSecant A d (i₀ + j) (C.Γ j t) (canonVecOrb C t E_t j) (deriv (C.Γ j) t) 0 +
          det2 (canonVecOrb C t E_t (j + 1))
            (scheduleLiftDeriv2 A d (i₀ + j) (C.Γ j t) (deriv (C.Γ j) t) (canonVecOrb C t E_t j))) := by
  have hΓ1 := C.transport j t
  have hE1 := canonVecOrb_step C t E_t j
  have hy1 := canonCurve_deriv_step C j t
  have hidx : i₀ + (j + 1) = (i₀ + j) + 1 := by ring
  rw [hidx, hΓ1, hE1, hy1]
  refine ⟨⟨fun hs => (scheduleSignedSecant_shift_one hs).1, fun hs1 => ?_⟩,
    fun hs => (scheduleSignedSecant_shift_one hs).2⟩
  have hM0L : (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹ *
      scheduleLiftDeriv A d (i₀ + j) (C.Γ j t) = 1 :=
    Matrix.nonsing_inv_mul _ (by simp [scheduleLiftDeriv, Matrix.det_fin_two])
  have hvec_sh : ∀ (v : ℝ × ℝ) (m : ℕ),
      scheduleVecPast A d ((i₀ + j) + 1) (scheduleLift A d (i₀ + j) (C.Γ j t))
          (matApp (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t)) v) (m + 1) =
        scheduleVecPast A d (i₀ + j) (C.Γ j t) v m := by
    intro v m; induction m with
    | zero =>
      dsimp only [scheduleVecPast]
      have h1 : (i₀ + j) + 1 + -((1 : ℕ) : ℤ) = i₀ + j := by omega
      have h2 : scheduleTwoSidedOrb A d ((i₀ + j) + 1) (scheduleLift A d (i₀ + j) (C.Γ j t)) (-((1 : ℕ) : ℤ)) =
          C.Γ j t := by
        simpa [scheduleTwoSidedOrb, scheduleLiftIter] using scheduleTwoSidedOrb_shift_one A d (i₀ + j) (C.Γ j t) (-1)
      rw [h1, h2, ← matApp_mul, hM0L, matApp_one]
    | succ m ih =>
      change matApp _ (scheduleVecPast _ _ _ _ _ (m + 1)) = matApp _ (scheduleVecPast _ _ _ _ _ m)
      have h1 : (i₀ + j) + 1 + -((m + 2 : ℕ) : ℤ) = (i₀ + j) + -((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : scheduleTwoSidedOrb A d ((i₀ + j) + 1) (scheduleLift A d (i₀ + j) (C.Γ j t)) (-((m + 2 : ℕ) : ℤ)) =
          scheduleTwoSidedOrb A d (i₀ + j) (C.Γ j t) (-((m + 1 : ℕ) : ℤ)) := by
        have h := scheduleTwoSidedOrb_shift_one A d (i₀ + j) (C.Γ j t) (-((m + 2 : ℕ) : ℤ))
        rwa [show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at h
      rw [h1, h2, ih]
  refine ((summable_nat_add_iff 1).mpr hs1).congr fun m => ?_
  unfold scheduleSecantTerm
  have h1 : (i₀ + j) + 1 + -((m + 2 : ℕ) : ℤ) = (i₀ + j) + -((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : scheduleTwoSidedOrb A d ((i₀ + j) + 1) (scheduleLift A d (i₀ + j) (C.Γ j t)) (-((m + 2 : ℕ) : ℤ)) =
      scheduleTwoSidedOrb A d (i₀ + j) (C.Γ j t) (-((m + 1 : ℕ) : ℤ)) := by
    have h := scheduleTwoSidedOrb_shift_one A d (i₀ + j) (C.Γ j t) (-((m + 2 : ℕ) : ℤ))
    rwa [show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at h
  dsimp only
  rw [scheduleVarPast_zero_eq_vecPast, scheduleVarPast_zero_eq_vecPast,
    h1, h2, hvec_sh _ (m + 1), hvec_sh _ m, hvec_sh _ (m + 1)]

/-- Conjugated canonical one-step transfer matrix `M_phys j s = B * DF_{i₀+j}(C.Γ j s) * B⁻¹`. -/
def canonPhysStepMat (B : Matrix (Fin 2) (Fin 2) ℝ) {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ} (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult)
    (j : ℤ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  B * scheduleLiftDeriv A d (i₀ + j) (C.Γ j s) * B⁻¹

/-- Conjugated canonical transfer matrix from date `k` to `0` (`k ∈ ℤ`) along `C.Γ · s`. -/
def canonPhysTransferToZero (B : Matrix (Fin 2) (Fin 2) ℝ) {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ} (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult)
    (k : ℤ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  match k with
  | Int.ofNat n =>
    Nat.recOn n (1 : Matrix (Fin 2) (Fin 2) ℝ) fun m prev => prev * (canonPhysStepMat B C (m : ℤ) s)⁻¹
  | Int.negSucc n =>
    Nat.recOn n (canonPhysStepMat B C (-1) s) fun m prev => prev * canonPhysStepMat B C (Int.negSucc (m + 1)) s

/-- Exact transport of `(E_k, E_k')` from any integer date `k : ℤ` to date `0` via
`canonPhysTransferToZero B C k` preserves the `scheduleSignedSecant` identity (`R22` L136). -/
theorem canonPhysTransferToZero_secant {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ} {mult : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ mult) (t : ℝ) (E_t : ℝ × ℝ) (k : ℤ)
    {E_k : ℝ → ℝ × ℝ} {E_k' : ℝ × ℝ}
    (hEk_val : E_k t = matApp B (canonVecOrb C t E_t k))
    (hEk_der : HasDerivAt E_k E_k' t)
    (hsum_k : Summable (scheduleSecantTerm A d (i₀ + k) (C.Γ k t) (canonVecOrb C t E_t k) (deriv (C.Γ k) t) 0))
    (hdet_k : det2 (E_k t) E_k' =
      B.det * scheduleSignedSecant A d (i₀ + k) (C.Γ k t) (canonVecOrb C t E_t k) (deriv (C.Γ k) t) 0) :
    ∃ E_0' : ℝ × ℝ,
      Summable (scheduleSecantTerm A d i₀ (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0) ∧
      (∀ a b : Fin 2, DifferentiableAt ℝ (fun s => canonPhysTransferToZero B C k s a b) t) ∧
      (canonPhysTransferToZero B C k t).det = 1 ∧
      matApp (canonPhysTransferToZero B C k t) (E_k t) = matApp B E_t ∧
      HasDerivAt (fun s => matApp (canonPhysTransferToZero B C k s) (E_k s)) E_0' t ∧
      det2 (matApp B E_t) E_0' =
        B.det * scheduleSignedSecant A d i₀ (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 := by
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hBR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  have hB_inv_app : ∀ v, matApp B⁻¹ (matApp B v) = v := fun v => by
    rw [← matApp_mul, hBL, matApp_one]
  have hdetB : ∀ u w : ℝ × ℝ, det2 (matApp B u) (matApp B w) = B.det * det2 u w := fun u w => by
    unfold det2 matApp; simp [Matrix.det_fin_two]; ring
  have hstep_det : ∀ j s, (canonPhysStepMat B C j s).det = 1 := fun j s => by
    unfold canonPhysStepMat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      show (scheduleLiftDeriv A d (i₀ + j) (C.Γ j s)).det = 1 by simp [scheduleLiftDeriv, Matrix.det_fin_two],
      mul_one, mul_comm, Ring.inverse_eq_inv', inv_mul_cancel₀ hB]
  have hstep_der : ∀ j, ∃ M' : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ a b : Fin 2, HasDerivAt (fun s => canonPhysStepMat B C j s a b) (M' a b) t) ∧
      (∀ v : ℝ × ℝ, matApp M' (matApp B v) =
        matApp B (scheduleLiftDeriv2 A d (i₀ + j) (C.Γ j t) (deriv (C.Γ j) t) v)) := by
    intro j
    have hda := (C.analytic j t trivial).differentiableAt.hasDerivAt
    have hM := (scheduleLift_hasDerivAt_along_curve (A := A) (d := d) (j := i₀ + j) hda).2
    let D_rad : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-(A * d.entry (i₀ + j).natAbs * Real.sin (C.Γ j t).1 * (deriv (C.Γ j) t).1), 0; 0, 0]
    refine ⟨B * D_rad * B⁻¹, fun a b => ?_, fun v => ?_⟩
    · have hent : (fun s => canonPhysStepMat B C j s a b) =
          fun s => ∑ u : Fin 2, ∑ w : Fin 2, B a u * (scheduleLiftDeriv A d (i₀ + j) (C.Γ j s) u w) * B⁻¹ w b := by
        ext s; simp only [canonPhysStepMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hval : (B * D_rad * B⁻¹) a b = ∑ u : Fin 2, ∑ w : Fin 2, B a u * D_rad u w * B⁻¹ w b := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hent, hval]
      exact HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun w _ =>
        ((hM u w).const_mul (B a u)).mul_const (B⁻¹ w b)
    · rw [matApp_mul, matApp_mul, hB_inv_app]
      congr 1; ext <;> simp [D_rad, matApp, scheduleLiftDeriv2]
  have hinv_der : ∀ j, ∃ M_inv' : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ a b : Fin 2, HasDerivAt (fun s => (canonPhysStepMat B C j s)⁻¹ a b) (M_inv' a b) t) ∧
      (∀ v : ℝ × ℝ, matApp M_inv' (matApp (canonPhysStepMat B C j t) (matApp B v)) =
        -matApp B (matApp (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹
          (scheduleLiftDeriv2 A d (i₀ + j) (C.Γ j t) (deriv (C.Γ j) t) v))) := by
    intro j
    obtain ⟨M', hM', hM'_app⟩ := hstep_der j
    have hinv_eq : ∀ s, (canonPhysStepMat B C j s)⁻¹ =
        !![canonPhysStepMat B C j s 1 1, -canonPhysStepMat B C j s 0 1;
           -canonPhysStepMat B C j s 1 0, canonPhysStepMat B C j s 0 0] := fun s => by
      rw [Matrix.inv_def, hstep_det j s, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    let M_inv' : Matrix (Fin 2) (Fin 2) ℝ := !![M' 1 1, -M' 0 1; -M' 1 0, M' 0 0]
    refine ⟨M_inv', fun a b => ?_, fun v => ?_⟩
    · simp_rw [hinv_eq]; fin_cases a <;> fin_cases b
      · exact hM' 1 1
      · exact (hM' 0 1).neg
      · exact (hM' 1 0).neg
      · exact hM' 0 0
    · have hmul0 : M_inv' * canonPhysStepMat B C j t + (canonPhysStepMat B C j t)⁻¹ * M' = 0 := by
        have hd_det : HasDerivAt (fun s => (canonPhysStepMat B C j s).det) 0 t := by
          have h1 : (fun s => (canonPhysStepMat B C j s).det) = fun _ => (1 : ℝ) := funext (hstep_det j)
          rw [h1]; exact hasDerivAt_const t 1
        have hd_det2 : HasDerivAt (fun s => (canonPhysStepMat B C j s).det)
            (M' 0 0 * canonPhysStepMat B C j t 1 1 + canonPhysStepMat B C j t 0 0 * M' 1 1 -
             (M' 0 1 * canonPhysStepMat B C j t 1 0 + canonPhysStepMat B C j t 0 1 * M' 1 0)) t := by
          have h1 : (fun s => (canonPhysStepMat B C j s).det) =
              fun s => canonPhysStepMat B C j s 0 0 * canonPhysStepMat B C j s 1 1 -
                canonPhysStepMat B C j s 0 1 * canonPhysStepMat B C j s 1 0 :=
            funext fun s => Matrix.det_fin_two _
          rw [h1]; exact ((hM' 0 0).mul (hM' 1 1)).sub ((hM' 0 1).mul (hM' 1 0))
        have htr0 := hd_det2.unique hd_det
        rw [hinv_eq t]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [M_inv', Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> linarith
      have h1 : matApp M_inv' (matApp (canonPhysStepMat B C j t) (matApp B v)) =
          -matApp (canonPhysStepMat B C j t)⁻¹ (matApp M' (matApp B v)) := by
        have hsum0 : matApp (M_inv' * canonPhysStepMat B C j t + (canonPhysStepMat B C j t)⁻¹ * M') (matApp B v) = (0, 0) := by
          rw [hmul0]; simp [matApp]
        have hadd : matApp (M_inv' * canonPhysStepMat B C j t) (matApp B v) +
            matApp ((canonPhysStepMat B C j t)⁻¹ * M') (matApp B v) = (0, 0) := by
          rw [← hsum0]; ext <;> simp [matApp, Matrix.add_apply] <;> ring
        rw [matApp_mul, matApp_mul] at hadd; exact eq_neg_of_add_eq_zero_left hadd
      rw [h1, hM'_app v]
      have hinv_conj : (canonPhysStepMat B C j t)⁻¹ =
          B * (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹ * B⁻¹ := by
        have hmul : (B * (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹ * B⁻¹) * canonPhysStepMat B C j t = 1 := by
          unfold canonPhysStepMat
          calc B * (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹ * B⁻¹ * (B * scheduleLiftDeriv A d (i₀ + j) (C.Γ j t) * B⁻¹)
              = B * (scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹ * (B⁻¹ * B) * scheduleLiftDeriv A d (i₀ + j) (C.Γ j t) * B⁻¹ := by
                simp only [Matrix.mul_assoc]
            _ = B * ((scheduleLiftDeriv A d (i₀ + j) (C.Γ j t))⁻¹ * scheduleLiftDeriv A d (i₀ + j) (C.Γ j t)) * B⁻¹ := by
                rw [hBL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = B * 1 * B⁻¹ := by rw [Matrix.nonsing_inv_mul _ (by simp [scheduleLiftDeriv, Matrix.det_fin_two])]
            _ = 1 := by rw [Matrix.mul_one, hBR]
        exact Matrix.inv_eq_left_inv hmul
      rw [hinv_conj, matApp_mul, matApp_mul, hB_inv_app]
  have hmul_diff : ∀ {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ},
      (∀ a b, DifferentiableAt ℝ (fun s => P s a b) t) →
      (∀ a b, DifferentiableAt ℝ (fun s => Q s a b) t) →
      ∀ a b, DifferentiableAt ℝ (fun s => (P s * Q s) a b) t := fun hP hQ a b => by
    simp only [Matrix.mul_apply]; exact DifferentiableAt.fun_sum fun u _ => (hP a u).mul (hQ u b)
  cases k with
  | ofNat n =>
    induction n generalizing E_k E_k' with
    | zero =>
      have h0 : Int.ofNat 0 = (0 : ℤ) := rfl
      have hE0 : canonVecOrb C t E_t 0 = E_t := by
        simp [canonVecOrb, scheduleLiftDerivIter, matApp_one]
      have hT0 : ∀ s, canonPhysTransferToZero B C (Int.ofNat 0) s = 1 := fun _ => rfl
      refine ⟨E_k', by rw [h0, add_zero, hE0] at hsum_k; exact hsum_k,
        fun a b => by change DifferentiableAt ℝ (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) t; exact differentiableAt_const _,
        by rw [hT0 t]; simp, by rw [hT0, matApp_one, hEk_val, h0, hE0],
        hEk_der.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp only; rw [hT0 s, matApp_one]), ?_⟩
      rw [h0, hE0] at hEk_val hdet_k; rw [← hEk_val, hdet_k, add_zero]
    | succ m ih =>
      have hm1 : Int.ofNat (m + 1) = (m : ℤ) + 1 := Nat.cast_succ m
      let E_m : ℝ → ℝ × ℝ := fun s => matApp (canonPhysStepMat B C (m : ℤ) s)⁻¹ (E_k s)
      obtain ⟨M_inv', hM_inv', hM_inv'_app⟩ := hinv_der (m : ℤ)
      have hinv_det : ((canonPhysStepMat B C (m : ℤ) t)⁻¹).det = 1 := by
        rw [Matrix.det_nonsing_inv, hstep_det, Ring.inverse_one]
      obtain ⟨hEm_der, hEm_det⟩ := det2_pushforward_deriv_step hinv_det hM_inv' hEk_der
      have hEk_step : E_k t = matApp (canonPhysStepMat B C (m : ℤ) t) (matApp B (canonVecOrb C t E_t (m : ℤ))) := by
        rw [hEk_val, hm1, canonVecOrb_step C t E_t (m : ℤ)]
        unfold canonPhysStepMat; rw [matApp_mul, matApp_mul, hB_inv_app]
      have hEm_val : E_m t = matApp B (canonVecOrb C t E_t (m : ℤ)) := by
        dsimp only [E_m]; rw [hEk_step, ← matApp_mul,
          Matrix.nonsing_inv_mul _ (by rw [hstep_det]; exact isUnit_one), matApp_one]
      have hsh := scheduleSignedSecant_shift_one_canon C t E_t (m : ℤ)
      have hsum_m : Summable (scheduleSecantTerm A d (i₀ + (m : ℤ)) (C.Γ (m : ℤ) t)
          (canonVecOrb C t E_t (m : ℤ)) (deriv (C.Γ (m : ℤ)) t) 0) :=
        hsh.1.mpr (by rwa [hm1] at hsum_k)
      have hdet_m : det2 (E_m t) (matApp M_inv' (E_k t) + matApp (canonPhysStepMat B C (m : ℤ) t)⁻¹ E_k') =
          B.det * scheduleSignedSecant A d (i₀ + (m : ℤ)) (C.Γ (m : ℤ) t)
            (canonVecOrb C t E_t (m : ℤ)) (deriv (C.Γ (m : ℤ)) t) 0 := by
        dsimp only [E_m]; rw [hEm_det, hdet_k]
        have hstep_term : det2 (matApp (canonPhysStepMat B C (m : ℤ) t)⁻¹ (E_k t)) (matApp M_inv' (E_k t)) =
            -(B.det * det2 (canonVecOrb C t E_t ((m : ℤ) + 1))
              (scheduleLiftDeriv2 A d (i₀ + (m : ℤ)) (C.Γ (m : ℤ) t) (deriv (C.Γ (m : ℤ)) t)
                (canonVecOrb C t E_t (m : ℤ)))) := by
          rw [show matApp (canonPhysStepMat B C (m : ℤ) t)⁻¹ (E_k t) = matApp B (canonVecOrb C t E_t (m : ℤ)) from hEm_val,
            hEk_step, hM_inv'_app (canonVecOrb C t E_t (m : ℤ))]
          have hneg : ∀ u w : ℝ × ℝ, det2 u (-w) = -det2 u w := fun u w => by unfold det2; simp; ring
          rw [hneg, hdetB]
          set M := scheduleLiftDeriv A d (i₀ + (m : ℤ)) (C.Γ (m : ℤ) t)
          have hMdet : M.det = 1 := by simp [M, scheduleLiftDeriv, Matrix.det_fin_two]
          have hdetM : ∀ u w : ℝ × ℝ, det2 (matApp M u) (matApp M w) = det2 u w := fun u w => by
            have : det2 (matApp M u) (matApp M w) = M.det * det2 u w := by unfold det2 matApp; simp [Matrix.det_fin_two]; ring
            rw [this, hMdet, one_mul]
          congr 2; rw [← hdetM, ← canonVecOrb_step C t E_t (m : ℤ), ← matApp_mul,
            Matrix.mul_nonsing_inv M (by rw [hMdet]; exact isUnit_one), matApp_one]
        rw [hstep_term, hm1, hsh.2 hsum_m]; ring
      obtain ⟨E_0', hsum0, hdiff0, hdet0_m, hval0, hder0, hdet0⟩ := ih hEm_der hEm_val hsum_m hdet_m
      have hcomp : ∀ s, matApp (canonPhysTransferToZero B C (Int.ofNat (m + 1)) s) (E_k s) =
          matApp (canonPhysTransferToZero B C (Int.ofNat m) s) (E_m s) := fun s => by
        dsimp only [canonPhysTransferToZero, E_m]; rw [matApp_mul]
      refine ⟨E_0', hsum0, hmul_diff hdiff0 (fun a b => (hM_inv' a b).differentiableAt),
        by change (canonPhysTransferToZero B C (Int.ofNat m) t * (canonPhysStepMat B C (m : ℤ) t)⁻¹).det = 1
           rw [Matrix.det_mul, hdet0_m, hinv_det, one_mul],
        by rw [hcomp t, hval0], hder0.congr_of_eventuallyEq (Eventually.of_forall hcomp), hdet0⟩
  | negSucc n =>
    induction n generalizing E_k E_k' with
    | zero =>
      have hneg1 : Int.negSucc 0 = (-1 : ℤ) := rfl
      obtain ⟨M', hM', hM'_app⟩ := hstep_der (-1)
      obtain ⟨hE0_der, hE0_det⟩ := det2_pushforward_deriv_step (hstep_det (-1) t) hM' hEk_der
      have hsh := scheduleSignedSecant_shift_one_canon C t E_t (-1)
      have hE0_eq : canonVecOrb C t E_t 0 = E_t := by simp [canonVecOrb, scheduleLiftDerivIter, matApp_one]
      have hval0 : matApp (canonPhysTransferToZero B C (Int.negSucc 0) t) (E_k t) = matApp B E_t := by
        change matApp (canonPhysStepMat B C (-1) t) (E_k t) = matApp B E_t
        rw [hEk_val, hneg1]; unfold canonPhysStepMat
        rw [matApp_mul, matApp_mul, hB_inv_app,
          ← canonVecOrb_step C t E_t (-1), show (-1 : ℤ) + 1 = 0 by omega, hE0_eq]
      have hsum0 : Summable (scheduleSecantTerm A d i₀ (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0) := by
        have h := hsh.1.mp hsum_k; simpa [show (-1 : ℤ) + 1 = 0 by omega, hE0_eq] using h
      refine ⟨_, hsum0, fun a b => (hM' a b).differentiableAt, hstep_det (-1) t, hval0, hE0_der, ?_⟩
      have hval0' : matApp (canonPhysStepMat B C (-1) t) (E_k t) = matApp B E_t := hval0
      rw [← hval0', hE0_det, hdet_k, hEk_val, hM'_app, ← hEk_val, hval0', hdetB]
      have h1 := hsh.2 hsum_k; simp only [show (-1 : ℤ) + 1 = 0 by omega, add_zero, hE0_eq] at h1
      rw [hneg1, h1]; ring
    | succ m ih =>
      let j : ℤ := Int.negSucc (m + 1)
      obtain ⟨M', hM', hM'_app⟩ := hstep_der j
      obtain ⟨hEnext_der, hEnext_det⟩ := det2_pushforward_deriv_step (hstep_det j t) hM' hEk_der
      let E_next : ℝ → ℝ × ℝ := fun s => matApp (canonPhysStepMat B C j s) (E_k s)
      have hj1 : j + 1 = Int.negSucc m := by dsimp [j]; omega
      have hEnext_val : E_next t = matApp B (canonVecOrb C t E_t (Int.negSucc m)) := by
        dsimp only [E_next]; rw [hEk_val]; unfold canonPhysStepMat
        rw [matApp_mul, matApp_mul, hB_inv_app, ← canonVecOrb_step C t E_t j, hj1]
      have hsh := scheduleSignedSecant_shift_one_canon C t E_t j
      have hsum_next : Summable (scheduleSecantTerm A d (i₀ + Int.negSucc m) (C.Γ (Int.negSucc m) t)
          (canonVecOrb C t E_t (Int.negSucc m)) (deriv (C.Γ (Int.negSucc m)) t) 0) := by
        simpa [hj1] using hsh.1.mp hsum_k
      have hdet_next : det2 (E_next t) (matApp M' (E_k t) + matApp (canonPhysStepMat B C j t) E_k') =
          B.det * scheduleSignedSecant A d (i₀ + Int.negSucc m) (C.Γ (Int.negSucc m) t)
            (canonVecOrb C t E_t (Int.negSucc m)) (deriv (C.Γ (Int.negSucc m)) t) 0 := by
        have hEnext_val' : matApp (canonPhysStepMat B C j t) (E_k t) =
            matApp B (canonVecOrb C t E_t (Int.negSucc m)) := hEnext_val
        dsimp only [E_next]
        rw [hEnext_det, hdet_k, hEk_val, hM'_app, ← hEk_val, hEnext_val', hdetB]
        have h1 := hsh.2 hsum_k; rw [hj1] at h1; rw [h1]; ring
      obtain ⟨E_0', hsum0, hdiff0, hdet0_m, hval0, hder0, hdet0⟩ := ih hEnext_der hEnext_val hsum_next hdet_next
      have hcomp : ∀ s, matApp (canonPhysTransferToZero B C (Int.negSucc (m + 1)) s) (E_k s) =
          matApp (canonPhysTransferToZero B C (Int.negSucc m) s) (E_next s) := fun s => by
        dsimp only [canonPhysTransferToZero, E_next, j]; rw [matApp_mul]
      refine ⟨E_0', hsum0, hmul_diff hdiff0 (fun a b => (hM' a b).differentiableAt),
        by change (canonPhysTransferToZero B C (Int.negSucc m) t * canonPhysStepMat B C j t).det = 1
           rw [Matrix.det_mul, hdet0_m, hstep_det j t, one_mul],
        by rw [hcomp t, hval0], hder0.congr_of_eventuallyEq (Eventually.of_forall hcomp), hdet0⟩

end

end SmallParameterStandardMap.R22.Step4b
