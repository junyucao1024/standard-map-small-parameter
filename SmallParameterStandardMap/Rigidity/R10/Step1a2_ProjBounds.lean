module

public import SmallParameterStandardMap.Rigidity.R10.Step1a1_PesinBlocks

@[expose] public section

/-!
# Track 5 (`R10`, Stage 1a2, `≤ 600` lines): Two-Endpoint Lifted Projection Contraction Bounds

Shared hyperbolic foundation for `R10`, `R09`, and `R24`:
1. `liftCocycleStep`, `projS`, `projU`: lifted transition matrix `T_{l,j} = DF^j · (DF^l)⁻¹`
   and stable/unstable linear projections along a lifted orbit.
2. `liftCocycleStep_from_n_eq_invCocycle`: exact backward cocycle identity
   `T_{n,j} = DF^{-(n-j)}(F^n z₀)`.
3. `pesin_endpoint_parallel`: for any return `(z₀, E₀, Y₀), (F^n z₀, E_n, Y_n) ∈ PesinTuple`,
   `DF^n(z₀) E₀ ∥ E_n` and `DF^n(z₀) Y₀ ∥ Y_n`.
4. `pesin_projS_bound` & `pesin_projU_bound`: uniform two-endpoint contraction bounds
   `‖T_{l,j} P_l^s v‖ ≤ 2 C³ exp(-(χ₀ - ε/2)(j - l) + (3ε/2) min(l, n - j)) ‖v‖` (`l ≤ j ≤ n`)
   and
   `‖T_{l,j} P_l^u v‖ ≤ 2 C³ exp(-(χ₀ - ε/2)(l - j) + (3ε/2) min(j, n - l)) ‖v‖` (`j ≤ l ≤ n`).
-/
set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R10

open Filter Set MeasureTheory Topology
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08

/-- Lifted transition matrix `T_{l, j} = DF^j(z_lift) · (DF^l(z_lift))⁻¹`. -/
def liftCocycleStep (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift : ℝ × ℝ) (l j : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  scheduleLiftDerivIter A d i₀ j z_lift * (scheduleLiftDerivIter A d i₀ l z_lift)⁻¹

/-- Stable projection `P_l^s v` along the lifted orbit starting at `(z_lift, E₀, Y₀)`. -/
def projS (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ) (l : ℕ) (v : ℝ × ℝ) :
    ℝ × ℝ :=
  let T0l := scheduleLiftDerivIter A d i₀ l z_lift
  (det2 (matApp T0l E₀) v / det2 E₀ Y₀) • matApp T0l Y₀

/-- Unstable projection `P_l^u v` along the lifted orbit starting at `(z_lift, E₀, Y₀)`. -/
def projU (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ) (l : ℕ) (v : ℝ × ℝ) :
    ℝ × ℝ :=
  let T0l := scheduleLiftDerivIter A d i₀ l z_lift
  (det2 v (matApp T0l Y₀) / det2 E₀ Y₀) • matApp T0l E₀

lemma scheduleLiftDerivIter_det_one' (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℝ × ℝ) :
    (scheduleLiftDerivIter A d i₀ n z).det = 1 := by
  induction n with
  | zero => simp [scheduleLiftDerivIter]
  | succ n ih =>
    rw [scheduleLiftDerivIter, Matrix.det_mul, ih, mul_one]
    simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma liftCocycleStep_self (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (j : ℕ) :
    liftCocycleStep A d i₀ z j j = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [scheduleLiftDerivIter_det_one']; exact isUnit_one)

lemma liftCocycleStep_comp (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (k l j : ℕ) :
    liftCocycleStep A d i₀ z l j * liftCocycleStep A d i₀ z k l = liftCocycleStep A d i₀ z k j := by
  unfold liftCocycleStep
  have hinv : (scheduleLiftDerivIter A d i₀ l z)⁻¹ * scheduleLiftDerivIter A d i₀ l z = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [scheduleLiftDerivIter_det_one']; exact isUnit_one)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (scheduleLiftDerivIter A d i₀ l z)⁻¹, hinv, Matrix.one_mul]

lemma liftCocycleStep_succ (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (j : ℕ) :
    liftCocycleStep A d i₀ z j (j + 1) =
      scheduleLiftDeriv A d (i₀ + j) (scheduleLiftIter A d i₀ j z) := by
  unfold liftCocycleStep
  rw [scheduleLiftDerivIter, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (by rw [scheduleLiftDerivIter_det_one']; exact isUnit_one),
    Matrix.mul_one]

lemma liftCocycleStep_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (j : ℕ) :
    liftCocycleStep A d i₀ z 0 j = scheduleLiftDerivIter A d i₀ j z := by
  simp [liftCocycleStep, scheduleLiftDerivIter]

lemma projS_add_projU {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z_lift E₀ Y₀ : ℝ × ℝ}
    (hdet : det2 E₀ Y₀ ≠ 0) (l : ℕ) (v : ℝ × ℝ) :
    projU A d i₀ z_lift E₀ Y₀ l v + projS A d i₀ z_lift E₀ Y₀ l v = v := by
  let T0l := scheduleLiftDerivIter A d i₀ l z_lift
  have hdet_l : det2 (matApp T0l E₀) (matApp T0l Y₀) = det2 E₀ Y₀ := by
    rw [det2_matApp_eq, scheduleLiftDerivIter_det_one', one_mul]
  have hc := cramer_decomp (E := matApp T0l E₀) (Y := matApp T0l Y₀) (by rwa [hdet_l]) v
  rw [hdet_l] at hc
  exact hc.symm

lemma liftCocycleStep_projS (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ)
    (l j : ℕ) (v : ℝ × ℝ) :
    matApp (liftCocycleStep A d i₀ z_lift l j) (projS A d i₀ z_lift E₀ Y₀ l v) =
      (det2 (matApp (scheduleLiftDerivIter A d i₀ l z_lift) E₀) v / det2 E₀ Y₀) •
        matApp (scheduleLiftDerivIter A d i₀ j z_lift) Y₀ := by
  unfold projS
  rw [matApp_smul, ← matApp_mul_eq', ← liftCocycleStep_zero A d i₀ z_lift l,
    liftCocycleStep_comp, liftCocycleStep_zero A d i₀ z_lift j]

lemma liftCocycleStep_projU (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z_lift E₀ Y₀ : ℝ × ℝ)
    (l j : ℕ) (v : ℝ × ℝ) :
    matApp (liftCocycleStep A d i₀ z_lift l j) (projU A d i₀ z_lift E₀ Y₀ l v) =
      (det2 v (matApp (scheduleLiftDerivIter A d i₀ l z_lift) Y₀) / det2 E₀ Y₀) •
        matApp (scheduleLiftDerivIter A d i₀ j z_lift) E₀ := by
  unfold projU
  rw [matApp_smul, ← matApp_mul_eq', ← liftCocycleStep_zero A d i₀ z_lift l,
    liftCocycleStep_comp, liftCocycleStep_zero A d i₀ z_lift j]

lemma liftCocycleStep_from_n_eq_invCocycle (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z_lift : ℝ × ℝ) {j n : ℕ} (hjn : j ≤ n) :
    liftCocycleStep A d i₀.val z_lift n j =
      cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
        ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift)) (n - j) := by
  set z₀ : Fin d.period × RadianTorus := (i₀, radianLiftProj z_lift)
  set zj := (scheduleMap A d)^[j] z₀
  have h1 : scheduleLiftDerivIter A d i₀.val j z_lift =
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ j :=
    scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ j z_lift
  have h2 : scheduleLiftDerivIter A d i₀.val n z_lift =
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n :=
    scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ n z_lift
  have hadd : cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n =
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) zj (n - j) *
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ j := by
    have := cocycleProdGen_add (scheduleMap A d) (scheduleDerivMat A d) z₀ j (n - j)
    rwa [Nat.add_sub_cancel' hjn] at this
  have hzn : (scheduleMap A d)^[n] z₀ = (scheduleMap A d)^[n - j] zj := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjn]
  have hinv_mul := cocycleProdGen_inv_mul_fwd A d zj (n - j)
  rw [← hzn] at hinv_mul
  unfold liftCocycleStep
  rw [h1, h2]
  have hu : IsUnit (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n).det := by
    rw [cocycleProdGen_scheduleMap_det]; exact isUnit_one
  calc cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ j *
        (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n)⁻¹
      = (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) ((scheduleMap A d)^[n] z₀) (n - j) *
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n) *
        (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n)⁻¹ := by
          rw [hadd, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
    _ = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) ((scheduleMap A d)^[n] z₀) (n - j) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- If `(z₀, E₀, Y₀), (F^n z₀, E_n, Y_n) ∈ PesinTuple`, then `T_{0,n} E₀ ∥ E_n` and `T_{0,n} Y₀ ∥ Y_n`. -/
lemma pesin_endpoint_parallel {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    (hε : 0 < ε) (hχ : 10 * ε < χ₀) (hC : 0 < C)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ ε C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈ PesinTuple A d χ₀ ε C) :
    det2 (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) E₀) E_n = 0 ∧
    det2 (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) Y₀) Y_n = 0 := by
  set z₀ : Fin d.period × RadianTorus := (i₀, radianLiftProj z_lift)
  set zn := (scheduleMap A d)^[n] z₀
  set Tn := scheduleLiftDerivIter A d i₀.val n z_lift
  have hTn_eq : Tn = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ n :=
    scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ n z_lift
  have hdet_n : det2 E_n Y_n ≠ 0 := by
    intro h0'; have := hn.2.2.1; rw [h0', abs_zero] at this; linarith [inv_pos.mpr hC]
  have hr : 0 < χ₀ - ε / 2 := by linarith
  constructor
  · have hdec := cramer_decomp hdet_n (matApp Tn E₀)
    set α := det2 (matApp Tn E₀) Y_n / det2 E_n Y_n
    set β := det2 E_n (matApp Tn E₀) / det2 E_n Y_n
    suffices hβ : β = 0 by
      have h0' := (div_eq_zero_iff.mp hβ).resolve_right hdet_n
      have : det2 (matApp Tn E₀) E_n = -det2 E_n (matApp Tn E₀) := by simp [det2]; ring
      rw [this, h0', neg_zero]
    by_contra hβ
    have hback_cancel : ∀ k : ℕ,
        matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) zn (n + k))
          (matApp Tn E₀) =
        matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z₀ k) E₀ := by
      intro k
      rw [← matApp_mul_eq', hTn_eq, cocycleProdGen_add, Matrix.mul_assoc]
      have hinvn : (scheduleInvMap A d)^[n] zn = z₀ := by
        dsimp only [zn]
        clear h0 hn hTn_eq hdet_n hdec α β hβ
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', R23.scheduleInvMap_scheduleMap]
          exact ih
      rw [hinvn, cocycleProdGen_inv_mul_fwd, Matrix.mul_one]
    refine false_of_exp_le_neg_exp hr (mul_pos (abs_pos.mpr hβ) (inv_pos.mpr hC))
      (c_hi := (1 + |α|) * C) fun k => ?_
    let M := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) zn (n + k)
    have happ : matApp M (matApp Tn E₀) = α • matApp M E_n + β • matApp M Y_n := by
      conv_lhs => rw [hdec]; rw [matApp_add, matApp_smul, matApp_smul]
    have htri : |β| * norm2 (matApp M Y_n) ≤
        norm2 (matApp M (matApp Tn E₀)) + |α| * norm2 (matApp M E_n) := by
      have hrew : β • matApp M Y_n = matApp M (matApp Tn E₀) + (-α) • matApp M E_n := by
        rw [happ]; ext <;> simp
      have := norm2_add_le' (matApp M (matApp Tn E₀)) ((-α) • matApp M E_n)
      rw [← hrew, norm2_smul', norm2_smul', abs_neg] at this; exact this
    rw [hback_cancel k] at htri
    have h1 : Real.exp ((χ₀ - ε / 2) * (k : ℝ)) ≤ Real.exp ((χ₀ - ε / 2) * ((n + k : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : Real.exp (-(χ₀ - ε / 2) * ((n + k : ℕ) : ℝ)) ≤ Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    calc |β| * C⁻¹ * Real.exp ((χ₀ - ε / 2) * (k : ℝ))
        ≤ |β| * (C⁻¹ * Real.exp ((χ₀ - ε / 2) * ((n + k : ℕ) : ℝ))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)) (abs_nonneg _)
      _ ≤ |β| * norm2 (matApp M Y_n) :=
          mul_le_mul_of_nonneg_left (hn.2.2.2.2.2.2 (n + k)).1 (abs_nonneg _)
      _ ≤ norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z₀ k) E₀) +
          |α| * norm2 (matApp M E_n) := htri
      _ ≤ C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) +
          |α| * (C * Real.exp (-(χ₀ - ε / 2) * ((n + k : ℕ) : ℝ))) :=
          add_le_add (h0.2.2.2.2.2.1 k).2
            (mul_le_mul_of_nonneg_left (hn.2.2.2.2.2.1 (n + k)).2 (abs_nonneg _))
      _ ≤ C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) +
          |α| * (C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 hC.le) (abs_nonneg _)) _
      _ = (1 + |α|) * C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) := by ring
  · have hdec := cramer_decomp hdet_n (matApp Tn Y₀)
    set α := det2 (matApp Tn Y₀) Y_n / det2 E_n Y_n
    set β := det2 E_n (matApp Tn Y₀) / det2 E_n Y_n
    suffices hα : α = 0 by exact (div_eq_zero_iff.mp hα).resolve_right hdet_n
    by_contra hα
    have hfwd_comp : ∀ k : ℕ,
        matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) zn k) (matApp Tn Y₀) =
        matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ (n + k)) Y₀ := fun k => by
      rw [← matApp_mul_eq', hTn_eq, ← cocycleProdGen_add]
    refine false_of_exp_le_neg_exp hr (mul_pos (abs_pos.mpr hα) (inv_pos.mpr hC))
      (c_hi := (1 + |β|) * C) fun k => ?_
    let M := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) zn k
    have happ : matApp M (matApp Tn Y₀) = α • matApp M E_n + β • matApp M Y_n := by
      conv_lhs => rw [hdec]; rw [matApp_add, matApp_smul, matApp_smul]
    have htri : |α| * norm2 (matApp M E_n) ≤
        norm2 (matApp M (matApp Tn Y₀)) + |β| * norm2 (matApp M Y_n) := by
      have hrew : α • matApp M E_n = matApp M (matApp Tn Y₀) + (-β) • matApp M Y_n := by
        rw [happ]; ext <;> simp
      have := norm2_add_le' (matApp M (matApp Tn Y₀)) ((-β) • matApp M Y_n)
      rw [← hrew, norm2_smul', norm2_smul', abs_neg] at this; exact this
    rw [hfwd_comp k] at htri
    have h2 : Real.exp (-(χ₀ - ε / 2) * ((n + k : ℕ) : ℝ)) ≤ Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    calc |α| * C⁻¹ * Real.exp ((χ₀ - ε / 2) * (k : ℝ))
        = |α| * (C⁻¹ * Real.exp ((χ₀ - ε / 2) * (k : ℝ))) := by ring
      _ ≤ |α| * norm2 (matApp M E_n) := mul_le_mul_of_nonneg_left (hn.2.2.2.1 k).1 (abs_nonneg _)
      _ ≤ norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z₀ (n + k)) Y₀) +
          |β| * norm2 (matApp M Y_n) := htri
      _ ≤ C * Real.exp (-(χ₀ - ε / 2) * ((n + k : ℕ) : ℝ)) +
          |β| * (C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ))) :=
          add_le_add (h0.2.2.2.2.1 (n + k)).2
            (mul_le_mul_of_nonneg_left (hn.2.2.2.2.1 k).2 (abs_nonneg _))
      _ ≤ C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) +
          |β| * (C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ))) :=
          add_le_add_left (mul_le_mul_of_nonneg_left h2 hC.le) _
      _ = (1 + |β|) * C * Real.exp (-(χ₀ - ε / 2) * (k : ℝ)) := by ring

/-- **Two-endpoint stable projection bound**: for `0 ≤ l ≤ j ≤ n`,
`‖T_{l, j} P_l^s v‖ ≤ 2 C³ exp(-(χ₀ - ε/2)(j - l) + (3ε/2) min(l, n - j)) ‖v‖`. -/
theorem pesin_projS_bound {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    (hε : 0 < ε) (hχ : 10 * ε < χ₀) (hC : 0 < C)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ ε C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈ PesinTuple A d χ₀ ε C)
    {l j : ℕ} (hlj : l ≤ j) (hjn : j ≤ n) (v : ℝ × ℝ) :
    norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j)
        (projS A d i₀.val z_lift E₀ Y₀ l v)) ≤
      2 * C ^ 3 * Real.exp (-(χ₀ - ε / 2) * ((j - l : ℕ) : ℝ) +
        (3 * ε / 2) * ((min l (n - j) : ℕ) : ℝ)) * norm2 v := by
  have hln : l ≤ n := le_trans hlj hjn
  have hdet0 : C⁻¹ ≤ |det2 E₀ Y₀| := h0.2.2.1
  have hdet0_pos : 0 < |det2 E₀ Y₀| := lt_of_lt_of_le (inv_pos.mpr hC) hdet0
  have hdet0_inv : |det2 E₀ Y₀|⁻¹ ≤ C := (inv_le_comm₀ hdet0_pos hC).mpr hdet0
  have hdetn : C⁻¹ ≤ |det2 E_n Y_n| := hn.2.2.1
  have hdetn_pos : 0 < |det2 E_n Y_n| := lt_of_lt_of_le (inv_pos.mpr hC) hdetn
  have hdetn_inv : |det2 E_n Y_n|⁻¹ ≤ C := (inv_le_comm₀ hdetn_pos hC).mpr hdetn
  have hbd_fwd : norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j)
      (projS A d i₀.val z_lift E₀ Y₀ l v)) ≤
      2 * C ^ 3 * Real.exp (-(χ₀ - ε / 2) * ((j - l : ℕ) : ℝ) +
        (3 * ε / 2) * (l : ℝ)) * norm2 v := by
    rw [liftCocycleStep_projS, norm2_smul', abs_div]
    have hEl := (h0.2.2.2.1 l).2
    have hYj := (h0.2.2.2.2.1 j).2
    rw [← scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ l z_lift] at hEl
    rw [← scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ j z_lift] at hYj
    have hdle : |det2 (matApp (scheduleLiftDerivIter A d i₀.val l z_lift) E₀) v| ≤
        2 * (C * Real.exp ((χ₀ + ε) * (l : ℝ))) * norm2 v :=
      (det2_abs_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hEl two_pos.le) (norm2_nonneg' v))
    have hexp : Real.exp ((χ₀ + ε) * (l : ℝ)) * Real.exp (-(χ₀ - ε / 2) * (j : ℝ)) =
        Real.exp (-(χ₀ - ε / 2) * ((j - l : ℕ) : ℝ) + (3 * ε / 2) * (l : ℝ)) := by
      rw [← Real.exp_add]; congr 1
      rw [Nat.cast_sub hlj]; ring
    have hnn1 : 0 ≤ 2 * (C * Real.exp ((χ₀ + ε) * (l : ℝ))) * norm2 v :=
      mul_nonneg (mul_nonneg two_pos.le (mul_nonneg hC.le (Real.exp_pos _).le)) (norm2_nonneg' v)
    calc |det2 (matApp (scheduleLiftDerivIter A d i₀.val l z_lift) E₀) v| / |det2 E₀ Y₀| *
          norm2 (matApp (scheduleLiftDerivIter A d i₀.val j z_lift) Y₀)
        ≤ (2 * (C * Real.exp ((χ₀ + ε) * (l : ℝ))) * norm2 v) * C *
            (C * Real.exp (-(χ₀ - ε / 2) * (j : ℝ))) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul
            (mul_le_mul hdle hdet0_inv (inv_nonneg.mpr hdet0_pos.le) hnn1)
            hYj (norm2_nonneg' _) (mul_nonneg hnn1 hC.le)
      _ = 2 * C ^ 3 * (Real.exp ((χ₀ + ε) * (l : ℝ)) * Real.exp (-(χ₀ - ε / 2) * (j : ℝ))) *
            norm2 v := by ring
      _ = _ := by rw [hexp]
  have hbd_bwd : norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j)
      (projS A d i₀.val z_lift E₀ Y₀ l v)) ≤
      2 * C ^ 3 * Real.exp (-(χ₀ - ε / 2) * ((j - l : ℕ) : ℝ) +
        (3 * ε / 2) * ((n - j : ℕ) : ℝ)) * norm2 v := by
    obtain ⟨hparE, hparY⟩ := pesin_endpoint_parallel hε hχ hC h0 hn
    have hdetn_ne : det2 E_n Y_n ≠ 0 := abs_pos.mp hdetn_pos
    set Tn := scheduleLiftDerivIter A d i₀.val n z_lift
    have hTnE : matApp Tn E₀ = (det2 (matApp Tn E₀) Y_n / det2 E_n Y_n) • E_n := by
      have hc := cramer_decomp hdetn_ne (matApp Tn E₀)
      have h0' : det2 E_n (matApp Tn E₀) = 0 := by
        have : det2 E_n (matApp Tn E₀) = -det2 (matApp Tn E₀) E_n := by simp [det2]; ring
        rw [this, hparE, neg_zero]
      rw [h0', zero_div, zero_smul, add_zero] at hc; exact hc
    have hTnY : matApp Tn Y₀ = (det2 E_n (matApp Tn Y₀) / det2 E_n Y_n) • Y_n := by
      have hc := cramer_decomp hdetn_ne (matApp Tn Y₀)
      rw [hparY, zero_div, zero_smul, zero_add] at hc; exact hc
    set lamE := det2 (matApp Tn E₀) Y_n / det2 E_n Y_n
    set lamY := det2 E_n (matApp Tn Y₀) / det2 E_n Y_n
    have hprod_lam : lamE * lamY * det2 E_n Y_n = det2 E₀ Y₀ := by
      have h1 : det2 (matApp Tn E₀) (matApp Tn Y₀) = det2 E₀ Y₀ := by
        rw [det2_matApp_eq, scheduleLiftDerivIter_det_one', one_mul]
      rw [← h1, hTnE, hTnY]; simp [det2]; ring
    have hTnl : matApp (scheduleLiftDerivIter A d i₀.val l z_lift) E₀ =
        lamE • matApp (liftCocycleStep A d i₀.val z_lift n l) E_n := by
      rw [← matApp_smul, ← hTnE, ← matApp_mul_eq']
      dsimp only [Tn]
      rw [← liftCocycleStep_zero A d i₀.val z_lift n, liftCocycleStep_comp, liftCocycleStep_zero]
    have hTnj : matApp (scheduleLiftDerivIter A d i₀.val j z_lift) Y₀ =
        lamY • matApp (liftCocycleStep A d i₀.val z_lift n j) Y_n := by
      rw [← matApp_smul, ← hTnY, ← matApp_mul_eq']
      dsimp only [Tn]
      rw [← liftCocycleStep_zero A d i₀.val z_lift n, liftCocycleStep_comp, liftCocycleStep_zero]
    have hrew : matApp (liftCocycleStep A d i₀.val z_lift l j)
        (projS A d i₀.val z_lift E₀ Y₀ l v) =
        (det2 (matApp (liftCocycleStep A d i₀.val z_lift n l) E_n) v / det2 E_n Y_n) •
          matApp (liftCocycleStep A d i₀.val z_lift n j) Y_n := by
      rw [liftCocycleStep_projS, hTnl, hTnj]
      have hdet_sm : det2 (lamE • matApp (liftCocycleStep A d i₀.val z_lift n l) E_n) v =
          lamE * det2 (matApp (liftCocycleStep A d i₀.val z_lift n l) E_n) v := by simp [det2]; ring
      rw [hdet_sm, smul_smul]
      congr 1
      have hdet0_ne : det2 E₀ Y₀ ≠ 0 := abs_pos.mp hdet0_pos
      have hlam_ne : lamE * lamY ≠ 0 := by
        intro h0'; rw [h0', zero_mul] at hprod_lam; exact hdet0_ne hprod_lam.symm
      have hlamE_ne : lamE ≠ 0 := left_ne_zero_of_mul hlam_ne
      have hlamY_ne : lamY ≠ 0 := right_ne_zero_of_mul hlam_ne
      rw [← hprod_lam]
      field_simp [hdetn_ne, hlamE_ne, hlamY_ne]
    rw [hrew, norm2_smul', abs_div]
    have hEn_l := (hn.2.2.2.2.2.1 (n - l)).2
    have hYn_j := (hn.2.2.2.2.2.2 (n - j)).2
    rw [← liftCocycleStep_from_n_eq_invCocycle A d i₀ z_lift hln] at hEn_l
    rw [← liftCocycleStep_from_n_eq_invCocycle A d i₀ z_lift hjn] at hYn_j
    have hdle : |det2 (matApp (liftCocycleStep A d i₀.val z_lift n l) E_n) v| ≤
        2 * (C * Real.exp (-(χ₀ - ε / 2) * ((n - l : ℕ) : ℝ))) * norm2 v :=
      (det2_abs_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hEn_l two_pos.le) (norm2_nonneg' v))
    have hexp : Real.exp (-(χ₀ - ε / 2) * ((n - l : ℕ) : ℝ)) *
        Real.exp ((χ₀ + ε) * ((n - j : ℕ) : ℝ)) =
        Real.exp (-(χ₀ - ε / 2) * ((j - l : ℕ) : ℝ) + (3 * ε / 2) * ((n - j : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1
      rw [Nat.cast_sub hln, Nat.cast_sub hjn, Nat.cast_sub hlj]; ring
    have hnn1 : 0 ≤ 2 * (C * Real.exp (-(χ₀ - ε / 2) * ((n - l : ℕ) : ℝ))) * norm2 v :=
      mul_nonneg (mul_nonneg two_pos.le (mul_nonneg hC.le (Real.exp_pos _).le)) (norm2_nonneg' v)
    calc |det2 (matApp (liftCocycleStep A d i₀.val z_lift n l) E_n) v| / |det2 E_n Y_n| *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j) Y_n)
        ≤ (2 * (C * Real.exp (-(χ₀ - ε / 2) * ((n - l : ℕ) : ℝ))) * norm2 v) * C *
            (C * Real.exp ((χ₀ + ε) * ((n - j : ℕ) : ℝ))) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul
            (mul_le_mul hdle hdetn_inv (inv_nonneg.mpr hdetn_pos.le) hnn1)
            hYn_j (norm2_nonneg' _) (mul_nonneg hnn1 hC.le)
      _ = 2 * C ^ 3 * (Real.exp (-(χ₀ - ε / 2) * ((n - l : ℕ) : ℝ)) *
            Real.exp ((χ₀ + ε) * ((n - j : ℕ) : ℝ))) * norm2 v := by ring
      _ = _ := by rw [hexp]
  by_cases hcmp : l ≤ n - j
  · rwa [min_eq_left hcmp]
  · rw [min_eq_right (le_of_not_ge hcmp)]; exact hbd_bwd

/-- **Two-endpoint unstable projection bound**: for `0 ≤ j ≤ l ≤ n`,
`‖T_{l, j} P_l^u v‖ ≤ 2 C³ exp(-(χ₀ - ε/2)(l - j) + (3ε/2) min(j, n - l)) ‖v‖`. -/
theorem pesin_projU_bound {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    (hε : 0 < ε) (hχ : 10 * ε < χ₀) (hC : 0 < C)
    {i₀ : Fin d.period} {z_lift E₀ Y₀ E_n Y_n : ℝ × ℝ} {n : ℕ}
    (h0 : ((i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ ε C)
    (hn : ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift), E_n, Y_n) ∈ PesinTuple A d χ₀ ε C)
    {j l : ℕ} (hjl : j ≤ l) (hln : l ≤ n) (v : ℝ × ℝ) :
    norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j)
        (projU A d i₀.val z_lift E₀ Y₀ l v)) ≤
      2 * C ^ 3 * Real.exp (-(χ₀ - ε / 2) * ((l - j : ℕ) : ℝ) +
        (3 * ε / 2) * ((min j (n - l) : ℕ) : ℝ)) * norm2 v := by
  have hjn : j ≤ n := le_trans hjl hln
  have hdet0 : C⁻¹ ≤ |det2 E₀ Y₀| := h0.2.2.1
  have hdet0_pos : 0 < |det2 E₀ Y₀| := lt_of_lt_of_le (inv_pos.mpr hC) hdet0
  have hdet0_inv : |det2 E₀ Y₀|⁻¹ ≤ C := (inv_le_comm₀ hdet0_pos hC).mpr hdet0
  have hdetn : C⁻¹ ≤ |det2 E_n Y_n| := hn.2.2.1
  have hdetn_pos : 0 < |det2 E_n Y_n| := lt_of_lt_of_le (inv_pos.mpr hC) hdetn
  have hdetn_inv : |det2 E_n Y_n|⁻¹ ≤ C := (inv_le_comm₀ hdetn_pos hC).mpr hdetn
  have hbd_fwd : norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j)
      (projU A d i₀.val z_lift E₀ Y₀ l v)) ≤
      2 * C ^ 3 * Real.exp (-(χ₀ - ε / 2) * ((l - j : ℕ) : ℝ) +
        (3 * ε / 2) * (j : ℝ)) * norm2 v := by
    rw [liftCocycleStep_projU, norm2_smul', abs_div]
    have hYl := (h0.2.2.2.2.1 l).2
    have hEj := (h0.2.2.2.1 j).2
    rw [← scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ l z_lift] at hYl
    rw [← scheduleLiftDerivIter_eq_cocycleProdGen A d i₀ j z_lift] at hEj
    have hdle : |det2 v (matApp (scheduleLiftDerivIter A d i₀.val l z_lift) Y₀)| ≤
        2 * norm2 v * (C * Real.exp (-(χ₀ - ε / 2) * (l : ℝ))) :=
      (det2_abs_le _ _).trans (mul_le_mul_of_nonneg_left hYl (mul_nonneg two_pos.le (norm2_nonneg' v)))
    have hexp : Real.exp (-(χ₀ - ε / 2) * (l : ℝ)) * Real.exp ((χ₀ + ε) * (j : ℝ)) =
        Real.exp (-(χ₀ - ε / 2) * ((l - j : ℕ) : ℝ) + (3 * ε / 2) * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1
      rw [Nat.cast_sub hjl]; ring
    have hnn1 : 0 ≤ 2 * norm2 v * (C * Real.exp (-(χ₀ - ε / 2) * (l : ℝ))) :=
      mul_nonneg (mul_nonneg two_pos.le (norm2_nonneg' v)) (mul_nonneg hC.le (Real.exp_pos _).le)
    calc |det2 v (matApp (scheduleLiftDerivIter A d i₀.val l z_lift) Y₀)| / |det2 E₀ Y₀| *
          norm2 (matApp (scheduleLiftDerivIter A d i₀.val j z_lift) E₀)
        ≤ (2 * norm2 v * (C * Real.exp (-(χ₀ - ε / 2) * (l : ℝ)))) * C *
            (C * Real.exp ((χ₀ + ε) * (j : ℝ))) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul
            (mul_le_mul hdle hdet0_inv (inv_nonneg.mpr hdet0_pos.le) hnn1)
            hEj (norm2_nonneg' _) (mul_nonneg hnn1 hC.le)
      _ = 2 * C ^ 3 * (Real.exp (-(χ₀ - ε / 2) * (l : ℝ)) * Real.exp ((χ₀ + ε) * (j : ℝ))) *
            norm2 v := by ring
      _ = _ := by rw [hexp]
  have hbd_bwd : norm2 (matApp (liftCocycleStep A d i₀.val z_lift l j)
      (projU A d i₀.val z_lift E₀ Y₀ l v)) ≤
      2 * C ^ 3 * Real.exp (-(χ₀ - ε / 2) * ((l - j : ℕ) : ℝ) +
        (3 * ε / 2) * ((n - l : ℕ) : ℝ)) * norm2 v := by
    obtain ⟨hparE, hparY⟩ := pesin_endpoint_parallel hε hχ hC h0 hn
    have hdetn_ne : det2 E_n Y_n ≠ 0 := abs_pos.mp hdetn_pos
    set Tn := scheduleLiftDerivIter A d i₀.val n z_lift
    have hTnE : matApp Tn E₀ = (det2 (matApp Tn E₀) Y_n / det2 E_n Y_n) • E_n := by
      have hc := cramer_decomp hdetn_ne (matApp Tn E₀)
      have h0' : det2 E_n (matApp Tn E₀) = 0 := by
        have : det2 E_n (matApp Tn E₀) = -det2 (matApp Tn E₀) E_n := by simp [det2]; ring
        rw [this, hparE, neg_zero]
      rw [h0', zero_div, zero_smul, add_zero] at hc; exact hc
    have hTnY : matApp Tn Y₀ = (det2 E_n (matApp Tn Y₀) / det2 E_n Y_n) • Y_n := by
      have hc := cramer_decomp hdetn_ne (matApp Tn Y₀)
      rw [hparY, zero_div, zero_smul, zero_add] at hc; exact hc
    set lamE := det2 (matApp Tn E₀) Y_n / det2 E_n Y_n
    set lamY := det2 E_n (matApp Tn Y₀) / det2 E_n Y_n
    have hprod_lam : lamE * lamY * det2 E_n Y_n = det2 E₀ Y₀ := by
      have h1 : det2 (matApp Tn E₀) (matApp Tn Y₀) = det2 E₀ Y₀ := by
        rw [det2_matApp_eq, scheduleLiftDerivIter_det_one', one_mul]
      rw [← h1, hTnE, hTnY]; simp [det2]; ring
    have hTnl : matApp (scheduleLiftDerivIter A d i₀.val l z_lift) Y₀ =
        lamY • matApp (liftCocycleStep A d i₀.val z_lift n l) Y_n := by
      rw [← matApp_smul, ← hTnY, ← matApp_mul_eq']
      dsimp only [Tn]
      rw [← liftCocycleStep_zero A d i₀.val z_lift n, liftCocycleStep_comp, liftCocycleStep_zero]
    have hTnj : matApp (scheduleLiftDerivIter A d i₀.val j z_lift) E₀ =
        lamE • matApp (liftCocycleStep A d i₀.val z_lift n j) E_n := by
      rw [← matApp_smul, ← hTnE, ← matApp_mul_eq']
      dsimp only [Tn]
      rw [← liftCocycleStep_zero A d i₀.val z_lift n, liftCocycleStep_comp, liftCocycleStep_zero]
    have hrew : matApp (liftCocycleStep A d i₀.val z_lift l j)
        (projU A d i₀.val z_lift E₀ Y₀ l v) =
        (det2 v (matApp (liftCocycleStep A d i₀.val z_lift n l) Y_n) / det2 E_n Y_n) •
          matApp (liftCocycleStep A d i₀.val z_lift n j) E_n := by
      rw [liftCocycleStep_projU, hTnl, hTnj]
      have hdet_sm : det2 v (lamY • matApp (liftCocycleStep A d i₀.val z_lift n l) Y_n) =
          lamY * det2 v (matApp (liftCocycleStep A d i₀.val z_lift n l) Y_n) := by simp [det2]; ring
      rw [hdet_sm, smul_smul]
      congr 1
      have hdet0_ne : det2 E₀ Y₀ ≠ 0 := abs_pos.mp hdet0_pos
      have hlam_ne : lamE * lamY ≠ 0 := by
        intro h0'; rw [h0', zero_mul] at hprod_lam; exact hdet0_ne hprod_lam.symm
      have hlamE_ne : lamE ≠ 0 := left_ne_zero_of_mul hlam_ne
      have hlamY_ne : lamY ≠ 0 := right_ne_zero_of_mul hlam_ne
      rw [← hprod_lam]
      field_simp [hdetn_ne, hlamE_ne, hlamY_ne]
    rw [hrew, norm2_smul', abs_div]
    have hYn_l := (hn.2.2.2.2.2.2 (n - l)).2
    have hEn_j := (hn.2.2.2.2.2.1 (n - j)).2
    rw [← liftCocycleStep_from_n_eq_invCocycle A d i₀ z_lift hln] at hYn_l
    rw [← liftCocycleStep_from_n_eq_invCocycle A d i₀ z_lift hjn] at hEn_j
    have hdle : |det2 v (matApp (liftCocycleStep A d i₀.val z_lift n l) Y_n)| ≤
        2 * norm2 v * (C * Real.exp ((χ₀ + ε) * ((n - l : ℕ) : ℝ))) :=
      (det2_abs_le _ _).trans (mul_le_mul_of_nonneg_left hYn_l (mul_nonneg two_pos.le (norm2_nonneg' v)))
    have hexp : Real.exp ((χ₀ + ε) * ((n - l : ℕ) : ℝ)) *
        Real.exp (-(χ₀ - ε / 2) * ((n - j : ℕ) : ℝ)) =
        Real.exp (-(χ₀ - ε / 2) * ((l - j : ℕ) : ℝ) + (3 * ε / 2) * ((n - l : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1
      rw [Nat.cast_sub hln, Nat.cast_sub hjn, Nat.cast_sub hjl]; ring
    have hnn1 : 0 ≤ 2 * norm2 v * (C * Real.exp ((χ₀ + ε) * ((n - l : ℕ) : ℝ))) :=
      mul_nonneg (mul_nonneg two_pos.le (norm2_nonneg' v)) (mul_nonneg hC.le (Real.exp_pos _).le)
    calc |det2 v (matApp (liftCocycleStep A d i₀.val z_lift n l) Y_n)| / |det2 E_n Y_n| *
          norm2 (matApp (liftCocycleStep A d i₀.val z_lift n j) E_n)
        ≤ (2 * norm2 v * (C * Real.exp ((χ₀ + ε) * ((n - l : ℕ) : ℝ)))) * C *
            (C * Real.exp (-(χ₀ - ε / 2) * ((n - j : ℕ) : ℝ))) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul
            (mul_le_mul hdle hdetn_inv (inv_nonneg.mpr hdetn_pos.le) hnn1)
            hEn_j (norm2_nonneg' _) (mul_nonneg hnn1 hC.le)
      _ = 2 * C ^ 3 * (Real.exp ((χ₀ + ε) * ((n - l : ℕ) : ℝ)) *
            Real.exp (-(χ₀ - ε / 2) * ((n - j : ℕ) : ℝ))) * norm2 v := by ring
      _ = _ := by rw [hexp]
  by_cases hcmp : j ≤ n - l
  · rwa [min_eq_left hcmp]
  · rw [min_eq_right (le_of_not_ge hcmp)]; exact hbd_bwd

end SmallParameterStandardMap.Rigidity.R10
