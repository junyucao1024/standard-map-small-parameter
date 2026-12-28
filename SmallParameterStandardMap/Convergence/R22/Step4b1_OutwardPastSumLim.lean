module

public import SmallParameterStandardMap.Convergence.R22.Step4a2b_OutwardLocalFormError
public import SmallParameterStandardMap.Convergence.R22.Step2b2b2b2_ExteriorConvergence
public import SmallParameterStandardMap.Convergence.R22.Step0a_FramesAndSecant
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# R22 Step 4b1: Outward Past-Sum Limit, Transport Shift & Coefficient Derivative Identities (`R22` L125–138)

Proves the four core analytic and algebraic pillars for the sampled line derivative (`R22` L123–140):
1. `unique_contracting_unit_bracket_vector`: uniqueness of the past-contracting vector `E_0(t)`
   normalized by `B.det * det2 E_0 (deriv (C_canon.Γ 0) t) = 1` (`R22` L125).
2. `scheduleSignedSecant_shift_step` & `scheduleSignedSecant_shift_int`: exact one-step and
   arbitrary integer-shift telescoping of `scheduleSignedSecant A d (i₀ + k) (C.Γ k t) (E k) (y k) 0`
   (`R22` L136).
3. `outward_localForm_summable_tail_limit`: dominated convergence of finite outward local-form sums
   with uniform stretched-exponential `C (2 + i)^C exp (-c i^{3/4})` tails (`R22` L127–135).
4. `det2_normalizer_deriv`, `det2_inv_step_deriv_eq`, `det2_pushforward_deriv_step`, and
   `coeff_deriv_eq_det2_sub`: exact algebraic identities for normalizing determinant derivatives,
   inverse step derivative signs (`R22` L134–135), inward step transport (`R22` L136), and
   `Ĉ'(t) = det2 E (E') - det2 E (D₀' + Ĉ y₀')` (`R22` L138).
-/

namespace SmallParameterStandardMap.R22.Step4b

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step4a
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Uniqueness of Past-Contracting Unit-Bracket Vector (`R22` L125) -/

private lemma scheduleLiftDeriv_det_one (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d i z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

private lemma det2_matApp_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  unfold det2 matApp; simp [Matrix.det_fin_two]; ring

lemma det2_scheduleVecPast_const (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ u v : ℝ × ℝ) :
    ∀ m : ℕ, det2 (scheduleVecPast A d i₀ z₀ u m) (scheduleVecPast A d i₀ z₀ v m) = det2 u v
  | 0 => rfl
  | m + 1 => by
      dsimp only [scheduleVecPast]
      rw [det2_matApp_eq, Matrix.det_nonsing_inv, scheduleLiftDeriv_det_one, Ring.inverse_one, one_mul]
      exact det2_scheduleVecPast_const A d i₀ z₀ u v m

/-- Elementary 2D collinearity uniqueness: if `det2 u v = 0` and `det2 u y = det2 v y ≠ 0`, then `u = v`. -/
lemma eq_of_det2_zero_and_bracket_eq {u v y : ℝ × ℝ}
    (huy : det2 u y ≠ 0) (huv : det2 u v = 0) (hbr : det2 u y = det2 v y) : u = v := by
  unfold det2 at huy huv hbr
  have h1 : (u.1 * y.2 - u.2 * y.1) * (u.1 - v.1) = 0 := by linear_combination u.1 * hbr - y.1 * huv
  have h2 : (u.1 * y.2 - u.2 * y.1) * (u.2 - v.2) = 0 := by linear_combination u.2 * hbr - y.2 * huv
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left huy))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left huy))

/-- **Uniqueness of past-contracting normalized vector (`R22` L125):**
any two vectors `E₁, E₂` at `(i₀, z₀)` that both contract to `0` under `scheduleVecPast`
(i.e. `norm2 (scheduleVecPast A d i₀ z₀ E₁ m) * norm2 (scheduleVecPast A d i₀ z₀ E₂ m) → 0`)
and share the same nonzero determinant `det2 E₁ y = det2 E₂ y ≠ 0` must be equal (`E₁ = E₂`). -/
theorem unique_contracting_unit_bracket_vector {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ y E₁ E₂ : ℝ × ℝ}
    (hbr_ne : det2 E₁ y ≠ 0) (hbr_eq : det2 E₁ y = det2 E₂ y)
    (hprod_zero : Tendsto (fun m : ℕ =>
      norm2 (scheduleVecPast A d i₀ z₀ E₁ m) * norm2 (scheduleVecPast A d i₀ z₀ E₂ m)) atTop (𝓝 0)) :
    E₁ = E₂ := by
  have hdet0 : det2 E₁ E₂ = 0 := by
    have habs0 : |det2 E₁ E₂| ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hprod_zero fun m => ?_
      rw [← det2_scheduleVecPast_const A d i₀ z₀ E₁ E₂ m]
      unfold norm2 normSq2
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by unfold det2; nlinarith [sq_nonneg ((scheduleVecPast A d i₀ z₀ E₁ m).1 * (scheduleVecPast A d i₀ z₀ E₂ m).1 + (scheduleVecPast A d i₀ z₀ E₁ m).2 * (scheduleVecPast A d i₀ z₀ E₂ m).2)])
    exact abs_nonpos_iff.mp habs0
  exact eq_of_det2_zero_and_bracket_eq hbr_ne hdet0 hbr_eq

/-- Backward cocycle along `scheduleInvMap` matches `scheduleVecPast` at `z = (i₀, radianLiftProj z₀)`. -/
lemma scheduleVecPast_eq_cocycleInv (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (z₀ v₀ : ℝ × ℝ) :
    ∀ m : ℕ,
      let z_m := scheduleTwoSidedOrb A d (i₀.val : ℤ) z₀ (-(m : ℤ))
      ((scheduleInvMap A d)^[m] (i₀, radianLiftProj z₀)).1.val =
        (((i₀.val : ℤ) - (m : ℤ)) % (d.period : ℤ)).toNat ∧
      ((scheduleInvMap A d)^[m] (i₀, radianLiftProj z₀)).2 = radianLiftProj z_m ∧
      scheduleVecPast A d (i₀.val : ℤ) z₀ v₀ m =
        matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (i₀, radianLiftProj z₀) m) v₀ := by
  intro m; induction m with
  | zero =>
    simp [scheduleTwoSidedOrb, scheduleLiftIter, scheduleVecPast, cocycleProdGen, matApp_one,
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i₀.isLt)]
  | succ m ih =>
    obtain ⟨hi_m, hz_m, hv_m⟩ := ih
    have hpd_pos : 0 < d.period := d.period_pos
    have hstep_orb : scheduleTwoSidedOrb A d (i₀.val : ℤ) z₀ (-((m + 1 : ℕ) : ℤ)) =
        scheduleLiftInv A d ((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d (i₀.val : ℤ) z₀ (-(m : ℤ))) := by
      cases m with
      | zero => rfl
      | succ k => rfl
    set x_m := (scheduleInvMap A d)^[m] (i₀, radianLiftProj z₀)
    have hdec_mod : ∀ a < d.period, ((a + d.period - 1) % d.period + 1) % d.period = a := by
      intro a ha
      by_cases h0 : a = 0
      · rw [h0]; simp [Nat.sub_add_cancel hpd_pos]
      · have hlt1 : a - 1 < d.period := by omega
        have hadd1 : a + d.period - 1 = d.period + (a - 1) := by omega
        rw [hadd1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.mod_eq_of_lt ha]
    have hidx_next : (scheduleInvMap A d x_m).1.val =
        (((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)) % (d.period : ℤ)).toNat := by
      -- `scheduleInvMap` decrements the cyclic index mod `d.period` by 1
      have h1 : (scheduleInvMap A d x_m).1.val = (x_m.1.val + d.period - 1) % d.period := by
        simp only [scheduleInvMap, scheduleRev, scheduleMap]
        rw [hdec_mod x_m.1.val x_m.1.isLt]
      rw [h1, hi_m]
      have hmod_nonneg : ∀ a : ℤ, 0 ≤ a % (d.period : ℤ) :=
        fun a => Int.emod_nonneg a (by exact_mod_cast hpd_pos.ne')
      have hmod_lt : ∀ a : ℤ, a % (d.period : ℤ) < (d.period : ℤ) :=
        fun a => Int.emod_lt_of_pos a (by exact_mod_cast hpd_pos)
      set r := ((i₀.val : ℤ) - (m : ℤ)) % (d.period : ℤ)
      have hr0 : 0 ≤ r := hmod_nonneg _
      have hrlt : r < (d.period : ℤ) := hmod_lt _
      have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have hcong : (((r.toNat + d.period - 1) % d.period : ℕ) : ℤ) =
          ((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)) % (d.period : ℤ) := by
        rw [Int.natCast_emod, Int.ofNat_sub (by omega), Nat.cast_add, Nat.cast_one, hr_cast]
        have h1' : (r + (d.period : ℤ) - 1) % (d.period : ℤ) = (r - 1) % (d.period : ℤ) := by
          rw [show r + (d.period : ℤ) - 1 = (r - 1) + (d.period : ℤ) by ring, Int.add_emod_right]
        rw [h1']
        have h2' : (i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ) = ((i₀.val : ℤ) - (m : ℤ)) - 1 := by push_cast; ring
        rw [h2']
        calc (r - 1) % (d.period : ℤ)
            = (r % (d.period : ℤ) - 1 % (d.period : ℤ)) % (d.period : ℤ) := Int.sub_emod _ _ _
          _ = (((i₀.val : ℤ) - (m : ℤ)) % (d.period : ℤ) - 1 % (d.period : ℤ)) % (d.period : ℤ) := by
              rw [Int.emod_emod]
          _ = ((i₀.val : ℤ) - (m : ℤ) - 1) % (d.period : ℤ) := (Int.sub_emod _ _ _).symm
      exact Int.ofNat.inj (by simpa only [Int.ofNat_eq_natCast] using hcong.trans (Int.toNat_of_nonneg (hmod_nonneg _)).symm)
    have hentry_eq : d.entry ((scheduleInvMap A d x_m).1.val) =
        d.entry ((i₀.val : ℤ) + -((m + 1 : ℕ) : ℤ)).natAbs := by
      have hsub : (i₀.val : ℤ) + -((m + 1 : ℕ) : ℤ) = (i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ) := by ring
      rw [hidx_next, hsub]
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ =>
        have hpar : ((((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)) % 2).toNat) % 2 =
            ((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs % 2 := by
          omega
        change (if ((((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)) % 2).toNat) % 2 = 0 then (1 : ℝ) else γ) =
          if ((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs % 2 = 0 then (1 : ℝ) else γ
        rw [hpar]
    have hpt_next : (scheduleInvMap A d x_m).2 =
        radianLiftProj (scheduleTwoSidedOrb A d (i₀.val : ℤ) z₀ (-((m + 1 : ℕ) : ℤ))) := by
      rw [hstep_orb]
      set zm := scheduleTwoSidedOrb A d (i₀.val : ℤ) z₀ (-(m : ℤ))
      have hxm2 : x_m.2 = radianLiftProj zm := hz_m
      have hent2 : d.entry ((x_m.1.val + d.period - 1) % d.period) =
          d.entry ((i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs := by
        have h1 : (scheduleInvMap A d x_m).1.val = (x_m.1.val + d.period - 1) % d.period := by
          simp only [scheduleInvMap, scheduleRev, scheduleMap]
          rw [hdec_mod x_m.1.val x_m.1.isLt]
        rw [← h1, hentry_eq, show (i₀.val : ℤ) + -((m + 1 : ℕ) : ℤ) = (i₀.val : ℤ) - ((m + 1 : ℕ) : ℤ) by ring]
      have hsin_eq : sineRad (zm.2 : RadianCircle) = Real.sin zm.2 :=
        Real.sin_periodic.lift_coe zm.2
      simp only [scheduleInvMap, scheduleRev, scheduleMap, hxm2, radianLiftProj, scheduleLiftInv, hent2]
      ext
      · rfl
      · dsimp only
        rw [hsin_eq]
        change QuotientAddGroup.mk zm.2 + QuotientAddGroup.mk zm.2 - QuotientAddGroup.mk zm.1 +
            QuotientAddGroup.mk _ = QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (by ring)
    have hmat_eq : scheduleInvDerivMat A d x_m =
        (scheduleLiftDeriv A d ((i₀.val : ℤ) + -((m + 1 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d (i₀.val : ℤ) z₀ (-((m + 1 : ℕ) : ℤ))))⁻¹ := by
      unfold scheduleInvDerivMat scheduleDerivMat scheduleLiftDeriv
      rw [hentry_eq, hpt_next]
      simp only [radianLiftProj, cosRad, Real.cos_periodic.lift_coe]
    refine ⟨by simpa [Function.iterate_succ_apply'] using hidx_next,
      by simpa [Function.iterate_succ_apply'] using hpt_next, ?_⟩
    dsimp only [scheduleVecPast, cocycleProdGen]
    rw [hv_m, ← matApp_mul, hmat_eq]

/-! ## 2. Exact Integer-Shift Telescoping of `scheduleSignedSecant` (`R22` L136) -/

/-- Exact one-step forward shift of `scheduleTwoSidedOrb` along `scheduleLift`. -/
lemma scheduleTwoSidedOrb_shift_one (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) :
    ∀ j : ℤ,
      scheduleTwoSidedOrb A d (i₀ + 1) (scheduleLift A d i₀ z₀) j =
        scheduleTwoSidedOrb A d i₀ z₀ (j + 1) := by
  have hinv_left : ∀ (idx : ℤ) (w : ℝ × ℝ),
      scheduleLiftInv A d idx (scheduleLift A d idx w) = w := fun idx w => by
    unfold scheduleLiftInv scheduleLift; ext <;> simp
  have hinv_right : ∀ (idx : ℤ) (w : ℝ × ℝ),
      scheduleLift A d idx (scheduleLiftInv A d idx w) = w := fun idx w => by
    unfold scheduleLiftInv scheduleLift; ext <;> simp
  intro j; cases j with
  | ofNat n =>
    induction n with
    | zero => simp [scheduleTwoSidedOrb, scheduleLiftIter]
    | succ n ih =>
      have ih' : scheduleTwoSidedOrb A d (i₀ + 1) (scheduleLift A d i₀ z₀) (n : ℤ) =
          scheduleTwoSidedOrb A d i₀ z₀ ((n : ℤ) + 1) := ih
      show scheduleLift A d (i₀ + 1 + (n : ℤ)) (scheduleTwoSidedOrb A d (i₀ + 1) (scheduleLift A d i₀ z₀) (n : ℤ)) =
        scheduleLift A d (i₀ + ((n + 1 : ℕ) : ℤ)) (scheduleTwoSidedOrb A d i₀ z₀ ((n : ℤ) + 1))
      rw [ih']; congr 1; push_cast; ring
  | negSucc k =>
    induction k with
    | zero =>
      show scheduleLiftInv A d (i₀ + 1 - 1) (scheduleLift A d i₀ z₀) = z₀
      rw [add_sub_cancel_right]; exact hinv_left i₀ z₀
    | succ k ih =>
      show scheduleLiftInv A d (i₀ + 1 - ((k + 2 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d (i₀ + 1) (scheduleLift A d i₀ z₀) (Int.negSucc k)) =
        scheduleTwoSidedOrb A d i₀ z₀ (Int.negSucc (k + 1) + 1)
      rw [ih]
      have hidx : i₀ + 1 - ((k + 2 : ℕ) : ℤ) = i₀ - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hneg : Int.negSucc k + 1 = -(k : ℤ) := by omega
      have hneg2 : Int.negSucc (k + 1) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
      rw [hidx, hneg, hneg2]
      cases k with
      | zero => rfl
      | succ k' => rfl

/-- Exact one-step shift of `scheduleSignedSecant` with `a = 0` (`R22` L136):
advancing by one inward step `j ↦ j + 1` adds `det2 E₁ (D²f_j(z₀)[y₀, E₀])`. -/
theorem scheduleSignedSecant_shift_one {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E₀ y₀ : ℝ × ℝ}
    (hsum : Summable (scheduleSecantTerm A d i₀ z₀ E₀ y₀ 0)) :
    let z₁ := scheduleLift A d i₀ z₀
    let M₀ := scheduleLiftDeriv A d i₀ z₀
    let E₁ := matApp M₀ E₀
    let y₁ := matApp M₀ y₀
    Summable (scheduleSecantTerm A d (i₀ + 1) z₁ E₁ y₁ 0) ∧
    scheduleSignedSecant A d (i₀ + 1) z₁ E₁ y₁ 0 =
      scheduleSignedSecant A d i₀ z₀ E₀ y₀ 0 +
        det2 E₁ (scheduleLiftDeriv2 A d i₀ z₀ y₀ E₀) := by
  intro z₁ M₀ E₁ y₁
  have hM₀L : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (by rw [scheduleLiftDeriv_det_one]; exact isUnit_one)
  have hvec_shift : ∀ k : ℕ,
      scheduleVecPast A d (i₀ + 1) z₁ E₁ (k + 1) = scheduleVecPast A d i₀ z₀ E₀ k := by
    intro k; induction k with
    | zero =>
      dsimp only [scheduleVecPast]
      have hidx : i₀ + 1 + -((1 : ℕ) : ℤ) = i₀ := by omega
      have horb : scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((1 : ℕ) : ℤ)) = z₀ := by
        simpa [scheduleTwoSidedOrb, scheduleLiftIter] using scheduleTwoSidedOrb_shift_one A d i₀ z₀ (-1)
      rw [hidx, horb]
      change matApp M₀⁻¹ (matApp M₀ E₀) = E₀
      rw [← matApp_mul, hM₀L, matApp_one]
    | succ k ih =>
      change matApp (scheduleLiftDeriv A d (i₀ + 1 + -((k + 2 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((k + 2 : ℕ) : ℤ))))⁻¹
          (scheduleVecPast A d (i₀ + 1) z₁ E₁ (k + 1)) =
        matApp (scheduleLiftDeriv A d (i₀ + -((k + 1 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ))))⁻¹
          (scheduleVecPast A d i₀ z₀ E₀ k)
      have hidx : i₀ + 1 + -((k + 2 : ℕ) : ℤ) = i₀ + -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have horb : scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((k + 2 : ℕ) : ℤ)) =
          scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ)) := by
        have h := scheduleTwoSidedOrb_shift_one A d i₀ z₀ (-((k + 2 : ℕ) : ℤ))
        rwa [show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      rw [hidx, horb, ih]
  have hvar_shift : ∀ k : ℕ,
      scheduleVarPast A d (i₀ + 1) z₁ y₁ 0 (k + 1) = scheduleVarPast A d i₀ z₀ y₀ 0 k := by
    intro k; induction k with
    | zero =>
      dsimp only [scheduleVarPast]
      have hidx : i₀ + 1 + -((1 : ℕ) : ℤ) = i₀ := by omega
      have horb : scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((1 : ℕ) : ℤ)) = z₀ := by
        simpa [scheduleTwoSidedOrb, scheduleLiftIter] using scheduleTwoSidedOrb_shift_one A d i₀ z₀ (-1)
      rw [hidx, horb]
      have hb0 : y₁ - ((0 : ℝ) * A * d.entry i₀.natAbs * Real.sin z₀.1, (0 : ℝ)) = y₁ :=
        Prod.ext (by simp) (by simp)
      rw [hb0]
      change matApp M₀⁻¹ (matApp M₀ y₀) = y₀
      rw [← matApp_mul, hM₀L, matApp_one]
    | succ k ih =>
      change matApp (scheduleLiftDeriv A d (i₀ + 1 + -((k + 2 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((k + 2 : ℕ) : ℤ))))⁻¹
          (scheduleVarPast A d (i₀ + 1) z₁ y₁ 0 (k + 1) -
            ((0 : ℝ) * A * d.entry (i₀ + 1 + -((k + 2 : ℕ) : ℤ)).natAbs *
              Real.sin (scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((k + 2 : ℕ) : ℤ))).1, 0)) =
        matApp (scheduleLiftDeriv A d (i₀ + -((k + 1 : ℕ) : ℤ))
          (scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ))))⁻¹
          (scheduleVarPast A d i₀ z₀ y₀ 0 k -
            ((0 : ℝ) * A * d.entry (i₀ + -((k + 1 : ℕ) : ℤ)).natAbs *
              Real.sin (scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ))).1, 0))
      have hidx : i₀ + 1 + -((k + 2 : ℕ) : ℤ) = i₀ + -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have horb : scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((k + 2 : ℕ) : ℤ)) =
          scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ)) := by
        have h := scheduleTwoSidedOrb_shift_one A d i₀ z₀ (-((k + 2 : ℕ) : ℤ))
        rwa [show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      rw [hidx, horb, ih]
  have hterm_succ : ∀ k : ℕ,
      scheduleSecantTerm A d (i₀ + 1) z₁ E₁ y₁ 0 (k + 1) = scheduleSecantTerm A d i₀ z₀ E₀ y₀ 0 k := by
    intro k
    unfold scheduleSecantTerm
    have hidx : i₀ + 1 + -((k + 2 : ℕ) : ℤ) = i₀ + -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have horb : scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((k + 2 : ℕ) : ℤ)) =
        scheduleTwoSidedOrb A d i₀ z₀ (-((k + 1 : ℕ) : ℤ)) := by
      have h := scheduleTwoSidedOrb_shift_one A d i₀ z₀ (-((k + 2 : ℕ) : ℤ))
      rwa [show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
    dsimp only
    rw [hidx, horb, hvec_shift (k + 1), hvec_shift k, hvar_shift (k + 1)]
  have hterm_zero : scheduleSecantTerm A d (i₀ + 1) z₁ E₁ y₁ 0 0 =
      det2 E₁ (scheduleLiftDeriv2 A d i₀ z₀ y₀ E₀) := by
    unfold scheduleSecantTerm
    have hidx : i₀ + 1 + -((1 : ℕ) : ℤ) = i₀ := by omega
    have horb : scheduleTwoSidedOrb A d (i₀ + 1) z₁ (-((1 : ℕ) : ℤ)) = z₀ := by
      simpa [scheduleTwoSidedOrb, scheduleLiftIter] using scheduleTwoSidedOrb_shift_one A d i₀ z₀ (-1)
    dsimp only
    rw [hidx, horb, hvec_shift 0, hvar_shift 0]
    simp only [scheduleVecPast, scheduleVarPast, zero_mul]
    exact congrArg (det2 E₁) (Prod.ext (add_zero _) (add_zero _))
  have hsum1 : Summable (scheduleSecantTerm A d (i₀ + 1) z₁ E₁ y₁ 0) :=
    (summable_nat_add_iff 1).mp (hsum.congr fun k => (hterm_succ k).symm)
  refine ⟨hsum1, ?_⟩
  unfold scheduleSignedSecant
  rw [hsum1.tsum_eq_zero_add, hterm_zero, add_comm]
  congr 1
  exact tsum_congr hterm_succ

/-! ## 3. Dominated Convergence for Outward Local Form Sums (`R22` L127–135) -/

/-- Stretched exponential majorant `(2 + i)^C_u * exp (-c * (i : ℝ)^(3/4))` is summable on `ℕ`. -/
lemma summable_poly_stretched_exp {C_u c : ℝ} (hc : 0 < c) :
    Summable (fun i : ℕ => (2 + (i : ℝ)) ^ C_u * Real.exp (-c * ((i : ℝ) ^ (3 / 4 : ℝ)))) := by
  let M : ℝ := max C_u 0
  let P : ℝ := (4 / 3 : ℝ) * (M + 2)
  let K : ℝ := 4 * (3 : ℝ) ^ M
  have hM_nn : 0 ≤ M := le_max_right C_u 0
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hbound : ∀ i : ℕ, 1 ≤ i →
      ((i : ℝ) + 1) ^ 2 * (2 + (i : ℝ)) ^ C_u ≤ K * ((i : ℝ) ^ (3 / 4 : ℝ)) ^ P := by
    intro i hi
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi0 : 0 ≤ (i : ℝ) := by linarith
    have hpow1 : ((i : ℝ) + 1) ^ 2 ≤ 4 * (i : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [sq_nonneg ((i : ℝ) - 1)]
    have hpow2 : (2 + (i : ℝ)) ^ C_u ≤ (3 : ℝ) ^ M * (i : ℝ) ^ M := by
      calc (2 + (i : ℝ)) ^ C_u ≤ (2 + (i : ℝ)) ^ M :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left C_u 0)
        _ ≤ (3 * (i : ℝ)) ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM_nn
        _ = (3 : ℝ) ^ M * (i : ℝ) ^ M := Real.mul_rpow (by norm_num) hi0
    have hrpow : ((i : ℝ) ^ (3 / 4 : ℝ)) ^ P = (i : ℝ) ^ (M + 2) := by
      rw [← Real.rpow_mul hi0]; congr 1; dsimp [P]; ring
    rw [hrpow, Real.rpow_add (by linarith : (0 : ℝ) < (i : ℝ))]
    calc ((i : ℝ) + 1) ^ 2 * (2 + (i : ℝ)) ^ C_u
        ≤ (4 * (i : ℝ) ^ (2 : ℝ)) * ((3 : ℝ) ^ M * (i : ℝ) ^ M) :=
          mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = K * ((i : ℝ) ^ M * (i : ℝ) ^ (2 : ℝ)) := by dsimp [K]; ring
  have hlim_x : Tendsto (fun x : ℝ => K * x ^ P * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => y ^ P * Real.exp (-y)) atTop (𝓝 0) :=
      (isLittleO_rpow_exp_atTop (s := P)).tendsto_div_nhds_zero.congr fun y => by
        rw [div_eq_mul_inv, Real.exp_neg]
    have h1 := (h0.comp (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (K * c ^ (-P))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_def, id_eq]
    rw [Real.mul_rpow hc.le hx.le]
    have hcc : c ^ (-P) * c ^ P = 1 := by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc K * c ^ (-P) * (c ^ P * x ^ P * Real.exp (-(c * x)))
        = K * (c ^ (-P) * c ^ P) * x ^ P * Real.exp (-c * x) := by rw [neg_mul]; ring
      _ = K * x ^ P * Real.exp (-c * x) := by rw [hcc, mul_one]
  have hrpow_top : Tendsto (fun i : ℕ => (i : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have hev_le : ∀ᶠ i : ℕ in atTop,
      (2 + (i : ℝ)) ^ C_u * Real.exp (-c * ((i : ℝ) ^ (3 / 4 : ℝ))) ≤ (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, (hlim_x.comp hrpow_top).eventually (Iio_mem_nhds zero_lt_one)] with i hi hlt
    have hpos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 := by positivity
    have hmul : ((i : ℝ) + 1) ^ 2 * ((2 + (i : ℝ)) ^ C_u * Real.exp (-c * ((i : ℝ) ^ (3 / 4 : ℝ)))) ≤ 1 := by
      calc ((i : ℝ) + 1) ^ 2 * ((2 + (i : ℝ)) ^ C_u * Real.exp (-c * ((i : ℝ) ^ (3 / 4 : ℝ))))
          = (((i : ℝ) + 1) ^ 2 * (2 + (i : ℝ)) ^ C_u) * Real.exp (-c * ((i : ℝ) ^ (3 / 4 : ℝ))) := by ring
        _ ≤ (K * ((i : ℝ) ^ (3 / 4 : ℝ)) ^ P) * Real.exp (-c * ((i : ℝ) ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right (hbound i hi) (Real.exp_pos _).le
        _ ≤ 1 := hlt.le
    rw [Nat.cast_add, Nat.cast_one, ← one_div]
    exact (le_div_iff₀' hpos).mpr hmul
  have hsum_inv : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_le
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => hN₀ (i + N₀) (Nat.le_add_left _ _))
    ((summable_nat_add_iff N₀).mpr hsum_inv)

/-- **Dominated convergence of finite outward local-form sums (`R22` L127–135):**
if `N n → ∞`, each summand `term n i` is uniformly dominated by a summable `maj i` for `i < N n`,
and `term n i → lim_term i` for every fixed `i`, then `Summable lim_term` and
`∑ i ∈ range (N n), term n i → ∑' i : ℕ, lim_term i`. -/
theorem tendsto_range_sum_of_dominated {term : ℕ → ℕ → ℝ} {lim_term maj : ℕ → ℝ} {N : ℕ → ℕ}
    (hN_top : Tendsto N atTop atTop)
    (hmaj_sum : Summable maj)
    (hdom : ∀ᶠ n in atTop, ∀ i < N n, |term n i| ≤ maj i)
    (hpt : ∀ i : ℕ, Tendsto (fun n => term n i) atTop (𝓝 (lim_term i))) :
    Summable lim_term ∧
    Tendsto (fun n => ∑ i ∈ Finset.range (N n), term n i) atTop (𝓝 (∑' i : ℕ, lim_term i)) := by
  have hlim_le : ∀ i : ℕ, |lim_term i| ≤ maj i := fun i => by
    have hev : ∀ᶠ n in atTop, |term n i| ≤ maj i := by
      filter_upwards [hdom, hN_top.eventually (eventually_gt_atTop i)] with n hd hlt
      exact hd i hlt
    exact le_of_tendsto (hpt i).abs hev
  have hlim_sum : Summable lim_term :=
    Summable.of_norm_bounded hmaj_sum fun i => by simpa [Real.norm_eq_abs] using hlim_le i
  refine ⟨hlim_sum, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun M => ∑' i : ℕ, maj (i + M)) atTop (𝓝 0) :=
    tendsto_sum_nat_add maj
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by positivity)
  have hM_tail : ∑' i : ℕ, maj (i + M) < ε / 4 := by
    have h := hM M le_rfl
    have hnn : 0 ≤ ∑' i : ℕ, maj (i + M) := tsum_nonneg fun i => (abs_nonneg (lim_term (i + M))).trans (hlim_le (i + M))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hpref_lim : Tendsto (fun n => ∑ i ∈ Finset.range M, term n i) atTop
      (𝓝 (∑ i ∈ Finset.range M, lim_term i)) :=
    tendsto_finsetSum (Finset.range M) fun i _ => hpt i
  have hev_all : ∀ᶠ n in atTop,
      M ≤ N n ∧ (∀ i < N n, |term n i| ≤ maj i) ∧
      |∑ i ∈ Finset.range M, term n i - ∑ i ∈ Finset.range M, lim_term i| < ε / 4 := by
    filter_upwards [hN_top.eventually (eventually_ge_atTop M), hdom,
      hpref_lim.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with n hMN hd hpr
    exact ⟨hMN, hd, by simpa [Metric.mem_ball, Real.dist_eq] using hpr⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨hMN, hd, hpr⟩ := hN₁ n hn
  have htsum_split : ∑' i : ℕ, lim_term i =
      ∑ i ∈ Finset.range M, lim_term i + ∑' i : ℕ, lim_term (i + M) :=
    (hlim_sum.sum_add_tsum_nat_add M).symm
  have hfin_split : ∑ i ∈ Finset.range (N n), term n i =
      ∑ i ∈ Finset.range M, term n i + ∑ i ∈ Finset.range (N n - M), term n (i + M) := by
    have h1 := Finset.sum_range_add (fun i => term n i) M (N n - M)
    rw [Nat.add_sub_cancel' hMN] at h1
    rw [h1]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have htail_n : |∑ i ∈ Finset.range (N n - M), term n (i + M)| ≤ ∑' i : ℕ, maj (i + M) := by
    have hsum_maj : Summable (fun i => maj (i + M)) := (summable_nat_add_iff M).mpr hmaj_sum
    calc |∑ i ∈ Finset.range (N n - M), term n (i + M)|
        ≤ ∑ i ∈ Finset.range (N n - M), |term n (i + M)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (N n - M), maj (i + M) :=
          Finset.sum_le_sum fun i hi => hd (i + M) (by have := Finset.mem_range.mp hi; omega)
      _ ≤ ∑' i : ℕ, maj (i + M) :=
          hsum_maj.sum_le_tsum (Finset.range (N n - M)) fun i _ => (abs_nonneg _).trans (hlim_le (i + M))
  have htail_lim_bd : |∑' i : ℕ, lim_term (i + M)| ≤ ∑' i : ℕ, maj (i + M) := by
    have hsum_limM : Summable (fun i => lim_term (i + M)) := (summable_nat_add_iff M).mpr hlim_sum
    have hsum_majM : Summable (fun i => maj (i + M)) := (summable_nat_add_iff M).mpr hmaj_sum
    calc |∑' i : ℕ, lim_term (i + M)| ≤ ∑' i : ℕ, |lim_term (i + M)| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_limM.norm
      _ ≤ ∑' i : ℕ, maj (i + M) := hsum_limM.abs.tsum_le_tsum (fun i => hlim_le (i + M)) hsum_majM
  rw [Real.dist_eq, hfin_split, htsum_split]
  have hrew : (∑ i ∈ Finset.range M, term n i + ∑ i ∈ Finset.range (N n - M), term n (i + M)) -
      (∑ i ∈ Finset.range M, lim_term i + ∑' i : ℕ, lim_term (i + M)) =
      (∑ i ∈ Finset.range M, term n i - ∑ i ∈ Finset.range M, lim_term i) +
        (∑ i ∈ Finset.range (N n - M), term n (i + M) - ∑' i : ℕ, lim_term (i + M)) := by ring
  rw [hrew]
  have htri1 := abs_add_le (∑ i ∈ Finset.range M, term n i - ∑ i ∈ Finset.range M, lim_term i)
    (∑ i ∈ Finset.range (N n - M), term n (i + M) - ∑' i : ℕ, lim_term (i + M))
  have htri2 := abs_sub (∑ i ∈ Finset.range (N n - M), term n (i + M)) (∑' i : ℕ, lim_term (i + M))
  linarith

/-! ## 4. Exact Derivative Identities for Normalization, Pushforward & `Ĉ'` (`R22` L127–138) -/

/-- **Normalizer derivative cancellation (`R22` L127):**
for `E_norm s = (α s)⁻¹ • e s` with `α t ≠ 0`, the derivative of `(α s)⁻¹` contributes zero to
`det2 (E_norm t) (deriv E_norm t)`:
`det2 (E_norm t) (deriv E_norm t) = (α t)⁻¹ ^ 2 * det2 (e t) (deriv e t)`. -/
lemma det2_normalizer_deriv {e : ℝ → ℝ × ℝ} {α : ℝ → ℝ} {e' : ℝ × ℝ} {α' t : ℝ}
    (he : HasDerivAt e e' t) (hα : HasDerivAt α α' t) (hα0 : α t ≠ 0) :
    HasDerivAt (fun s => (α s)⁻¹ • e s)
      ((-(α' / (α t) ^ 2)) • e t + (α t)⁻¹ • e') t ∧
    det2 ((α t)⁻¹ • e t) ((-(α' / (α t) ^ 2)) • e t + (α t)⁻¹ • e') =
      (α t)⁻¹ ^ 2 * det2 (e t) e' := by
  have hinv : HasDerivAt (fun s => (α s)⁻¹) (-(α' / (α t) ^ 2)) t := by
    rw [← neg_div]; exact hα.inv hα0
  have hsm : HasDerivAt (fun s => (α s)⁻¹ • e s) ((-(α' / (α t) ^ 2)) • e t + (α t)⁻¹ • e') t := by
    rw [add_comm]; exact hinv.smul he
  refine ⟨hsm, ?_⟩
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring

/-- **Pushforward derivative step (`R22` L136):**
if `M s` has `det (M s) = 1` with `HasDerivAt M M' t` and `HasDerivAt E E' t`, then
`det2 (matApp (M t) (E t)) (deriv (fun s => matApp (M s) (E s)) t) = det2 (E t) E' + det2 (matApp (M t) (E t)) (matApp M' (E t))`. -/
lemma det2_pushforward_deriv_step {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {M' : Matrix (Fin 2) (Fin 2) ℝ}
    {E : ℝ → ℝ × ℝ} {E' : ℝ × ℝ} {t : ℝ}
    (hdet : (M t).det = 1)
    (hM : ∀ a b : Fin 2, HasDerivAt (fun s => M s a b) (M' a b) t)
    (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s => matApp (M s) (E s)) (matApp M' (E t) + matApp (M t) E') t ∧
    det2 (matApp (M t) (E t)) (matApp M' (E t) + matApp (M t) E') =
      det2 (E t) E' + det2 (matApp (M t) (E t)) (matApp M' (E t)) := by
  have hE1 : HasDerivAt (fun s => (E s).1) E'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hE
  have hE2 : HasDerivAt (fun s => (E s).2) E'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hE
  have h1 : HasDerivAt (fun s => (matApp (M s) (E s)).1)
      ((M' 0 0 * (E t).1 + M' 0 1 * (E t).2) + (M t 0 0 * E'.1 + M t 0 1 * E'.2)) t := by
    have h := ((hM 0 0).mul hE1).add ((hM 0 1).mul hE2)
    have hfun : (fun s => (matApp (M s) (E s)).1) =
        (fun s => M s 0 0) * (fun s => (E s).1) + (fun s => M s 0 1) * (fun s => (E s).2) := by
      ext s; simp [matApp]
    rw [hfun]
    convert h using 1; ring
  have h2 : HasDerivAt (fun s => (matApp (M s) (E s)).2)
      ((M' 1 0 * (E t).1 + M' 1 1 * (E t).2) + (M t 1 0 * E'.1 + M t 1 1 * E'.2)) t := by
    have h := ((hM 1 0).mul hE1).add ((hM 1 1).mul hE2)
    have hfun : (fun s => (matApp (M s) (E s)).2) =
        (fun s => M s 1 0) * (fun s => (E s).1) + (fun s => M s 1 1) * (fun s => (E s).2) := by
      ext s; simp [matApp]
    rw [hfun]
    convert h using 1; ring
  refine ⟨h1.prodMk h2, ?_⟩
  have hadd : det2 (matApp (M t) (E t)) (matApp M' (E t) + matApp (M t) E') =
      det2 (matApp (M t) (E t)) (matApp M' (E t)) + det2 (matApp (M t) (E t)) (matApp (M t) E') := by
    unfold det2; simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [hadd, det2_matApp_eq, hdet, one_mul, add_comm]

/-- **Coefficient derivative formula (`R22` L138):**
if `E s = D s + c s • V s` with `det2 (D t) (V t) = 1` and differentiable `(D, V, c)` at `t`, then
`c' = det2 (E t) E' - det2 (E t) (D' + c t • V')`. -/
lemma coeff_deriv_eq_det2_sub {D V : ℝ → ℝ × ℝ} {c : ℝ → ℝ}
    {D' V' : ℝ × ℝ} {c' t : ℝ}
    (hdet : det2 (D t) (V t) = 1)
    (hD : HasDerivAt D D' t) (hV : HasDerivAt V V' t) (hc : HasDerivAt c c' t) :
    let E : ℝ → ℝ × ℝ := fun s => D s + c s • V s
    HasDerivAt E (D' + c' • V t + c t • V') t ∧
    c' = det2 (E t) (D' + c' • V t + c t • V') - det2 (E t) (D' + c t • V') := by
  intro E
  have hE : HasDerivAt E (D' + c' • V t + c t • V') t := by
    have h := hD.add (hc.smul hV)
    convert h using 1; ext <;> simp <;> ring
  refine ⟨hE, ?_⟩
  have h1 : det2 (E t) (D' + c' • V t + c t • V') - det2 (E t) (D' + c t • V') =
      c' * det2 (D t) (V t) := by
    dsimp only [E]; unfold det2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h1, hdet, mul_one]

end

end SmallParameterStandardMap.R22.Step4b
