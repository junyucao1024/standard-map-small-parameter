module

public import SmallParameterStandardMap.Convergence.R27.Step6b1b_OrbitUniqueness
public import SmallParameterStandardMap.Convergence.R27.Step6b2_CompactContinuityAndAlpha

@[expose] public section

/-!
# R27 Step 6b3 (`R26` Deterministic Magnification Subsequence Limit)

Implements the deterministic core of `R26` comparison `(1)` (`R26` L98–172):
1. `MagOrbitBounds`: bundles uniform bin/frame bounds `(L, C)` for a regular crossing `X` at
   scale `δ > 0` with magnified section date `-n` (`X_sec = (X.heightShift (log δ)).shiftDate (-n)`).
2. `MagOrbitBounds.delta_le`: proves `δ ≤ C² L^{-0.999 n}`.
3. `MagOrbitBounds.bwd_orbit_approx`: builds the consistent lifted backward orbit `z'` and linear
   solutions `(P, H)` from `D_init`, applies `linear_backward_decay_le` + `backward_downward_induction`
   to get `(6)` on `J₀ ≤ j ≤ n` AND the 5-line section-date bound `n < n' + J₀`.
4. `deterministic_magnification_subseq_limit`: given a sequence `(δ_k, X_k, X'_k, V_k, κ_k, u_k, v_k)`
   satisfying uniform bin bounds, `(2)` Taylor errors → 0, `n_k → ∞`, and convergent section
   representatives `(X_sec_k, X'_sec_k) → (X_bar, X'_bar)` (regular & `isLastGeOneAt`) and
   `τ_k = v_k + borelAlpha γ X_k.encode V_k κ_k * u_k → τ_*`, proves
   `X'_bar = borelRecenter X_bar τ_*` (hence `X'_bar.encode = borelRecenterCode γ X_bar.encode τ_*`).
   This single theorem covers BOTH the row side `(V_k, κ_k)` and the column side (`V_k = X_k.Y, κ_k = 0`).
-/

namespace SmallParameterStandardMap.R27.Step6

open Filter Set Metric Topology Finset
open scoped BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. Uniform magnification orbit bounds & backward approximation -/

/-- Uniform bin/frame bounds `(L, C)` at scale `δ > 0` and magnified section date `-n`
for a crossing `X` (`R26` L110–125). -/
structure MagOrbitBounds {γ : ℝ} (X : LabeledCrossing γ) (δ L C : ℝ) (n : ℕ) where
  hδ : 0 < δ
  hL : 1 < L
  hC : 1 ≤ C
  X_sec : LabeledCrossing γ
  hX_sec : X_sec = (X.heightShift (Real.log δ)).shiftDate (-(n : ℤ))
  hsec_at : isLastGeOneAt γ X_sec.encode 0
  hA_bd : |X.label.scale| ≤ C
  hd₀_lo : 1 / C ≤ |X.label.multiplier|
  hd₀_hi : |X.label.multiplier| ≤ C
  hY0_lo : 1 / C ≤ norm2 X.Y
  hE_bwd : ∀ r : ℕ, norm2 ((X.shiftDate (-(r : ℤ))).E) ≤ C * L ^ (-(999 / 1000 : ℝ) * (r : ℝ))
  hE_sec_fwd : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter X_sec.label.scale X_sec.label.schedule
    X_sec.point.1.val j (canonicalRadianLift X_sec.point.2)) (X_sec.label.multiplier • X_sec.E)) ≤
    C * L ^ ((1002 / 1000 : ℝ) * (j : ℝ))
  hY_sec_fwd : ∀ j : ℕ, norm2 (matApp (scheduleLiftDerivIter X_sec.label.scale X_sec.label.schedule
    X_sec.point.1.val j (canonicalRadianLift X_sec.point.2)) X_sec.Y) ≤
    C * L ^ (-(999 / 1000 : ℝ) * (j : ℝ))

lemma MagOrbitBounds.label_eq {γ : ℝ} {X : LabeledCrossing γ} {δ L C : ℝ} {n : ℕ}
    (B : MagOrbitBounds X δ L C n) : B.X_sec.label = X.label := by
  rw [B.hX_sec, shiftDate_label]; rfl

lemma MagOrbitBounds.shiftDate_X_sec_eq_heightShift {γ : ℝ} {X : LabeledCrossing γ} {δ L C : ℝ} {n : ℕ}
    (B : MagOrbitBounds X δ L C n) :
    B.X_sec.shiftDate (n : ℤ) = X.heightShift (Real.log δ) := by
  rw [B.hX_sec, shiftDate_add, show -(n : ℤ) + (n : ℤ) = 0 by ring, shiftDate_zero]

lemma MagOrbitBounds.X_sec_shift_nat_point_and_Y {γ : ℝ} {X : LabeledCrossing γ} {δ L C : ℝ} {n : ℕ}
    (B : MagOrbitBounds X δ L C n) (j : ℕ) :
    let A := B.X_sec.label.scale
    let d := B.X_sec.label.schedule
    let i_sec := B.X_sec.point.1
    let z_sec := canonicalRadianLift B.X_sec.point.2
    (B.X_sec.shiftDate (j : ℤ)).point.1.val = (i_sec.val + j) % d.period ∧
    (B.X_sec.shiftDate (j : ℤ)).point.2 = radianLiftProj (scheduleLiftIter A d i_sec.val j z_sec) ∧
    (B.X_sec.shiftDate (j : ℤ)).E = matApp (scheduleLiftDerivIter A d i_sec.val j z_sec) B.X_sec.E ∧
    (B.X_sec.shiftDate (j : ℤ)).Y = matApp (scheduleLiftDerivIter A d i_sec.val j z_sec) B.X_sec.Y := by
  intro A d i_sec z_sec
  have h1 := shiftDate_point_and_Y_encode B.X_sec (j : ℤ)
  have hcoc := cocycleProdGen_eq_scheduleLiftDerivIter A d i_sec z_sec j
  have hpt_eq : (i_sec, radianLiftProj z_sec) = B.X_sec.point :=
    Prod.ext rfl (radianLiftProj_canonicalRadianLift _)
  have hmap := scheduleMap_iterate_lift A d i_sec z_sec j
  rw [hpt_eq] at hcoc hmap
  have hpt2 : (B.X_sec.shiftDate (j : ℤ)).point.1.val = ((scheduleMap A d)^[j] B.X_sec.point).1.val ∧
      (B.X_sec.shiftDate (j : ℤ)).point.2 = ((scheduleMap A d)^[j] B.X_sec.point).2 := by
    exact ⟨h1.1, h1.2.1⟩
  refine ⟨by rw [hpt2.1, hmap], by rw [hpt2.2, hmap], ?_, ?_⟩
  · have h2 := h1.2.2.1
    change (B.X_sec.shiftDate (j : ℤ)).E = matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) B.X_sec.point j) B.X_sec.E at h2
    rw [h2, hcoc]
  · have h2 := h1.2.2.2
    change (B.X_sec.shiftDate (j : ℤ)).Y = matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) B.X_sec.point j) B.X_sec.Y at h2
    rw [h2, hcoc]

/-- `δ ≤ C² L^{-0.999 n}` (`R26` L123–125). -/
lemma MagOrbitBounds.delta_le {γ : ℝ} {X : LabeledCrossing γ} {δ L C : ℝ} {n : ℕ}
    (B : MagOrbitBounds X δ L C n) :
    δ ≤ C ^ 2 * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) := by
  have hY_n : (B.X_sec.shiftDate (n : ℤ)).Y = δ • X.Y := by
    rw [B.shiftDate_X_sec_eq_heightShift]
    simp [LabeledCrossing.heightShift, Real.exp_log B.hδ]
  have hY_n' := (B.X_sec_shift_nat_point_and_Y n).2.2.2
  rw [hY_n] at hY_n'
  have hbd := B.hY_sec_fwd n
  rw [← hY_n', norm2_smul, abs_of_pos B.hδ] at hbd
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one B.hC
  have h1 : δ * (1 / C) ≤ C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left B.hY0_lo B.hδ.le).trans hbd
  have h2 := mul_le_mul_of_nonneg_left h1 hCpos.le
  calc δ = C * (δ * (1 / C)) := by field_simp [hCpos.ne']
    _ ≤ C * (C * L ^ (-(999 / 1000 : ℝ) * (n : ℝ))) := h2
    _ = C ^ 2 * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) := by ring

/-- Helper: backward-recursing lifted orbit `z'` and velocities `H_star` from date `n` down to `0`. -/
noncomputable def bwdLiftOrbit (A' : ℝ) (d : SineSchedule) (i₀ : ℤ) (z'_n : ℝ × ℝ) (n : ℕ) :
    ℕ → ℝ × ℝ := fun j =>
  Nat.rec (motive := fun _ => ℝ × ℝ) z'_n
    (fun r prev => scheduleLiftInv A' d (i₀ + ((n - 1 - r : ℕ) : ℤ)) prev) (n - j)

lemma bwdLiftOrbit_self (A' : ℝ) (d : SineSchedule) (i₀ : ℤ) (z'_n : ℝ × ℝ) (n : ℕ) :
    bwdLiftOrbit A' d i₀ z'_n n n = z'_n := by
  simp [bwdLiftOrbit]

lemma bwdLiftOrbit_step (A' : ℝ) (d : SineSchedule) (i₀ : ℤ) (z'_n : ℝ × ℝ) (n : ℕ)
    {k : ℕ} (hk : k < n) :
    bwdLiftOrbit A' d i₀ z'_n n k =
      scheduleLiftInv A' d (i₀ + (k : ℤ)) (bwdLiftOrbit A' d i₀ z'_n n (k + 1)) := by
  unfold bwdLiftOrbit
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hidx : n - 1 - (n - (k + 1)) = k := by omega
  rw [hsub]
  dsimp only
  rw [hidx]

lemma bwdLiftOrbit_fwd (A' : ℝ) (d : SineSchedule) (i₀ : ℤ) (z'_n : ℝ × ℝ) (n : ℕ) :
    ∀ j ≤ n, bwdLiftOrbit A' d i₀ z'_n n j =
      scheduleLiftIter A' d i₀ j (bwdLiftOrbit A' d i₀ z'_n n 0) := by
  intro j hj; induction j with
  | zero => rfl
  | succ k ih =>
      have hk : k < n := by omega
      have hstep := bwdLiftOrbit_step A' d i₀ z'_n n hk
      have h1 := congrArg (scheduleLift A' d (i₀ + (k : ℤ))) hstep
      rw [scheduleLift_scheduleLiftInv] at h1
      rw [← h1, ih (by omega)]; rfl

/-- Backward linear forced solution `P` and unforced solution `H` from date `n` down to `0`. -/
noncomputable def bwdLinearForced (A ΔA : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z : ℕ → ℝ × ℝ) (P_n : ℝ × ℝ) (n : ℕ) : ℕ → ℝ × ℝ := fun j =>
  Nat.rec (motive := fun _ => ℝ × ℝ) P_n
    (fun r prev =>
      let l := n - 1 - r
      matApp (scheduleLiftInvDeriv A d (i₀ + (l : ℤ)) (z (l + 1)))
        (prev - ΔA • (d.entry (i₀ + (l : ℤ)).natAbs * Real.sin (z l).1, (0 : ℝ))))
    (n - j)

lemma bwdLinearForced_self (A ΔA : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z : ℕ → ℝ × ℝ) (P_n : ℝ × ℝ) (n : ℕ) :
    bwdLinearForced A ΔA d i₀ z P_n n n = P_n := by
  simp [bwdLinearForced]

lemma bwdLinearForced_fwd {A ΔA : ℝ} {d : SineSchedule} {i₀ : ℤ} {n : ℕ}
    {z : ℕ → ℝ × ℝ} (hz : ∀ k < n, z (k + 1) = scheduleLift A d (i₀ + (k : ℤ)) (z k))
    (P_n : ℝ × ℝ) {k : ℕ} (hk : k < n) :
    bwdLinearForced A ΔA d i₀ z P_n n (k + 1) =
      matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k)) (bwdLinearForced A ΔA d i₀ z P_n n k) +
        ΔA • (d.entry (i₀ + (k : ℤ)).natAbs * Real.sin (z k).1, (0 : ℝ)) := by
  have hstep : bwdLinearForced A ΔA d i₀ z P_n n k =
      matApp (scheduleLiftInvDeriv A d (i₀ + (k : ℤ)) (z (k + 1)))
        (bwdLinearForced A ΔA d i₀ z P_n n (k + 1) -
          ΔA • (d.entry (i₀ + (k : ℤ)).natAbs * Real.sin (z k).1, (0 : ℝ))) := by
    unfold bwdLinearForced
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hidx : n - 1 - (n - (k + 1)) = k := by omega
    rw [hsub]; dsimp only; rw [hidx]
  have hmul : scheduleLiftDeriv A d (i₀ + (k : ℤ)) (z k) *
      scheduleLiftInvDeriv A d (i₀ + (k : ℤ)) (scheduleLift A d (i₀ + (k : ℤ)) (z k)) = 1 := by
    have h1 := scheduleLiftDeriv_mul_invDeriv A d (i₀ + (k : ℤ)) (scheduleLift A d (i₀ + (k : ℤ)) (z k))
    rwa [scheduleLiftInv_scheduleLift] at h1
  rw [hstep, ← matApp_mul_eq, hz k hk, hmul, matApp_one_eq, sub_add_cancel]

/-- Backward-transported velocity `H_star j = δ • (X'.shiftDate (-(n - j : ℤ))).Y` satisfies
the exact inverse-derivative transport along `bwdLiftOrbit` when `X'` shares schedule and phase. -/
lemma bwdLiftOrbit_proj_and_vel {γ : ℝ} {X' : LabeledCrossing γ} {δ : ℝ} {i₀ : ℤ}
    {z'_n : ℝ × ℝ} {n : ℕ}
    (hphase_n : (i₀ + (n : ℤ)).natAbs % X'.label.schedule.period = X'.point.1.val)
    (hz'_n : radianLiftProj z'_n = X'.point.2) :
    let z' := bwdLiftOrbit X'.label.scale X'.label.schedule i₀ z'_n n
    let H_star : ℕ → ℝ × ℝ := fun j => δ • (X'.shiftDate (-((n - j : ℕ) : ℤ))).Y
    (∀ j ≤ n, radianLiftProj (z' j) = (X'.shiftDate (-((n - j : ℕ) : ℤ))).point.2) ∧
    (∀ k < n, H_star k = matApp (scheduleLiftInvDeriv X'.label.scale X'.label.schedule
      (i₀ + (k : ℤ)) (z' (k + 1))) (H_star (k + 1))) := by
  intro z' H_star
  let A' := X'.label.scale
  let d := X'.label.schedule
  have hentry_eq : ∀ r < n, d.entry (i₀ + ((n - 1 - r : ℕ) : ℤ)).natAbs =
      d.entry ((X'.shiftDate (-((r + 1 : ℕ) : ℤ))).point.1.val) := fun r hr => by
    have hpt1 : (X'.shiftDate (-((r + 1 : ℕ) : ℤ))).point.1.val % d.period =
        (i₀ + ((n - 1 - r : ℕ) : ℤ)).natAbs % d.period := by
      -- For `constant` (`period = 1`), both sides are `0`; for `alternating` (`period = 2`), parity matches!
      cases hd : d with
      | constant => simp [SineSchedule.period, Nat.mod_one]
      | alternating γ' =>
          have hp : ∀ m : ℕ, (X'.shiftDate (-(m : ℤ))).point.1.val % 2 = (X'.point.1.val + m) % 2 := by
            intro m; induction m with
            | zero => simp [shiftDate_zero]
            | succ t ih =>
                have hst : X'.shiftDate (-((t + 1 : ℕ) : ℤ)) = (X'.shiftDate (-(t : ℤ))).stepBwd := by
                  rw [show -((t + 1 : ℕ) : ℤ) = -(t : ℤ) - 1 by push_cast; ring, shiftDate_pred]
                rw [hst]
                have hstep1 : ∀ (W : LabeledCrossing γ) (hl : W.label.schedule = .alternating γ'),
                    W.stepBwd.point.1.val % 2 = (W.point.1.val + 1) % 2 := by
                  intro W hl
                  have hsf : W.stepBwd.stepFwd = W := stepFwd_stepBwd W
                  have h1 : W.stepBwd.stepFwd.point.1.val = (W.stepBwd.point.1.val + 1) % 2 := by
                    cases hW : W.stepBwd with | mk l p E Y br =>
                    have hl' : l.schedule = .alternating γ' := by
                      have hlab : W.stepBwd.label = W.label := rfl
                      rw [hW] at hlab; dsimp only at hlab; rw [hlab]; exact hl
                    cases l with | mk sched vs sc sp mul mnz =>
                    dsimp only at hl' ⊢; subst hl'
                    simp [LabeledCrossing.stepFwd, scheduleMap, SineSchedule.period]
                  rw [hsf] at h1; omega
                rw [hstep1 _ (by rw [shiftDate_label]; exact hd)]
                omega
          have hd' : X'.label.schedule = .alternating γ' := hd
          simp only [SineSchedule.period]
          rw [hp (r + 1), ← hphase_n, hd']
          simp only [SineSchedule.period]
          omega
    cases hd : d with
    | constant => rfl
    | alternating γ' =>
        simp only [SineSchedule.entry]
        rw [hd] at hpt1; simp only [SineSchedule.period] at hpt1
        rw [hpt1]
  -- Prove projection inductively from `r = n - j = 0` upwards
  have hproj_r : ∀ r ≤ n, radianLiftProj (z' (n - r)) = (X'.shiftDate (-(r : ℤ))).point.2 := by
    intro r hr; induction r with
    | zero => simpa [z', bwdLiftOrbit_self, shiftDate_zero] using hz'_n
    | succ r ih =>
        have hlt : n - (r + 1) < n := by omega
        have hstep := bwdLiftOrbit_step A' d i₀ z'_n n hlt
        have hsucc : n - (r + 1) + 1 = n - r := by omega
        rw [hsucc] at hstep
        have hX_step : X'.shiftDate (-((r + 1 : ℕ) : ℤ)) = (X'.shiftDate (-(r : ℤ))).stepBwd := by
          rw [show -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 by push_cast; ring, shiftDate_pred]
        rw [hX_step]
        have hprev := ih (by omega)
        have hent : d.entry (i₀ + ((n - (r + 1) : ℕ) : ℤ)).natAbs =
            d.entry (X'.shiftDate (-((r + 1 : ℕ) : ℤ))).point.1.val := by
          have := hentry_eq r (by omega)
          have h1 : n - 1 - r = n - (r + 1) := by omega
          rwa [h1] at this
        have hW_step : ∀ (W : LabeledCrossing γ) (hlab : W.label = X'.label)
            (hp : radianLiftProj (z' (n - r)) = W.point.2)
            (hen : d.entry (i₀ + ((n - (r + 1) : ℕ) : ℤ)).natAbs = d.entry W.stepBwd.point.1.val),
            radianLiftProj (scheduleLiftInv A' d (i₀ + ((n - (r + 1) : ℕ) : ℤ)) (z' (n - r))) = W.stepBwd.point.2 := by
          intro W hlab hp hen
          cases W with | mk l p E Y br =>
          dsimp only at hlab hp hen ⊢
          subst hlab
          set u := scheduleLiftInv A' d (i₀ + ((n - (r + 1) : ℕ) : ℤ)) (z' (n - r))
          set q := scheduleInvMap A' d p
          have hfwd : scheduleMap A' d (q.1, radianLiftProj u) = p := by
            have h1 : (scheduleMap A' d q).1 = p.1 := congrArg Prod.fst (scheduleMap_scheduleInvMap A' d p)
            have h2 : (scheduleMap A' d (q.1, radianLiftProj u)).1 = (scheduleMap A' d q).1 := rfl
            have h3 : (scheduleMap A' d (q.1, radianLiftProj u)).2 = radianLiftProj (z' (n - r)) := by
              have hlift : scheduleLift A' d (i₀ + ((n - (r + 1) : ℕ) : ℤ)) u = z' (n - r) :=
                scheduleLift_scheduleLiftInv _ _ _ _
              have hsin : sineRad (u.1 : RadianCircle) = Real.sin u.1 := Real.sin_periodic.lift_coe _
              have hen' : d.entry (i₀ + ((n - (r + 1) : ℕ) : ℤ)).natAbs = d.entry q.1.val := hen
              rw [← hlift]
              unfold scheduleMap scheduleLift radianLiftProj
              dsimp only
              rw [hsin, ← hen']
              ext
              · simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, two_mul]; abel
              · rfl
            exact Prod.ext (h2.trans h1) (h3.trans hp)
          have hinv := congrArg (scheduleInvMap A' d) hfwd
          rw [scheduleInvMap_scheduleMap] at hinv
          exact congrArg Prod.snd hinv
        dsimp only [z']; rw [hstep]
        exact hW_step (X'.shiftDate (-(r : ℤ))) (shiftDate_label X' _) hprev (by rwa [← hX_step])
  refine ⟨fun j hj => by simpa [Nat.sub_sub_self hj] using hproj_r (n - j) (Nat.sub_le n j), fun k hk => ?_⟩
  let r := n - 1 - k
  have hr1 : n - k = r + 1 := by omega
  have hr0 : n - (k + 1) = r := by omega
  have hX_step : X'.shiftDate (-((n - k : ℕ) : ℤ)) = (X'.shiftDate (-((n - (k + 1) : ℕ) : ℤ))).stepBwd := by
    rw [hr1, hr0, show -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 by push_cast; ring, shiftDate_pred]
  dsimp only [H_star]
  rw [hX_step]
  have hproj_k : radianLiftProj (z' k) = (X'.shiftDate (-((n - (k + 1) : ℕ) : ℤ))).stepBwd.point.2 := by
    rw [← hX_step]
    simpa [Nat.sub_sub_self (show k ≤ n by omega)] using hproj_r (n - k) (Nat.sub_le n _)
  have hent : d.entry (i₀ + (k : ℤ)).natAbs =
      d.entry (X'.shiftDate (-((n - (k + 1) : ℕ) : ℤ))).stepBwd.point.1.val := by
    have h1 := hentry_eq r (by omega)
    have h2 : n - 1 - r = k := by omega
    rw [h2, ← hr1, hX_step] at h1
    exact h1
  have hzk_step : z' k = scheduleLiftInv A' d (i₀ + (k : ℤ)) (z' (k + 1)) :=
    bwdLiftOrbit_step A' d i₀ z'_n n hk
  have hW_vel : ∀ (W : LabeledCrossing γ) (hlab : W.label = X'.label)
      (hpk : radianLiftProj (z' k) = W.stepBwd.point.2)
      (hen : d.entry (i₀ + (k : ℤ)).natAbs = d.entry W.stepBwd.point.1.val),
      δ • W.stepBwd.Y = matApp (scheduleLiftInvDeriv A' d (i₀ + (k : ℤ)) (z' (k + 1))) (δ • W.Y) := by
    intro W hlab hpk hen
    cases W with | mk l p E Y br =>
    dsimp only at hlab hpk hen ⊢
    subst hlab
    change δ • matApp (scheduleInvDerivMat A' d p) Y =
      matApp (scheduleLiftInvDeriv A' d (i₀ + (k : ℤ)) (z' (k + 1))) (δ • Y)
    have hsmul : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), δ • matApp M v = matApp M (δ • v) :=
      fun M v => by ext <;> simp [matApp] <;> ring
    rw [hsmul]
    congr 1
    have hD_eq : scheduleDerivMat A' d (scheduleInvMap A' d p) =
        scheduleLiftDeriv A' d (i₀ + (k : ℤ)) (z' k) := by
      have hp1 : ((z' k).1 : RadianCircle) = (scheduleInvMap A' d p).2.1 := congrArg Prod.fst hpk
      have hen' : d.entry (i₀ + (k : ℤ)).natAbs = d.entry (scheduleInvMap A' d p).1.val := hen
      unfold scheduleDerivMat scheduleLiftDeriv
      rw [← hp1, ← hen']
      simp only [cosRad, Real.cos_periodic.lift_coe]
    have hmul : scheduleDerivMat A' d (scheduleInvMap A' d p) *
        scheduleLiftInvDeriv A' d (i₀ + (k : ℤ)) (z' (k + 1)) = 1 := by
      rw [hD_eq, hzk_step, scheduleLiftDeriv_mul_invDeriv]
    unfold scheduleInvDerivMat
    exact Matrix.inv_eq_right_inv hmul
  exact hW_vel (X'.shiftDate (-((n - (k + 1) : ℕ) : ℤ))) (shiftDate_label X' _) hproj_k hent

/-- **Backward Approximation & Section-Date Bound (`R26` L131–164):**
Given `B : MagOrbitBounds X δ L C n`, a perturbed crossing `X'` with the same schedule & phase
and `O(δ)` initial position/scale difference and bounded velocity, constructs the lifted backward
orbit `z'` and linear solutions `(P, H)` satisfying `(6)` on `J₀ ≤ j ≤ n`, AND proves `n < n' + J₀`
whenever `X'` has `MagOrbitBounds` at section date `-n'`. -/
theorem MagOrbitBounds.bwd_orbit_approx {γ : ℝ} {X X' : LabeledCrossing γ} {δ L C B₀ B_det : ℝ}
    {n : ℕ} (B : MagOrbitBounds X δ L C n)
    (hB₀ : 0 ≤ B₀) (hBdet : 0 ≤ B_det)
    (hsched : X'.label.schedule = X.label.schedule)
    (hphase : X'.point.1.val = X.point.1.val)
    {D_init : ℝ × ℝ}
    (hD_proj : radianLiftProj (scheduleLiftIter B.X_sec.label.scale B.X_sec.label.schedule
      B.X_sec.point.1.val n (canonicalRadianLift B.X_sec.point.2) + D_init) = X'.point.2)
    (hD_bd : norm2 D_init ≤ B₀ * δ) (hΔA_bd : |X'.label.scale - X.label.scale| ≤ B₀ * δ)
    (hY'_bd : norm2 X'.Y ≤ B₀)
    (hEP_n : |det2 (X.label.multiplier • X.E) D_init| ≤ B_det * δ)
    (hEH_n : |det2 (X.label.multiplier • X.E) X'.Y| ≤ B_det) :
    let A := B.X_sec.label.scale
    let A' := X'.label.scale
    let d := B.X_sec.label.schedule
    let i_sec : ℤ := B.X_sec.point.1.val
    let z : ℕ → ℝ × ℝ := fun j => scheduleLiftIter A d i_sec j (canonicalRadianLift B.X_sec.point.2)
    let z' : ℕ → ℝ × ℝ := bwdLiftOrbit A' d i_sec (z n + D_init) n
    let P : ℕ → ℝ × ℝ := bwdLinearForced A (A' - A) d i_sec z D_init n
    let H : ℕ → ℝ × ℝ := bwdLinearForced A 0 d i_sec z (δ • X'.Y) n
    let H_star : ℕ → ℝ × ℝ := fun j => δ • (X'.shiftDate (-((n - j : ℕ) : ℤ))).Y
    let D_d := scheduleEntryBound d
    let B_det_tot : ℝ := B_det + B₀ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))
    let C_lin : ℝ := 2 * C ^ 2 * B_det_tot + C ^ 6 * B₀ * (2 * C ^ 2 + D_d / (1 - L ^ (-(999 / 1000 : ℝ))))
    let C₁ : ℝ := 2 * C_lin + 1
    let C_Δ : ℝ := B₀ * C ^ 2
    let C_quad : ℝ := 4 * C ^ 4 * D_d * (C + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))
    ∀ J₀ : ℕ, C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(847 / 1000 : ℝ) * (J₀ : ℝ)) ≤ C₁ / 2 →
      (∀ j, J₀ ≤ j → j ≤ n →
        norm2 (z' j - z j) + norm2 (H_star j) ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (j : ℝ)) ∧
        norm2 ((z' j - z j) - P j) + norm2 (H_star j - H j) ≤
          C_quad * (C₁ + C_Δ) ^ 2 * L ^ (-(1697 / 1000 : ℝ) * (j : ℝ))) ∧
      (C₁ * L ^ (-(85 / 100 : ℝ) * (J₀ : ℝ)) < 1 →
        ∀ {L' C' : ℝ} {n' : ℕ}, MagOrbitBounds X' δ L' C' n' → n < n' + J₀) := by
  intro A A' d i_sec z z' P H H_star D_d B_det_tot C_lin C₁ C_Δ C_quad J₀ hJ₀
  have hLpos : 0 < L := zero_lt_one.trans B.hL
  have hδpos : 0 < δ := B.hδ
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one B.hC
  have hC2_ge : 1 ≤ C ^ 2 := by nlinarith [B.hC]
  have hC_le_C2 : C ≤ C ^ 2 := by nlinarith [B.hC]
  have h1m999 : 0 < 1 - L ^ (-(999 / 1000 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg B.hL (by norm_num))
  have h1m698 : 0 < 1 - L ^ (-(698 / 1000 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg B.hL (by norm_num))
  have hDd_nn : 0 ≤ D_d := scheduleEntryBound_nonneg d
  have hlab : B.X_sec.label = X.label := B.label_eq
  have hA_eq : A = X.label.scale := congrArg RigidityLabel.scale hlab
  have hd_eq : d = X.label.schedule := congrArg RigidityLabel.schedule hlab
  have hd₀_eq : B.X_sec.label.multiplier = X.label.multiplier := congrArg RigidityLabel.multiplier hlab
  let E_hat : ℕ → ℝ × ℝ := fun j =>
    matApp (scheduleLiftDerivIter A d i_sec j (canonicalRadianLift B.X_sec.point.2))
      (B.X_sec.label.multiplier • B.X_sec.E)
  let Y_hat : ℕ → ℝ × ℝ := fun j =>
    matApp (scheduleLiftDerivIter A d i_sec j (canonicalRadianLift B.X_sec.point.2)) B.X_sec.Y
  have hz_step : ∀ k < n, z (k + 1) = scheduleLift A d (i_sec + (k : ℤ)) (z k) := fun _ _ => rfl
  have hE_tr : ∀ k < n, E_hat (k + 1) = matApp (scheduleLiftDeriv A d (i_sec + (k : ℤ)) (z k)) (E_hat k) :=
    fun k _ => by dsimp only [E_hat, scheduleLiftDerivIter, z]; rw [matApp_mul_eq]
  have hY_tr : ∀ k < n, Y_hat (k + 1) = matApp (scheduleLiftDeriv A d (i_sec + (k : ℤ)) (z k)) (Y_hat k) :=
    fun k _ => by dsimp only [Y_hat, scheduleLiftDerivIter, z]; rw [matApp_mul_eq]
  have hdet0 : det2 (E_hat 0) (Y_hat 0) = 1 := by
    have h1 := B.X_sec.bracket_one
    dsimp only [E_hat, Y_hat, scheduleLiftDerivIter]; rw [matApp_one_eq, matApp_one_eq]
    unfold det2 at h1 ⊢; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  -- Identify `E_hat m = δ⁻¹ • (d₀ • (X.shiftDate (-(n - m))).E)`
  have hE_hat_eq : ∀ m ≤ n, E_hat m = (δ⁻¹ * X.label.multiplier) • (X.shiftDate (-((n - m : ℕ) : ℤ))).E := fun m hm => by
    have h1 := (B.X_sec_shift_nat_point_and_Y m).2.2.1
    have hms : E_hat m = B.X_sec.label.multiplier • (B.X_sec.shiftDate (m : ℤ)).E := by
      dsimp only [E_hat]; rw [h1]; ext <;> simp [matApp] <;> ring
    rw [hms, hd₀_eq, B.hX_sec, shiftDate_add]
    have hsub : -(n : ℤ) + (m : ℤ) = -((n - m : ℕ) : ℤ) := by omega
    rw [hsub, heightShift_shiftDate]
    simp only [LabeledCrossing.heightShift, Real.exp_neg, Real.exp_log B.hδ, smul_smul, mul_comm]
  have hE_hat_n : E_hat n = δ⁻¹ • (X.label.multiplier • X.E) := by
    have := hE_hat_eq n le_rfl; simpa [shiftDate_zero, smul_smul] using this
  -- Bound `|det2 (E_hat j) (P j)|` and `|det2 (E_hat j) (H j)|` by `B_det_tot` using `(4)`
  have hP_tr : ∀ k < n, P (k + 1) = matApp (scheduleLiftDeriv A d (i_sec + (k : ℤ)) (z k)) (P k) +
      (A' - A) • (d.entry (i_sec + (k : ℤ)).natAbs * Real.sin (z k).1, (0 : ℝ)) :=
    fun k hk => bwdLinearForced_fwd hz_step D_init hk
  have hH_tr : ∀ k < n, H (k + 1) = matApp (scheduleLiftDeriv A d (i_sec + (k : ℤ)) (z k)) (H k) :=
    fun k hk => by simpa using bwdLinearForced_fwd (ΔA := 0) hz_step (δ • X'.Y) hk
  have hEP_bd : ∀ j ≤ n, |det2 (E_hat j) (P j)| ≤ B_det_tot := fun j hj => by
    have h4 := det2_backward_linear_eq hE_tr hP_tr j hj
    dsimp only [P] at h4
    rw [bwdLinearForced_self] at h4
    rw [h4, hE_hat_n]
    have hterm1 : |det2 (δ⁻¹ • (X.label.multiplier • X.E)) D_init| ≤ B_det := by
      have heq : det2 (δ⁻¹ • (X.label.multiplier • X.E)) D_init =
          δ⁻¹ * det2 (X.label.multiplier • X.E) D_init := by
        unfold det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [heq, abs_mul, abs_inv, abs_of_pos B.hδ]
      calc δ⁻¹ * |det2 (X.label.multiplier • X.E) D_init| ≤ δ⁻¹ * (B_det * δ) :=
            mul_le_mul_of_nonneg_left hEP_n (inv_nonneg.mpr B.hδ.le)
        _ = B_det := by field_simp [B.hδ.ne']
    have hsum_E : ∑ m ∈ Finset.Ico j n, |(E_hat m).1 * d.entry (i_sec + (m : ℤ)).natAbs * Real.sin (z m).1| ≤
        δ⁻¹ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ))) := by
      have hterm_m : ∀ m ∈ Finset.Ico j n,
          |(E_hat m).1 * d.entry (i_sec + (m : ℤ)).natAbs * Real.sin (z m).1| ≤
            (δ⁻¹ * C ^ 2 * D_d) * L ^ (-(999 / 1000 : ℝ) * ((n - m : ℕ) : ℝ)) := fun m hm => by
        have hmn : m ≤ n := (Finset.mem_Ico.mp hm).2.le
        rw [hE_hat_eq m hmn]
        simp only [abs_mul, Prod.smul_fst, smul_eq_mul]
        have h1 : |(X.shiftDate (-((n - m : ℕ) : ℤ))).E.1| ≤ C * L ^ (-(999 / 1000 : ℝ) * ((n - m : ℕ) : ℝ)) :=
          (abs_fst_le_norm2 _).trans (B.hE_bwd (n - m))
        have h2 : |d.entry (i_sec + (m : ℤ)).natAbs| ≤ D_d := sineSchedule_entry_abs_le d _
        have h3 : |Real.sin (z m).1| ≤ 1 := Real.abs_sin_le_one _
        have h4' : |δ⁻¹| * |X.label.multiplier| ≤ δ⁻¹ * C := by
          rw [abs_inv, abs_of_pos B.hδ]
          exact mul_le_mul_of_nonneg_left B.hd₀_hi (inv_nonneg.mpr B.hδ.le)
        have h5 := mul_le_mul h4' h1 (abs_nonneg _) (by positivity)
        have h6 := mul_le_mul h5 h2 (abs_nonneg _) (by positivity)
        have h7 := mul_le_mul h6 h3 (abs_nonneg _) (by positivity)
        exact h7.trans_eq (by ring)
      calc _ ≤ ∑ m ∈ Finset.Ico j n, (δ⁻¹ * C ^ 2 * D_d) * L ^ (-(999 / 1000 : ℝ) * ((n - m : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_m
        _ = (δ⁻¹ * C ^ 2 * D_d) * ∑ m ∈ Finset.Ico j n, L ^ (-(999 / 1000 : ℝ) * ((n - m : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (δ⁻¹ * C ^ 2 * D_d) * (1 / (1 - L ^ (-(999 / 1000 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij : ∑ m ∈ Finset.Ico j n, L ^ (-(999 / 1000 : ℝ) * ((n - m : ℕ) : ℝ)) =
                ∑ r ∈ Finset.Ico 1 (n - j + 1), L ^ (-(999 / 1000 : ℝ) * (r : ℝ)) := by
              refine Finset.sum_bij (fun m _ => n - m) (fun m hm => ?_) (fun a ha b hb h => ?_) (fun r hr => ?_) (fun _ _ => rfl)
              · rw [Finset.mem_Ico] at hm ⊢; omega
              · rw [Finset.mem_Ico] at ha hb; omega
              · rw [Finset.mem_Ico] at hr
                exact ⟨n - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            rw [hbij]
            have hle0 : ∑ r ∈ Finset.Ico 1 (n - j + 1), L ^ (-(999 / 1000 : ℝ) * (r : ℝ)) ≤
                ∑ r ∈ Finset.Ico 0 (n - j + 1), L ^ (-(999 / 1000 : ℝ) * (r : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hr).2⟩)
                (fun _ _ _ => by positivity)
            exact hle0.trans (by simpa using sum_rpow_Ico_le B.hL (by norm_num : (0 : ℝ) < 999 / 1000) 0 (n - j + 1))
        _ = _ := by ring
    calc |det2 (δ⁻¹ • (X.label.multiplier • X.E)) D_init +
            (A' - A) * ∑ m ∈ Finset.Ico j n, (E_hat m).1 * d.entry (i_sec + (m : ℤ)).natAbs * Real.sin (z m).1|
        ≤ |det2 (δ⁻¹ • (X.label.multiplier • X.E)) D_init| +
          |A' - A| * ∑ m ∈ Finset.Ico j n, |(E_hat m).1 * d.entry (i_sec + (m : ℤ)).natAbs * Real.sin (z m).1| := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ B_det + (B₀ * δ) * (δ⁻¹ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ)))) := by
          refine add_le_add hterm1 (mul_le_mul (by rwa [hA_eq]) hsum_E (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      _ = B_det_tot := by dsimp [B_det_tot]; field_simp [B.hδ.ne']
  have hEH_bd : ∀ j ≤ n, |det2 (E_hat j) (H j)| ≤ B_det_tot := fun j hj => by
    have h4 := det2_backward_linear_eq (ΔA := 0) hE_tr (fun k hk => by simpa using hH_tr k hk) j hj
    dsimp only [H] at h4
    rw [zero_mul, add_zero, bwdLinearForced_self] at h4
    rw [h4, hE_hat_n]
    have heq : det2 (δ⁻¹ • (X.label.multiplier • X.E)) (δ • X'.Y) =
        det2 (X.label.multiplier • X.E) X'.Y := by
      unfold det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [B.hδ.ne']
    rw [heq]
    have hnn : 0 ≤ B₀ * C ^ 2 * D_d / (1 - L ^ (-(999 / 1000 : ℝ))) := by positivity
    dsimp [B_det_tot]; linarith
  -- Apply `linear_backward_decay_le` with `C := C ^ 2`
  have hlin := linear_backward_decay_le (C := C ^ 2) (L := L) (B₀ := B₀) (B_det := B_det_tot)
    hC2_ge B.hL hB₀ (by dsimp [B_det_tot]; positivity) B.hδ.le B.delta_le
    hE_tr hY_tr hP_tr hH_tr hdet0
    (fun k _ => (B.hY_sec_fwd k).trans (mul_le_mul_of_nonneg_right hC_le_C2 (by positivity)))
    (fun k _ => (B.hE_sec_fwd k).trans (mul_le_mul_of_nonneg_right hC_le_C2 (by positivity)))
    hEP_bd hEH_bd (by dsimp only [P]; rw [bwdLinearForced_self]; exact hD_bd)
    (by dsimp only [H]; rw [bwdLinearForced_self, norm2_smul, abs_of_pos B.hδ]; exact (mul_le_mul_of_nonneg_left hY'_bd B.hδ.le).trans_eq (mul_comm _ _))
    (by rwa [hA_eq])
  -- Establish `bwdLiftOrbit_proj_and_vel` for `X'`
  have hphase_n : (i_sec + (n : ℤ)).natAbs % X'.label.schedule.period = X'.point.1.val := by
    have h1 := (B.X_sec_shift_nat_point_and_Y n).1
    rw [B.shiftDate_X_sec_eq_heightShift] at h1
    have h3 : (X.heightShift (Real.log δ)).point.1.val = X.point.1.val := rfl
    rw [hphase, ← h3, h1, hsched, ← hd_eq]
    have hnn : (i_sec + (n : ℤ)).natAbs = B.X_sec.point.1.val + n := by
      dsimp [i_sec]; omega
    rw [hnn]
  have hz'_cast : ∀ k < n, z' k = scheduleLiftInv A' d (i_sec + (k : ℤ)) (z' (k + 1)) :=
    fun k hk => bwdLiftOrbit_step A' d i_sec (z n + D_init) n hk
  have hHstar_tr : ∀ k < n, H_star k = matApp (scheduleLiftInvDeriv A' d (i_sec + (k : ℤ)) (z' (k + 1))) (H_star (k + 1)) := by
    have hd_eq' : X'.label.schedule = d := by rw [hsched, hd_eq]
    have hD_proj' : radianLiftProj (z n + D_init) = X'.point.2 := hD_proj
    have haux := (bwdLiftOrbit_proj_and_vel (X' := X') (δ := δ) (i₀ := i_sec) (z'_n := z n + D_init) (n := n)
      hphase_n hD_proj').2
    intro k hk
    have hk' := haux k hk
    -- Rewrite `X'.label.schedule = d` cleanly via `subst`-style helper
    have hrew : ∀ (d₁ : SineSchedule) (hd₁ : d₁ = d),
        H_star k = matApp (scheduleLiftInvDeriv A' d₁ (i_sec + (k : ℤ)) (bwdLiftOrbit A' d₁ i_sec (z n + D_init) n (k + 1))) (H_star (k + 1)) →
        H_star k = matApp (scheduleLiftInvDeriv A' d (i_sec + (k : ℤ)) (z' (k + 1))) (H_star (k + 1)) := by
      intro d₁ hd₁ h; subst hd₁; exact h
    exact hrew X'.label.schedule hd_eq' hk'
  have hClin_nn : 0 ≤ C_lin := by dsimp [C_lin, B_det_tot]; positivity
  have hCΔ_nn : 0 ≤ C_Δ := by dsimp [C_Δ]; positivity
  have hΔA_le : |A' - A| ≤ C_Δ * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) := by
    calc |A' - A| ≤ B₀ * δ := by rwa [hA_eq]
      _ ≤ B₀ * (C ^ 2 * L ^ (-(999 / 1000 : ℝ) * (n : ℝ))) := mul_le_mul_of_nonneg_left B.delta_le hB₀
      _ = C_Δ * L ^ (-(999 / 1000 : ℝ) * (n : ℝ)) := by dsimp [C_Δ]; ring
  have hA_le_C : |A| ≤ C := by rw [hA_eq]; exact B.hA_bd
  have hCquad_le : 4 * (C ^ 2) ^ 2 * D_d * (|A| + 1) / (1 - L ^ (-(698 / 1000 : ℝ))) ≤ C_quad := by
    dsimp [C_quad]
    refine div_le_div_of_nonneg_right ?_ h1m698.le
    have h1 : |A| + 1 ≤ C + 1 := by linarith
    have h2 : 4 * (C ^ 2) ^ 2 * D_d = 4 * C ^ 4 * D_d := by ring
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hJ₀' : (4 * (C ^ 2) ^ 2 * D_d * (|A| + 1) / (1 - L ^ (-(698 / 1000 : ℝ)))) *
      (C₁ + C_Δ) ^ 2 * L ^ (-(847 / 1000 : ℝ) * (J₀ : ℝ)) ≤ C₁ / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCquad_le (sq_nonneg _)) (by positivity)).trans hJ₀
  have hind := backward_downward_induction (C := C ^ 2) (L := L) (C_lin := C_lin) (C_Δ := C_Δ)
    hC2_ge B.hL hClin_nn hCΔ_nn hz_step hz'_cast hE_tr hY_tr hP_tr hH_tr hHstar_tr hdet0
    (fun k _ => (B.hY_sec_fwd k).trans (mul_le_mul_of_nonneg_right hC_le_C2 (by positivity)))
    (fun k _ => (B.hE_sec_fwd k).trans (mul_le_mul_of_nonneg_right hC_le_C2 (by positivity)))
    (by dsimp only [z', P]; rw [bwdLiftOrbit_self, bwdLinearForced_self, add_sub_cancel_left])
    (by dsimp only [H_star, H]; rw [Nat.sub_self, Nat.cast_zero, neg_zero, shiftDate_zero, bwdLinearForced_self])
    (fun j hj => (hlin j hj).trans_eq (by dsimp [C_lin]; ring)) hΔA_le hJ₀'
  refine ⟨fun j hj0 hjn => ?_, fun hlt1 {L' C' n'} B' => ?_⟩
  · obtain ⟨h1, h2⟩ := hind j hj0 hjn
    refine ⟨h1, h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCquad_le (sq_nonneg _)) (by positivity)
  · by_contra hle
    push Not at hle
    have hj0 : J₀ ≤ n - n' := by omega
    have hjn : n - n' ≤ n := Nat.sub_le n n'
    have hbd := (hind (n - n') hj0 hjn).1
    have hH_eq : H_star (n - n') = B'.X_sec.Y := by
      dsimp [H_star]
      rw [Nat.sub_sub_self (by omega : n' ≤ n), B'.hX_sec, heightShift_shiftDate]
      simp [LabeledCrossing.heightShift, Real.exp_log B.hδ]
    rw [hH_eq] at hbd
    have hL_le : L ^ (-(85 / 100 : ℝ) * ((n - n' : ℕ) : ℝ)) ≤ L ^ (-(85 / 100 : ℝ) * (J₀ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le B.hL.le (by
        have : (J₀ : ℝ) ≤ ((n - n' : ℕ) : ℝ) := by exact_mod_cast hj0
        linarith)
    have h1 : norm2 B'.X_sec.Y < 1 := by
      have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; linarith
      calc norm2 B'.X_sec.Y ≤ norm2 (z' (n - n') - z (n - n')) + norm2 B'.X_sec.Y :=
            le_add_of_nonneg_left (norm2_nonneg _)
        _ ≤ C₁ * L ^ (-(85 / 100 : ℝ) * ((n - n' : ℕ) : ℝ)) := hbd
        _ ≤ C₁ * L ^ (-(85 / 100 : ℝ) * (J₀ : ℝ)) := mul_le_mul_of_nonneg_left hL_le hC1_nn
        _ < 1 := hlt1
    have hge1 : 1 ≤ norm2 B'.X_sec.Y := by
      have h0 := B'.hsec_at.1
      rwa [codeShiftDate_encode, shiftDate_zero] at h0
    linarith

end SmallParameterStandardMap.R27.Step6
