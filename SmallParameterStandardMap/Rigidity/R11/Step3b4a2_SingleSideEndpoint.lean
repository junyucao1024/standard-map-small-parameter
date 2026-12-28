module

public import SmallParameterStandardMap.Rigidity.R11.Step3b4a1_PERecoveryAndBoundary
public import SmallParameterStandardMap.Rigidity.R11.Step3b3_ReverseTaylorInduction

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3b4a2): Lift Alignment & Single-Side Endpoint Approximation

Aligns `2πℤ²` lifts of initial base points `(z₀, z'₀)` to the reversed canonical stable curve
`swap2 (C_rev.Γ 0 0)` and invokes `reverse_taylor_to_canonical_endpoint` (`Step3b3`) to prove:
- `single_side_unstable_endpoint`: given initial Eq. (7) perturbation at date `0` and uniform Pesin
  plus canonical-curve tail bounds at magnified date `n ≥ J ≥ j₁`, the date-`n` aligned perturbed
  code `c'_align := codeShift γ n (codeHeightShift r c'₀)` satisfies an explicit quantitative bound
  on `dist (projPE c'_align) (projPE (unstableShiftRaw γ t c_n))`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

private lemma norm2_nn_3b4a2 (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

/-! ### 1. `2πℤ²` Lift Equivariance & Exact `scheduleLiftPast` Alignment -/

private lemma scheduleLift_add_two_pi_int (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) (k₁ k₂ : ℤ) :
    scheduleLift A d i (z + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi))) =
      scheduleLift A d i z + (((2 * k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi), (k₁ : ℝ) * (2 * Real.pi)) := by
  have hsin : Real.sin (z.1 + (k₁ : ℝ) * (2 * Real.pi)) = Real.sin z.1 :=
    Real.sin_add_int_mul_two_pi z.1 k₁
  ext
  · simp only [scheduleLift, Prod.fst_add, Prod.snd_add, hsin]; push_cast; ring
  · simp only [scheduleLift, Prod.snd_add, Prod.fst_add]

private lemma scheduleLiftDeriv_add_two_pi_int (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) (k₁ k₂ : ℤ) :
    scheduleLiftDeriv A d i (z + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi))) =
      scheduleLiftDeriv A d i z := by
  have hcos : Real.cos (z.1 + (k₁ : ℝ) * (2 * Real.pi)) = Real.cos z.1 :=
    Real.cos_add_int_mul_two_pi z.1 k₁
  simp [scheduleLiftDeriv, hcos]

lemma scheduleLiftIter_add_two_pi_int (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z : ℝ × ℝ) (k₁ k₂ : ℤ) (n : ℕ) :
    ∃ a b : ℤ,
      scheduleLiftIter A d i₀ n (z + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi))) =
        scheduleLiftIter A d i₀ n z + ((a : ℝ) * (2 * Real.pi), (b : ℝ) * (2 * Real.pi)) ∧
      scheduleLiftDerivIter A d i₀ n (z + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi))) =
        scheduleLiftDerivIter A d i₀ n z := by
  induction n with
  | zero => exact ⟨k₁, k₂, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, hit, hder⟩ := ih
    refine ⟨2 * a - b, a, ?_, ?_⟩
    · simp only [scheduleLiftIter, hit]
      exact scheduleLift_add_two_pi_int A d (i₀ + n) _ a b
    · simp only [scheduleLiftDerivIter, hit, hder, scheduleLiftDeriv_add_two_pi_int]

private lemma exists_two_pi_int_of_radianLiftProj_eq {u v : ℝ × ℝ}
    (h : radianLiftProj u = radianLiftProj v) :
    ∃ k₁ k₂ : ℤ, u = v + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi)) := by
  have h1 : (u.1 : RadianCircle) = (v.1 : RadianCircle) := congrArg Prod.fst h
  have h2 : (u.2 : RadianCircle) = (v.2 : RadianCircle) := congrArg Prod.snd h
  rw [QuotientAddGroup.eq] at h1 h2
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  refine ⟨-k₁, -k₂, ?_⟩
  simp only [zsmul_eq_mul] at hk₁ hk₂
  ext
  · simp only [Prod.fst_add]; push_cast; linarith
  · simp only [Prod.snd_add]; push_cast; linarith

lemma radianLiftProj_add_two_pi_int (z : ℝ × ℝ) (k₁ k₂ : ℤ) :
    radianLiftProj (z + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi))) = radianLiftProj z := by
  have hadd : ∀ (x : ℝ) (k : ℤ), ((x + (k : ℝ) * (2 * Real.pi) : ℝ) : RadianCircle) = (x : RadianCircle) := fun x k => by
    rw [QuotientAddGroup.eq]
    refine ⟨-k, ?_⟩; simp only [zsmul_eq_mul]; push_cast; ring
  exact Prod.ext (hadd z.1 k₁) (hadd z.2 k₂)

lemma scheduleLift_scheduleLiftInv (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    scheduleLift A d i (scheduleLiftInv A d i z) = z := by
  ext <;> (simp [scheduleLift, scheduleLiftInv])

lemma scheduleLiftIter_scheduleLiftPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (w : ℝ × ℝ) :
    scheduleLiftIter A d i₀ n (scheduleLiftPast A d (i₀ + n) n w) = w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have hcomm : ∀ (j : ℤ) (m : ℕ) (u : ℝ × ℝ),
        scheduleLiftPast A d (j + 1) (m + 1) u =
          scheduleLiftPast A d j m (scheduleLiftInv A d j u) := by
      intro j m; induction m with
      | zero => intro u; simp [scheduleLiftPast]
      | succ m ihm =>
        intro u
        change scheduleLiftInv A d ((j + 1) - ((m + 2 : ℕ) : ℤ)) (scheduleLiftPast A d (j + 1) (m + 1) u) =
          scheduleLiftInv A d (j - ((m + 1 : ℕ) : ℤ)) (scheduleLiftPast A d j m (scheduleLiftInv A d j u))
        rw [ihm u, show (j + 1) - ((m + 2 : ℕ) : ℤ) = j - ((m + 1 : ℕ) : ℤ) by omega]
    have hstep : scheduleLiftPast A d (i₀ + ((n + 1 : ℕ) : ℤ)) (n + 1) w =
        scheduleLiftPast A d (i₀ + (n : ℤ)) n (scheduleLiftInv A d (i₀ + (n : ℤ)) w) := by
      rw [show i₀ + ((n + 1 : ℕ) : ℤ) = (i₀ + (n : ℤ)) + 1 by omega]
      exact hcomm (i₀ + (n : ℤ)) n w
    rw [scheduleLiftIter, hstep, ih (scheduleLiftInv A d (i₀ + (n : ℤ)) w), scheduleLift_scheduleLiftInv]

lemma scheduleLiftIter_sub_scheduleLiftPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n m : ℕ)
    (hmn : m ≤ n) (w : ℝ × ℝ) :
    scheduleLiftIter A d i₀ (n - m) (scheduleLiftPast A d (i₀ + n) n w) =
      scheduleLiftPast A d (i₀ + n) m w := by
  induction m with
  | zero => simpa only [Nat.sub_zero, scheduleLiftPast] using scheduleLiftIter_scheduleLiftPast A d i₀ n w
  | succ m ih =>
    have h1 := ih (by omega)
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, scheduleLiftIter] at h1
    have hinv := congrArg (scheduleLiftInv A d (i₀ + ((n - (m + 1) : ℕ) : ℤ))) h1
    have hleft : scheduleLiftInv A d (i₀ + ((n - (m + 1) : ℕ) : ℤ))
        (scheduleLift A d (i₀ + ((n - (m + 1) : ℕ) : ℤ))
          (scheduleLiftIter A d i₀ (n - (m + 1)) (scheduleLiftPast A d (i₀ + n) n w))) =
        scheduleLiftIter A d i₀ (n - (m + 1)) (scheduleLiftPast A d (i₀ + n) n w) := by
      ext <;> (simp [scheduleLift, scheduleLiftInv]; try ring)
    rw [hleft] at hinv
    rw [hinv, show i₀ + ((n - (m + 1) : ℕ) : ℤ) = (i₀ + n) - ((m + 1 : ℕ) : ℤ) by omega]
    rfl

private lemma shiftDate_nat_fields {γ : ℝ} (W : LabeledCrossing γ) (z_w : ℝ × ℝ)
    (hzw : radianLiftProj z_w = W.point.2) (m : ℕ) :
    (LabeledCrossing.stepFwd^[m] W).label = W.label ∧
    (LabeledCrossing.stepFwd^[m] W).point.1.val = (W.point.1.val + m) % W.label.schedule.period ∧
    (LabeledCrossing.stepFwd^[m] W).point.2 =
      radianLiftProj (scheduleLiftIter W.label.scale W.label.schedule W.point.1.val m z_w) ∧
    (LabeledCrossing.stepFwd^[m] W).E =
      matApp (scheduleLiftDerivIter W.label.scale W.label.schedule W.point.1.val m z_w) W.E ∧
    (LabeledCrossing.stepFwd^[m] W).Y =
      matApp (scheduleLiftDerivIter W.label.scale W.label.schedule W.point.1.val m z_w) W.Y := by
  induction m with
  | zero =>
    refine ⟨rfl, by simp [Nat.mod_eq_of_lt W.point.1.isLt], hzw.symm, ?_, ?_⟩
    · simp [scheduleLiftDerivIter, matApp]
    · simp [scheduleLiftDerivIter, matApp]
  | succ m ih =>
    obtain ⟨hl, hi, hpt, hE, hY⟩ := ih
    rw [Function.iterate_succ_apply']
    set U := LabeledCrossing.stepFwd^[m] W
    have hstep_pt : (LabeledCrossing.stepFwd U).point.1.val = (W.point.1.val + (m + 1)) % W.label.schedule.period ∧
        (LabeledCrossing.stepFwd U).point.2 =
          radianLiftProj (scheduleLiftIter W.label.scale W.label.schedule W.point.1.val (m + 1) z_w) := by
      have hmap := scheduleMap_iter_lift W.label.scale W.label.schedule W.point.1 z_w (m + 1)
      have hmap_m := scheduleMap_iter_lift W.label.scale W.label.schedule W.point.1 z_w m
      rw [Function.iterate_succ_apply', hmap_m] at hmap
      rcases hU : U with ⟨LU, ptU, EU, YU, brU⟩
      rw [hU] at hl hi hpt
      dsimp only at hl hi hpt ⊢
      subst hl
      have hpt_eq : ptU = (⟨(W.point.1.val + m) % W.label.schedule.period, Nat.mod_lt _ W.label.schedule.period_pos⟩,
          radianLiftProj (scheduleLiftIter W.label.scale W.label.schedule W.point.1.val m z_w)) :=
        Prod.ext (Fin.ext hi) hpt
      change (scheduleMap W.label.scale W.label.schedule ptU).1.val = _ ∧
        (scheduleMap W.label.scale W.label.schedule ptU).2 = _
      rw [hpt_eq, hmap]
      exact ⟨rfl, rfl⟩
    have hM_eq : scheduleDerivMat U.label.scale U.label.schedule U.point =
        scheduleLiftDeriv W.label.scale W.label.schedule (W.point.1.val + m)
          (scheduleLiftIter W.label.scale W.label.schedule W.point.1.val m z_w) := by
      rcases hU : U with ⟨LU, ptU, EU, YU, brU⟩
      rw [hU] at hl hi hpt
      dsimp only at hl hi hpt ⊢
      subst hl
      unfold scheduleDerivMat scheduleLiftDeriv
      rw [hi, hpt]
      have he : W.label.schedule.entry ((W.point.1.val + m) % W.label.schedule.period) =
          W.label.schedule.entry ((W.point.1.val : ℤ) + (m : ℤ)).natAbs := by
        have hnat : ((W.point.1.val : ℤ) + (m : ℤ)).natAbs = W.point.1.val + m := by omega
        rw [hnat]
        generalize W.point.1.val = iv
        cases W.label.schedule with
        | constant => rfl
        | alternating _ => simp [SineSchedule.entry, SineSchedule.period]
      rw [he]; rfl
    refine ⟨hl, hstep_pt.1, hstep_pt.2, ?_, ?_⟩
    · change matApp (scheduleDerivMat U.label.scale U.label.schedule U.point) U.E = _
      rw [hM_eq, hE, scheduleLiftDerivIter, matApp_mul]
    · change matApp (scheduleDerivMat U.label.scale U.label.schedule U.point) U.Y = _
      rw [hM_eq, hY, scheduleLiftDerivIter, matApp_mul]

/-! ### 2. Single-Side Stage 3b Endpoint Approximation -/

/-- Single-side Stage 3b endpoint approximation: given initial Eq. (7) perturbation `(z₀, E₀) ↦ (z'₀, E'₀)`
at time `0` and uniform Pesin + canonical-curve tail bounds at magnified date `n ≥ J ≥ j₁`, the
date-`n` aligned perturbed code `c'_align := codeShift γ n (codeHeightShift r c'₀)` is close in
`CrossingCodePE` to `unstableShiftRaw γ t c_n`. -/
theorem single_side_unstable_endpoint
    {γ : ℝ} (L : RigidityLabel γ) {c₀ c'₀ : CrossingCode}
    {z₀ z'₀ : ℝ × ℝ} {r t χ₀ K_b K_init K_δ C_u C_u2 M_d ε : ℝ} {n J j₁ : ℕ}
    (hMd_ge : 1 ≤ M_d) (hd : ∀ k : ℕ, 0 ≤ L.schedule.entry k ∧ L.schedule.entry k ≤ M_d)
    (hχ₀ : 0 < χ₀) (hKb : 1 ≤ K_b) (hKinit : 0 ≤ K_init) (hKδ : 0 ≤ K_δ)
    (hCu : 0 ≤ C_u) (hCu2 : 0 ≤ C_u2) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1)
    (hj₁J : j₁ ≤ J) (hJn : J ≤ n)
    (hlbl₀ : labelCodeOf c₀ = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hlbl'₀ : labelCodeOf c'₀ = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg₀ : IsRegCode γ c₀) (hreg'₀ : IsRegCode γ c'₀)
    (hidx_eq : c₀.2.2.2.1 = c'₀.2.2.2.1)
    (hz₀ : radianLiftProj z₀ = c₀.2.2.2.2.1) (hz'₀ : radianLiftProj z'₀ = c'₀.2.2.2.2.1)
    (hE0 : norm2 c₀.2.2.2.2.2.1 ≤ K_init)
    (hδ_le : Real.exp (-r) ≤ K_δ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hD_init : norm2 (z'₀ - z₀ - (Real.exp (-r) * t) • c₀.2.2.2.2.2.1) ≤ ε * Real.exp (-r))
    (hE_init : norm2 (c'₀.2.2.2.2.2.1 - c₀.2.2.2.2.2.1) ≤ ε)
    -- Magnified crossing `c_n := codeShift γ n (codeHeightShift r c₀)` satisfies uniform backward bounds
    (hX_n : ∀ k ≤ n, norm2 (codeShift γ (-(k : ℤ)) (codeShift γ n (codeHeightShift r c₀))).2.2.2.2.2.1 ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)))
    (hYm_n : ∀ k ≤ n, norm2 (codeShift γ (-(k : ℤ)) (codeShift γ n (codeHeightShift r c₀))).2.2.2.2.2.2 ≤
      K_b * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    (hYa_0 : ∀ k ≤ n, norm2 (codeShift γ (n - k : ℕ) c₀).2.2.2.2.2.2 ≤ K_b)
    -- Tail bounds on the canonical unstable curve `C_rev` of `c_n`
    (hcurve_boot : ∀ (X_n : LabeledCrossing γ) (χ_n : ℝ)
        (_hX_enc : X_n.encode = codeShift γ n (codeHeightShift r c₀))
        (hreg_n : IsScheduleRegular X_n.label.scale X_n.label.schedule X_n.point X_n.E X_n.Y χ_n),
      let X_rev := revCrossing X_n
      let C_rev := mkCurveB X_rev (isScheduleRegular_scheduleRev_iff.mpr hreg_n)
      (∀ m : ℕ, m ≤ J →
        norm2 (C_rev.Γ m t - C_rev.Γ m 0) + norm2 (deriv (C_rev.Γ m) t) ≤
          C_u * Real.exp (-(86 / 100) * χ₀ * (m : ℝ))) ∧
      norm2 (C_rev.Γ J t - C_rev.Γ J 0 -
          t • matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
            X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) +
        norm2 (deriv (C_rev.Γ J) t -
          matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
            X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) ≤
        C_u2 * Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ)))
    (hj₁_small₁ :
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      let C_nl : ℝ := C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * χ₀))
      C_nl * C_1 * Real.exp (-(858 / 1000) * χ₀ * (j₁ : ℝ)) ≤ 1 / 2)
    (hj₁_small₂ :
      let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
      let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
      let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
      (C_T * (L.scale * M_d) * (C_1 + C_u) / (1 - Real.exp (-(858 / 1000) * χ₀))) *
        Real.exp (-(858 / 1000) * χ₀ * (j₁ : ℝ)) ≤ 1 / 2) :
    let C_T : ℝ := max 1 (2 * |L.multiplier| * K_b ^ 2)
    let C_err : ℝ := |L.multiplier| * K_b * (K_b + K_init * K_δ)
    let C_1 : ℝ := 2 * ((|t| + 1) * K_b + 2 * C_err)
    let C_nl : ℝ := C_T * (L.scale * M_d) / (1 - Real.exp (-(719 / 1000) * χ₀))
    let L_step : ℝ := (4 + L.scale * M_d) * (1 + C_u)
    let c_n := codeShift γ n (codeHeightShift r c₀)
    let c'_align := codeShift γ n (codeHeightShift r c'₀)
    dist (projPE c'_align) (projPE (unstableShiftRaw γ t c_n)) ≤
      L_step ^ j₁ * (2 * C_T) *
        (2 * C_err * ε * Real.exp ((2 / 1000) * χ₀ * (J : ℝ)) +
          (C_nl * C_1 ^ 2 + C_u2) * Real.exp (-(717 / 1000) * χ₀ * (J : ℝ))) := by
  intro C_T C_err C_1 C_nl L_step c_n c'_align
  obtain ⟨X₀, χ₀_e, hX₀L, hX₀_enc, hX₀_reg⟩ := crossing_of_isRegCode_label_2b L hlbl₀ hreg₀
  obtain ⟨X'₀, χ'₀_e, hX'₀L, hX'₀_enc, hX'₀_reg⟩ := crossing_of_isRegCode_label_2b L hlbl'₀ hreg'₀
  subst hX₀L
  rcases X'₀ with ⟨L'₀, pt'₀, E'₀, Y'₀, br'₀⟩
  dsimp only at hX'₀L
  subst hX'₀L
  let X'₀ : LabeledCrossing γ := ⟨X₀.label, pt'₀, E'₀, Y'₀, br'₀⟩
  -- Construct `X_n := (X₀.heightShift r).shiftDate n`
  let X_n : LabeledCrossing γ := (X₀.heightShift r).shiftDate (n : ℤ)
  have hXn_reg : IsScheduleRegular X_n.label.scale X_n.label.schedule X_n.point X_n.E X_n.Y χ₀_e :=
    isScheduleRegular_shiftDate (isScheduleRegular_heightShift hX₀_reg r) (n : ℤ)
  have hXn_enc : X_n.encode = c_n := by
    dsimp only [c_n, X_n]; rw [← hX₀_enc, codeHeightShift_encode, codeShift_encode]
  have hXn_fields := shiftDate_nat_fields (X₀.heightShift r) z₀ (by rw [hz₀, ← hX₀_enc]; rfl) n
  have hXn_lbl : X_n.label = X₀.label := hXn_fields.1
  let X_rev := revCrossing X_n
  have hrev_reg : IsScheduleRegular X_rev.label.scale X_rev.label.schedule X_rev.point X_rev.E X_rev.Y χ₀_e :=
    isScheduleRegular_scheduleRev_iff.mpr hXn_reg
  let C_rev := mkCurveB X_rev hrev_reg
  let i₀ : ℤ := (X₀.point.1.val : ℤ)
  let δ : ℝ := Real.exp (-r)
  have hδ_pos : 0 < δ := Real.exp_pos _
  -- Lift alignment: pull back `w_n := swap2 (C_rev.Γ 0 0)` along `scheduleLiftPast`
  let w_n : ℝ × ℝ := swap2 (C_rev.Γ 0 0)
  let z₀_adj : ℝ × ℝ := scheduleLiftPast X₀.label.scale X₀.label.schedule (i₀ + n) n w_n
  have hproj_wn : radianLiftProj w_n = X_n.point.2 := by
    have hbase : radianLiftProj (C_rev.Γ 0 0) = X_rev.point.2 := by
      rw [C_rev.base]; exact radianLiftProj_torusCanonLift X_rev.point.2
    have hswap : radianLiftProj (swap2 (C_rev.Γ 0 0)) =
        ((radianLiftProj (C_rev.Γ 0 0)).2, (radianLiftProj (C_rev.Γ 0 0)).1) := rfl
    rw [show w_n = swap2 (C_rev.Γ 0 0) from rfl, hswap, hbase]; rfl
  have hiter_adj : scheduleLiftIter X₀.label.scale X₀.label.schedule i₀ n z₀_adj = w_n :=
    scheduleLiftIter_scheduleLiftPast X₀.label.scale X₀.label.schedule i₀ n w_n
  have hproj_z₀_adj : radianLiftProj z₀_adj = radianLiftProj z₀ := by
    have h1 := scheduleMap_iter_lift X₀.label.scale X₀.label.schedule X₀.point.1 z₀_adj n
    have h2 := scheduleMap_iter_lift X₀.label.scale X₀.label.schedule X₀.point.1 z₀ n
    have heq_map : (scheduleMap X₀.label.scale X₀.label.schedule)^[n] (X₀.point.1, radianLiftProj z₀_adj) =
        (scheduleMap X₀.label.scale X₀.label.schedule)^[n] (X₀.point.1, radianLiftProj z₀) := by
      rw [h1, h2, hiter_adj, hproj_wn]
      exact Prod.ext rfl hXn_fields.2.2.1
    have hinv_cancel : ∀ m : ℕ, ∀ p : Fin X₀.label.schedule.period × RadianTorus,
        (scheduleInvMap X₀.label.scale X₀.label.schedule)^[m]
          ((scheduleMap X₀.label.scale X₀.label.schedule)^[m] p) = p := fun m => by
      induction m with
      | zero => intro p; rfl
      | succ m ihm =>
        intro p
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          R08.scheduleInvMap_scheduleMap, ihm]
    have hcancel := congrArg ((scheduleInvMap X₀.label.scale X₀.label.schedule)^[n]) heq_map
    rw [hinv_cancel, hinv_cancel] at hcancel
    exact congrArg Prod.snd hcancel
  obtain ⟨k₁, k₂, hk_adj⟩ := exists_two_pi_int_of_radianLiftProj_eq hproj_z₀_adj
  let z'₀_adj : ℝ × ℝ := z'₀ + ((k₁ : ℝ) * (2 * Real.pi), (k₂ : ℝ) * (2 * Real.pi))
  have hdiff_adj : z'₀_adj - z₀_adj = z'₀ - z₀ := by rw [hk_adj]; dsimp only [z'₀_adj]; abel
  -- Define `u m := swap2 (C_rev.Γ m t)` and `U m := swap2 (deriv (C_rev.Γ m) t)`
  let u : ℕ → ℝ × ℝ := fun m => swap2 (C_rev.Γ m t)
  let U : ℕ → ℝ × ℝ := fun m => swap2 (deriv (C_rev.Γ m) t)
  have hXn_idx_mod : X_n.point.1.val = (X₀.point.1.val + n) % X₀.label.schedule.period := hXn_fields.2.1
  have hXn_scale : X_n.label.scale = X₀.label.scale := congrArg RigidityLabel.scale hXn_lbl
  have hXn_sched : X_n.label.schedule = X₀.label.schedule := congrArg RigidityLabel.schedule hXn_lbl
  have hpast_mod : ∀ (idx : ℕ) (hidx : idx = (X₀.point.1.val + n) % X₀.label.schedule.period) (m : ℕ), m ≤ n →
      scheduleLiftPast X₀.label.scale X₀.label.schedule (idx : ℤ) m w_n =
      scheduleLiftPast X₀.label.scale X₀.label.schedule (i₀ + n) m w_n := fun idx hidx m hm => by
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [scheduleLiftPast, ihm (by omega)]
      have he : X₀.label.schedule.entry ((idx : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs =
          X₀.label.schedule.entry ((i₀ + (n : ℤ)) - ((m + 1 : ℕ) : ℤ)).natAbs := by
        cases hd_eq : X₀.label.schedule with
        | constant => rfl
        | alternating γ' =>
          have hmod' : idx = (X₀.point.1.val + n) % 2 := by
            simpa [hd_eq, SineSchedule.period] using hidx
          simp only [SineSchedule.entry]
          have : (((idx : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs % 2 = 0) ↔
              (((i₀ + (n : ℤ)) - ((m + 1 : ℕ) : ℤ)).natAbs % 2 = 0) := by
            dsimp only [i₀]; rw [hmod']; omega
          simp only [this]
      unfold scheduleLiftInv
      rw [he]
  have hΓ0_eq : ∀ m : ℕ, m ≤ n →
      swap2 (C_rev.Γ m 0) = scheduleLiftIter X₀.label.scale X₀.label.schedule i₀ (n - m) z₀_adj := fun m hm => by
    have htr : C_rev.Γ m 0 = scheduleLiftIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m (C_rev.Γ 0 0) := by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega, C_rev.transport, ihm (by omega)]
        rfl
    have hswap_past : swap2 (C_rev.Γ m 0) =
        scheduleLiftPast X_n.label.scale X_n.label.schedule X_n.point.1.val m w_n := by
      rw [htr, show C_rev.Γ 0 0 = swap2 w_n by simp [w_n]]
      exact scheduleLiftIter_revSheet_swap2 X_n.label.scale X_n.label.schedule X_n.point.1 w_n m
    have hpast_eq : scheduleLiftPast X_n.label.scale X_n.label.schedule (X_n.point.1.val : ℤ) m w_n =
        scheduleLiftPast X₀.label.scale X₀.label.schedule (X_n.point.1.val : ℤ) m w_n := by
      generalize (X_n.point.1.val : ℤ) = j
      rw [hXn_scale, hXn_sched]
    rw [hswap_past, hpast_eq, hpast_mod X_n.point.1.val hXn_idx_mod m hm,
      ← scheduleLiftIter_sub_scheduleLiftPast X₀.label.scale X₀.label.schedule i₀ n m hm w_n]
  have hkick_rev : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      X_n.label.schedule.entry ((revSheet X_n.label.schedule X_n.point.1).val + ((m - 1 : ℕ) : ℤ)).natAbs =
      X₀.label.schedule.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs := fun m hm1 hmJ => by
    have hrev_val : (revSheet X_n.label.schedule X_n.point.1).val =
        (X_n.point.1.val + X₀.label.schedule.period - 1) % X₀.label.schedule.period := by
      change (X_n.point.1.val + X_n.label.schedule.period - 1) % X_n.label.schedule.period = _
      generalize X_n.point.1.val = iv
      rw [hXn_sched]
    have hgen : ∀ (d₁ : SineSchedule) (hd1 : d₁ = X₀.label.schedule) (iv : ℕ)
        (hiv : iv = (X_n.point.1.val + X₀.label.schedule.period - 1) % X₀.label.schedule.period),
        d₁.entry ((iv : ℤ) + ((m - 1 : ℕ) : ℤ)).natAbs =
        X₀.label.schedule.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs := by
      intro d₁ hd1 iv hiv; subst hd1; subst hiv
      cases hd_eq : X₀.label.schedule with
      | constant => rfl
      | alternating γ' =>
        have hmod' : X_n.point.1.val = (X₀.point.1.val + n) % 2 := by
          simpa [hd_eq, SineSchedule.period] using hXn_idx_mod
        simp only [SineSchedule.entry, SineSchedule.period]
        have : ((((X_n.point.1.val + 2 - 1) % 2 : ℕ) + ((m - 1 : ℕ) : ℤ)).natAbs % 2 = 0) ↔
            ((i₀ + ((n - m : ℕ) : ℤ)).natAbs % 2 = 0) := by
          dsimp only [i₀]; rw [hmod']; omega
        simp only [this]
    exact hgen X_n.label.schedule hXn_sched _ hrev_val
  have hu_step_all : ∀ (m : ℕ), 1 ≤ m → m ≤ J → ∀ s : ℝ,
      swap2 (C_rev.Γ ((m - 1 : ℕ) : ℤ) s) =
        scheduleLift X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ)) (swap2 (C_rev.Γ m s)) := fun m hm1 hmJ s => by
    have htr := C_rev.transport ((m - 1 : ℕ) : ℤ) s
    have hm_eq : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    rw [hm_eq] at htr
    have hkick := hkick_rev m hm1 hmJ
    rw [htr]
    ext
    · simp only [swap2, scheduleLift]
      change (C_rev.Γ (↑(m - 1)) s).2 =
        2 * (C_rev.Γ (↑(m - 1)) s).1 + X₀.label.scale * X₀.label.schedule.entry (i₀ + ↑(n - m)).natAbs *
          Real.sin (C_rev.Γ (↑(m - 1)) s).1 -
        (2 * (C_rev.Γ (↑(m - 1)) s).1 +
          X_n.label.scale * X_n.label.schedule.entry (((revSheet X_n.label.schedule X_n.point.1).val : ℤ) + ↑(m - 1)).natAbs *
            Real.sin (C_rev.Γ (↑(m - 1)) s).1 - (C_rev.Γ (↑(m - 1)) s).2)
      rw [hXn_scale, hkick]; ring
    · simp only [swap2, scheduleLift]
  have hu_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      u (m - 1) = scheduleLift X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ)) (u m) := fun m hm1 hmJ =>
    hu_step_all m hm1 hmJ t
  have hU_step : ∀ m : ℕ, 1 ≤ m → m ≤ J →
      U (m - 1) = matApp (scheduleLiftDeriv X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ)) (u m)) (U m) := fun m hm1 hmJ => by
    have hfun_s : (fun s => swap2 (C_rev.Γ ((m - 1 : ℕ) : ℤ) s)) =
        fun s => scheduleLift X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ))
          (swap2 (C_rev.Γ m s)) := funext (hu_step_all m hm1 hmJ)
    have hswap_deriv : ∀ (k : ℤ),
        HasDerivAt (fun s => swap2 (C_rev.Γ k s)) (swap2 (deriv (C_rev.Γ k) t)) t := fun k => by
      have hd_k := (C_rev.analytic k t (mem_univ t)).differentiableAt.hasDerivAt
      exact (hd_k.snd).prodMk (hd_k.fst)
    have hfd_lift : HasFDerivAt (scheduleLift X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ)))
        (matToCLM (scheduleLiftDeriv X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ)) (u m))) (u m) := by
      have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u m) := hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u m) := hasFDerivAt_snd
      have ha := hfst.const_mul (2 : ℝ)
      have hb : HasFDerivAt (fun p : ℝ × ℝ => X₀.label.scale * X₀.label.schedule.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs * Real.sin p.1)
          ((X₀.label.scale * X₀.label.schedule.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs * Real.cos (u m).1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ) (u m) := by
        have h1 := ((Real.hasDerivAt_sin (u m).1).comp_hasFDerivAt (u m) hfst).const_mul
          (X₀.label.scale * X₀.label.schedule.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs)
        rwa [smul_smul] at h1
      have hprod := ((ha.add hb).sub hsnd).prodMk hfst
      have hclm : (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (X₀.label.scale * X₀.label.schedule.entry (i₀ + ((n - m : ℕ) : ℤ)).natAbs * Real.cos (u m).1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          matToCLM (scheduleLiftDeriv X₀.label.scale X₀.label.schedule (i₀ + ((n - m : ℕ) : ℤ)) (u m)) := by
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        ext <;> (simp [matToCLM, matApp, scheduleLiftDeriv]; try ring)
      rwa [hclm] at hprod
    have hcomp := hfd_lift.comp_hasDerivAt t (hswap_deriv (m : ℤ))
    have hleft := hswap_deriv ((m - 1 : ℕ) : ℤ)
    rw [hfun_s] at hleft
    exact hleft.unique hcomp
  -- Connect the hypotheses of `reverse_taylor_to_canonical_endpoint`
  have hX_hyp : ∀ k ≤ n, norm2 (δ • matApp (scheduleLiftDerivIter X₀.label.scale X₀.label.schedule i₀ (n - k) z₀_adj) X₀.E) ≤
      K_b * Real.exp (-(999 / 1000) * χ₀ * (k : ℝ)) := fun k hkn => by
    have h1 := hX_n k hkn
    have hsh : codeShift γ (-(k : ℤ)) (codeShift γ n (codeHeightShift r c₀)) =
        ((X₀.heightShift r).shiftDate ((n - k : ℕ) : ℤ)).encode := by
      rw [← hX₀_enc, codeHeightShift_encode, codeShift_encode, codeShift_encode, ← shiftDate_add_crossing]
      congr 2; omega
    rw [hsh] at h1
    have hcoc := (shiftDate_nat_fields (X₀.heightShift r) z₀_adj
      (by rw [hproj_z₀_adj, hz₀, ← hX₀_enc]; rfl) (n - k)).2.2.2.1
    change norm2 (LabeledCrossing.stepFwd^[n - k] (X₀.heightShift r)).E ≤ _ at h1
    rw [hcoc] at h1
    simpa only [LabeledCrossing.heightShift, matApp_smul] using h1
  have hYm_hyp : ∀ k ≤ n, norm2 (δ⁻¹ • matApp (scheduleLiftDerivIter X₀.label.scale X₀.label.schedule i₀ (n - k) z₀_adj) X₀.Y) ≤
      K_b * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) := fun k hkn => by
    have h1 := hYm_n k hkn
    have hsh : codeShift γ (-(k : ℤ)) (codeShift γ n (codeHeightShift r c₀)) =
        ((X₀.heightShift r).shiftDate ((n - k : ℕ) : ℤ)).encode := by
      rw [← hX₀_enc, codeHeightShift_encode, codeShift_encode, codeShift_encode, ← shiftDate_add_crossing]
      congr 2; omega
    rw [hsh] at h1
    have hcoc := (shiftDate_nat_fields (X₀.heightShift r) z₀_adj
      (by rw [hproj_z₀_adj, hz₀, ← hX₀_enc]; rfl) (n - k)).2.2.2.2
    change norm2 (LabeledCrossing.stepFwd^[n - k] (X₀.heightShift r)).Y ≤ _ at h1
    rw [hcoc] at h1
    have hinv : δ⁻¹ = Real.exp r := by dsimp only [δ]; rw [Real.exp_neg, inv_inv]
    rw [hinv]
    simpa only [LabeledCrossing.heightShift, matApp_smul] using h1
  have hYa_hyp : ∀ k ≤ n, norm2 (matApp (scheduleLiftDerivIter X₀.label.scale X₀.label.schedule i₀ (n - k) z₀_adj) X₀.Y) ≤ K_b := fun k hkn => by
    have h1 := hYa_0 k hkn
    rw [← hX₀_enc, codeShift_encode] at h1
    have hcoc := (shiftDate_nat_fields X₀ z₀_adj
      (by rw [hproj_z₀_adj, hz₀, ← hX₀_enc]; rfl) (n - k)).2.2.2.2
    change norm2 (LabeledCrossing.stepFwd^[n - k] X₀).Y ≤ _ at h1
    rwa [hcoc] at h1
  have hcb := hcurve_boot X_n χ₀_e hXn_enc hXn_reg
  have hu_boot : ∀ m : ℕ, m ≤ J →
      norm2 (u m - scheduleLiftIter X₀.label.scale X₀.label.schedule i₀ (n - m) z₀_adj) + norm2 (U m) ≤
        C_u * Real.exp (-(86 / 100) * χ₀ * (m : ℝ)) := fun m hmJ => by
    rw [← hΓ0_eq m (hmJ.trans hJn)]
    dsimp only [u, U]
    have hsub : swap2 (C_rev.Γ m t) - swap2 (C_rev.Γ m 0) = swap2 (C_rev.Γ m t - C_rev.Γ m 0) := by
      ext <;> simp [swap2]
    rw [hsub, norm2_swap2, norm2_swap2]
    exact hcb.1 m hmJ
  have hu_tail :
      let X_J := δ • matApp (scheduleLiftDerivIter X₀.label.scale X₀.label.schedule i₀ (n - J) z₀_adj) X₀.E
      norm2 (u J - scheduleLiftIter X₀.label.scale X₀.label.schedule i₀ (n - J) z₀_adj - t • X_J) +
        norm2 (U J - X_J) ≤
        C_u2 * Real.exp (-(1718 / 1000) * χ₀ * (J : ℝ)) := by
    intro X_J
    have hXJ_eq : swap2 (matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
        X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) = X_J := by
      have h1 : swap2 (matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
          X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) =
          scheduleVecPast X_n.label.scale X_n.label.schedule X_n.point.1.val w_n X_n.E J := by
        rw [show C_rev.Γ 0 0 = swap2 w_n by simp [w_n]]
        exact scheduleLiftDerivIter_revSheet_swap2 X_n.label.scale X_n.label.schedule X_n.point.1 w_n X_n.E J
      have h2 : scheduleVecPast X_n.label.scale X_n.label.schedule X_n.point.1.val w_n X_n.E J =
          (X_n.shiftDate (-(J : ℤ))).E := by
        have hcoc_rev := (shiftDate_nat_fields X_rev (C_rev.Γ 0 0)
          (by rw [C_rev.base]; exact radianLiftProj_torusCanonLift _) J).2.2.2.2
        rw [← h1, ← hcoc_rev]
        have hrev_sh : ∀ m : ℕ, (LabeledCrossing.stepFwd^[m] X_rev).Y =
            swap2 (X_n.shiftDate (-(m : ℤ))).E := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm =>
            have hstep_n : X_n.shiftDate (-((m + 1 : ℕ) : ℤ)) = (X_n.shiftDate (-(m : ℤ))).stepBwd := by
              rw [show -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) by omega, shiftDate_add_crossing]; rfl
            have hlbl_fwd : (LabeledCrossing.stepFwd^[m] X_rev).label = X_n.label := by
              have := (shiftDate_nat_fields X_rev (C_rev.Γ 0 0)
                (by rw [C_rev.base]; exact radianLiftProj_torusCanonLift _) m).1
              exact this
            have hlbl_bwd : (X_n.shiftDate (-(m : ℤ))).label = X_n.label := by
              have hb : ∀ r : ℕ, (LabeledCrossing.stepBwd^[r] X_n).label = X_n.label := fun r => by
                induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply']; exact ih
              cases m with
              | zero => rfl
              | succ r => exact hb (r + 1)
            have hpt_rev : ∀ (W₁ W₂ : LabeledCrossing γ) (h1 : W₁.label = X_n.label) (h2 : W₂.label = X_n.label),
                W₁.point.1.val = (W₂.point.1.val + X_n.label.schedule.period - 1) % X_n.label.schedule.period ∧
                W₁.point.2 = (W₂.point.2.2, W₂.point.2.1) →
                matApp (scheduleDerivMat W₁.label.scale W₁.label.schedule W₁.point) (swap2 W₂.E) =
                  swap2 (matApp (scheduleInvDerivMat W₂.label.scale W₂.label.schedule W₂.point) W₂.E) := by
              rintro ⟨L1, pt1, E1, Y1, b1⟩ ⟨L2, pt2, E2, Y2, b2⟩ h1 h2 ⟨hpi, hpp⟩
              dsimp only at h1 h2 hpi hpp ⊢
              subst h1; subst h2
              have hpt : pt1 = scheduleRev X_n.label.schedule pt2 := Prod.ext (Fin.ext hpi) hpp
              rw [hpt]
              have hM := scheduleDerivMat_scheduleRev X_n.label.scale X_n.label.schedule pt2
              have hM' : scheduleDerivMat X_n.label.scale X_n.label.schedule (scheduleRev X_n.label.schedule pt2) =
                  swap2Mat * scheduleInvDerivMat X_n.label.scale X_n.label.schedule pt2 * swap2Mat := by
                rw [← hM]; simp only [swap2Mat_mul_self, ← Matrix.mul_assoc, one_mul]
                simp only [Matrix.mul_assoc, swap2Mat_mul_self, mul_one]
              rw [hM', matApp_mul, matApp_mul, matApp_swap2Mat, matApp_swap2Mat, swap2_swap2]
            have hpt_rel : ∀ k : ℕ,
                (LabeledCrossing.stepFwd^[k] X_rev).point.1.val =
                  ((X_n.shiftDate (-(k : ℤ))).point.1.val + X_n.label.schedule.period - 1) % X_n.label.schedule.period ∧
                (LabeledCrossing.stepFwd^[k] X_rev).point.2 =
                  ((X_n.shiftDate (-(k : ℤ))).point.2.2, (X_n.shiftDate (-(k : ℤ))).point.2.1) := fun k => by
              induction k with
              | zero => exact ⟨rfl, rfl⟩
              | succ k ihk =>
                have hs_n : X_n.shiftDate (-((k + 1 : ℕ) : ℤ)) = (X_n.shiftDate (-(k : ℤ))).stepBwd := by
                  rw [show -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) by omega, shiftDate_add_crossing]; rfl
                rw [Function.iterate_succ_apply', hs_n]
                have hl1 : (LabeledCrossing.stepFwd^[k] X_rev).label = X_n.label :=
                  (shiftDate_nat_fields X_rev (C_rev.Γ 0 0)
                    (by rw [C_rev.base]; exact radianLiftProj_torusCanonLift _) k).1
                have hl2 : (X_n.shiftDate (-(k : ℤ))).label = X_n.label := by
                  have hb : ∀ r : ℕ, (LabeledCrossing.stepBwd^[r] X_n).label = X_n.label := fun r => by
                    induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply']; exact ih
                  cases k with | zero => rfl | succ r => exact hb (r + 1)
                rcases hU1 : LabeledCrossing.stepFwd^[k] X_rev with ⟨L1, pt1, E1, Y1, b1⟩
                rcases hU2 : X_n.shiftDate (-(k : ℤ)) with ⟨L2, pt2, E2, Y2, b2⟩
                rw [hU1] at hl1 ihk; rw [hU2] at hl2 ihk
                dsimp only at hl1 hl2 ihk ⊢
                subst hl1; subst hl2
                have hpt_eq : pt1 = scheduleRev X_n.label.schedule pt2 := Prod.ext (Fin.ext ihk.1) ihk.2
                change (scheduleMap X_n.label.scale X_n.label.schedule pt1).1.val = _ ∧
                  (scheduleMap X_n.label.scale X_n.label.schedule pt1).2 = _
                rw [hpt_eq, ← scheduleRev_scheduleInvMap X_n.label.scale X_n.label.schedule pt2]
                exact ⟨rfl, rfl⟩
            rw [Function.iterate_succ_apply', hstep_n]
            change matApp (scheduleDerivMat (LabeledCrossing.stepFwd^[m] X_rev).label.scale
              (LabeledCrossing.stepFwd^[m] X_rev).label.schedule (LabeledCrossing.stepFwd^[m] X_rev).point)
              (LabeledCrossing.stepFwd^[m] X_rev).Y =
              swap2 (matApp (scheduleInvDerivMat (X_n.shiftDate (-(m : ℤ))).label.scale
                (X_n.shiftDate (-(m : ℤ))).label.schedule (X_n.shiftDate (-(m : ℤ))).point)
                (X_n.shiftDate (-(m : ℤ))).E)
            rw [ihm]
            exact hpt_rev _ _ hlbl_fwd hlbl_bwd (hpt_rel m)
        rw [hrev_sh J, swap2_swap2]
      have h3 : (X_n.shiftDate (-(J : ℤ))).E = X_J := by
        have hadd : X_n.shiftDate (-(J : ℤ)) = (X₀.heightShift r).shiftDate ((n - J : ℕ) : ℤ) := by
          dsimp only [X_n]; rw [← shiftDate_add_crossing]; congr 1; omega
        have hcoc := (shiftDate_nat_fields (X₀.heightShift r) z₀_adj
          (by rw [hproj_z₀_adj, hz₀, ← hX₀_enc]; rfl) (n - J)).2.2.2.1
        rw [hadd]
        change (LabeledCrossing.stepFwd^[n - J] (X₀.heightShift r)).E = _
        rw [hcoc]
        simp only [LabeledCrossing.heightShift, matApp_smul]; rfl
      rw [h1, h2, h3]
    rw [← hΓ0_eq J hJn, ← hXJ_eq]
    dsimp only [u, U]
    have hsub1 : swap2 (C_rev.Γ J t) - swap2 (C_rev.Γ J 0) -
        t • swap2 (matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
          X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) =
        swap2 (C_rev.Γ J t - C_rev.Γ J 0 -
          t • matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
            X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) := by ext <;> simp [swap2]
    have hsub2 : swap2 (deriv (C_rev.Γ J) t) -
        swap2 (matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
          X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) =
        swap2 (deriv (C_rev.Γ J) t -
          matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule
            X_rev.point.1.val J (C_rev.Γ 0 0)) X_rev.Y) := by ext <;> simp [swap2]
    rw [hsub1, hsub2, norm2_swap2, norm2_swap2]
    exact hcb.2
  have hmain := reverse_taylor_to_canonical_endpoint (z₀ := z₀_adj) (z'₀ := z'₀_adj)
    (E₀ := X₀.E) (Y₀ := X₀.Y) (E'₀ := X'₀.E) (u := u) (U := U)
    (n := n) (J := J) (j₁ := j₁) (δ := δ) (t := t) (d₀ := X₀.label.multiplier)
    (χ₀ := χ₀) (K_b := K_b) (K_init := K_init) (K_δ := K_δ) (C_u := C_u) (C_u2 := C_u2) (ε := ε)
    X₀.label.scale_pos hMd_ge hd hδ_pos hχ₀ hKb hKinit hKδ hCu hCu2 hε_nn hε_le hj₁J hJn
    X₀.bracket_one (by simpa [← hX₀_enc, LabeledCrossing.encode] using hE0) hδ_le
    hX_hyp hYm_hyp hYa_hyp
    (by rw [hdiff_adj]; simpa [← hX₀_enc, LabeledCrossing.encode] using hD_init)
    (by simpa [← hX₀_enc, ← hX'₀_enc, LabeledCrossing.encode] using hE_init)
    hu_step hU_step hu_boot hu_tail hj₁_small₁ hj₁_small₂
  -- Match `projPE c'_align` and `projPE (unstableShiftRaw γ t c_n)` with `(scheduleLiftIter ... z'₀_adj, X' 0)` and `(u 0, U 0)`
  have hX'_align : c'_align = ((X'₀.heightShift r).shiftDate (n : ℤ)).encode := by
    dsimp only [c'_align]; rw [← hX'₀_enc, codeHeightShift_encode, codeShift_encode]
  have hidx0 : X'₀.point.1.val = X₀.point.1.val := by
    have := hidx_eq; rw [← hX₀_enc, ← hX'₀_enc] at this; exact this.symm
  have hcoc' := shiftDate_nat_fields (X'₀.heightShift r) z'₀_adj
    (by rw [radianLiftProj_add_two_pi_int, hz'₀, ← hX'₀_enc]; rfl) n
  have hpt'_eq : c'_align.2.2.2.2.1 = radianLiftProj (scheduleLiftIter X₀.label.scale X₀.label.schedule i₀ n z'₀_adj) := by
    rw [hX'_align]
    change (LabeledCrossing.stepFwd^[n] (X'₀.heightShift r)).point.2 = _
    rw [hcoc'.2.2.1]; dsimp only [LabeledCrossing.heightShift, X'₀]
    rw [hidx0]
  have hE'_eq : c'_align.2.2.2.2.2.1 =
      δ • matApp (scheduleLiftDerivIter X₀.label.scale X₀.label.schedule i₀ n z'₀_adj) X'₀.E := by
    rw [hX'_align]
    change (LabeledCrossing.stepFwd^[n] (X'₀.heightShift r)).E = _
    rw [hcoc'.2.2.2.1]; dsimp only [LabeledCrossing.heightShift, X'₀]
    rw [matApp_smul, hidx0]
  have hu_raw_eq : (unstableShiftRaw γ t c_n).2.2.2.1 = c'_align.2.2.2.1 ∧
      (unstableShiftRaw γ t c_n).2.2.2.2.1 = radianLiftProj (u 0) ∧
      (unstableShiftRaw γ t c_n).2.2.2.2.2.1 = U 0 := by
    have hidx'_n : c'_align.2.2.2.1 = X_n.point.1.val := by
      rw [hX'_align]
      change (LabeledCrossing.stepFwd^[n] (X'₀.heightShift r)).point.1.val = _
      rw [hcoc'.2.1, hXn_idx_mod]; dsimp only [LabeledCrossing.heightShift, X'₀]
      rw [hidx0]
    have hcurv : curve0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
        (torusCanonLift X_rev.point.2) X_rev.Y t = C_rev.Γ 0 t := by
      let D := mkRegularOrbitData X_rev.label.scale_pos X_rev.label.multiplier_ne_zero
        (radianLiftProj_torusCanonLift X_rev.point.2) hrev_reg X_rev.bracket_one
      exact curve0Raw_eq_Γ D t
    have hvel : vel0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
        (torusCanonLift X_rev.point.2) X_rev.Y t = deriv (C_rev.Γ 0) t := by
      let D := mkRegularOrbitData X_rev.label.scale_pos X_rev.label.multiplier_ne_zero
        (radianLiftProj_torusCanonLift X_rev.point.2) hrev_reg X_rev.bracket_one
      exact vel0Raw_eq_deriv_Γ D t
    rw [hidx'_n, ← hXn_enc]
    dsimp only [unstableShiftRaw, u, U]
    rw [← revCrossing_encode X_n]
    have hst_congr : ∀ (d : SineSchedule) (hd_eq : X_rev.label.schedule = d),
        let idx_r := X_rev.point.1.val
        let s := stableShiftRawAt d X_rev.label.scale X_rev.label.multiplier
          ⟨idx_r % d.period, Nat.mod_lt _ d.period_pos⟩ X_rev.point.2 X_rev.Y t
        (revCrossingCode s).2.2.2.1 = X_n.point.1.val ∧
        (revCrossingCode s).2.2.2.2.1 = radianLiftProj (swap2 (C_rev.Γ 0 t)) ∧
        (revCrossingCode s).2.2.2.2.2.1 = swap2 (deriv (C_rev.Γ 0) t) := by
      intro d hd_eq
      cases hd_eq
      have hmod : X_rev.point.1.val % X_rev.label.schedule.period = X_rev.point.1.val :=
        Nat.mod_eq_of_lt X_rev.point.1.isLt
      have hidx_back : ((X_rev.point.1.val % X_rev.label.schedule.period) +
          (if X_rev.label.schedule.isAlternating then 2 else 1) - 1) %
          (if X_rev.label.schedule.isAlternating then 2 else 1) = X_n.point.1.val := by
        rw [hmod]
        have hi_lt : X_n.point.1.val < X_n.label.schedule.period := X_n.point.1.isLt
        have hrv : X_rev.point.1.val = (X_n.point.1.val + X_n.label.schedule.period - 1) % X_n.label.schedule.period := rfl
        have hsc : X_rev.label.schedule = X_n.label.schedule := rfl
        rw [hrv, hsc]
        have hgen : ∀ (d₀ : SineSchedule) (iv : ℕ), iv < d₀.period →
            (((iv + d₀.period - 1) % d₀.period) + (if d₀.isAlternating then 2 else 1) - 1) %
              (if d₀.isAlternating then 2 else 1) = iv := fun d₀ iv hiv => by
          cases d₀ <;> simp [SineSchedule.isAlternating, SineSchedule.period] at hiv ⊢ <;> omega
        exact hgen X_n.label.schedule X_n.point.1.val hi_lt
      refine ⟨?_, ?_, ?_⟩
      · change (((X_rev.point.1.val % X_rev.label.schedule.period) +
          (if X_rev.label.schedule.isAlternating then 2 else 1) - 1) %
          (if X_rev.label.schedule.isAlternating then 2 else 1)) = X_n.point.1.val
        exact hidx_back
      · simp only [stableShiftRawAt, revCrossingCode, hmod, hcurv]; rfl
      · simp only [stableShiftRawAt, revCrossingCode, hmod, hvel]
    unfold stableShiftRaw
    rcases X_rev.label.valid_schedule with hs | hs
    · have hb : X_rev.encode.1 = false := by simp [LabeledCrossing.encode, hs, SineSchedule.isAlternating]
      have hif : (if X_rev.encode.1 = true then
          stableShiftRawAt (.alternating γ) X_rev.encode.2.1 X_rev.encode.2.2.1
            ⟨X_rev.encode.2.2.2.1 % (SineSchedule.alternating γ).period, Nat.mod_lt _ (SineSchedule.alternating γ).period_pos⟩
            X_rev.encode.2.2.2.2.1 X_rev.encode.2.2.2.2.2.2 t
        else
          stableShiftRawAt .constant X_rev.encode.2.1 X_rev.encode.2.2.1
            ⟨X_rev.encode.2.2.2.1 % SineSchedule.constant.period, Nat.mod_lt _ SineSchedule.constant.period_pos⟩
            X_rev.encode.2.2.2.2.1 X_rev.encode.2.2.2.2.2.2 t) =
        stableShiftRawAt .constant X_rev.label.scale X_rev.label.multiplier
          ⟨X_rev.point.1.val % SineSchedule.constant.period, Nat.mod_lt _ SineSchedule.constant.period_pos⟩
          X_rev.point.2 X_rev.Y t := by simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hif]; exact hst_congr .constant hs
    · have hb : X_rev.encode.1 = true := by simp [LabeledCrossing.encode, hs, SineSchedule.isAlternating]
      have hif : (if X_rev.encode.1 = true then
          stableShiftRawAt (.alternating γ) X_rev.encode.2.1 X_rev.encode.2.2.1
            ⟨X_rev.encode.2.2.2.1 % (SineSchedule.alternating γ).period, Nat.mod_lt _ (SineSchedule.alternating γ).period_pos⟩
            X_rev.encode.2.2.2.2.1 X_rev.encode.2.2.2.2.2.2 t
        else
          stableShiftRawAt .constant X_rev.encode.2.1 X_rev.encode.2.2.1
            ⟨X_rev.encode.2.2.2.1 % SineSchedule.constant.period, Nat.mod_lt _ SineSchedule.constant.period_pos⟩
            X_rev.encode.2.2.2.2.1 X_rev.encode.2.2.2.2.2.2 t) =
        stableShiftRawAt (.alternating γ) X_rev.label.scale X_rev.label.multiplier
          ⟨X_rev.point.1.val % (SineSchedule.alternating γ).period, Nat.mod_lt _ (SineSchedule.alternating γ).period_pos⟩
          X_rev.point.2 X_rev.Y t := by simp only [hb, ↓reduceIte]; rfl
      rw [hif]; exact hst_congr (.alternating γ) hs
  have hdist_le : dist (projPE c'_align) (projPE (unstableShiftRaw γ t c_n)) ≤
      norm2 (scheduleLiftIter X₀.label.scale X₀.label.schedule i₀ n z'₀_adj - u 0) +
      norm2 (δ • matApp (scheduleLiftDerivIter X₀.label.scale X₀.label.schedule i₀ n z'₀_adj) X'₀.E - U 0) := by
    unfold projPE
    rw [Prod.dist_eq, Prod.dist_eq, hu_raw_eq.1, dist_self, max_le_iff]
    refine ⟨add_nonneg (norm2_nn_3b4a2 _) (norm2_nn_3b4a2 _), max_le ?_ ?_⟩
    · rw [hpt'_eq, hu_raw_eq.2.1]
      exact (dist_radianLiftProj_le_norm2 _ _).trans (le_add_of_nonneg_right (norm2_nn_3b4a2 _))
    · rw [hE'_eq, hu_raw_eq.2.2]
      exact (dist_pair_le_norm2 _ _).trans (le_add_of_nonneg_left (norm2_nn_3b4a2 _))
  exact hdist_le.trans (by simpa only [Nat.sub_zero] using hmain)

end SmallParameterStandardMap.Rigidity.R11
