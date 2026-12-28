module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b2a_DiagonalMontel

@[expose] public section

/-!
# R22 Step 2b2b2b1a: Arm Uniqueness, Past Extension, Inward Derivative Limit & Height Minima

Establishes the foundational arm-uniqueness and inward-limit lemmas for `R22` L99–107:
1. `eqOn_ball_of_arm_recurrence`: identity-theorem uniqueness on `ball 0 R` for any two
   holomorphic arm families satisfying the exact `centeredSectionLiftStep` recurrence from `J_peak`.
2. `extendCurvePast` & `scheduleLiftDerivIter_eq_cocycleProdGen`: real-analytic past extension
   via `scheduleLiftInv` and lifted-vs-projected Jacobian cocycle equality.
3. `inwardFrame`, `inwardLimTriple_eq_scheduleLiftIter`, and `returnDeriv_inward_tendsto`:
   `transferMat ... o_ext (inwardDate j) → B_in * DF^j * B_in⁻¹`.
4. `iterated_height_minimum_asymp`: `R22` L101 iterated height-minimum lower bound.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Identity-Theorem Uniqueness of Glued Holomorphic Arms -/

private lemma eqOn_ball_of_eventuallyEq_zero {f g : ℂ → ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (heq : f =ᶠ[𝓝 (0 : ℂ)] g) : EqOn f g (ball (0 : ℂ) R) := by
  have hfreq1 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (f w).1 = (g w).1 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU heq)
    have hmem : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    exact ⟨((ε / 2 : ℝ) : ℂ), (hball hmem).1, congrArg Prod.fst (hball hmem).2,
      Complex.ofReal_ne_zero.mpr (half_pos hε).ne'⟩
  have hfreq2 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (f w).2 = (g w).2 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU heq)
    have hmem : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    exact ⟨((ε / 2 : ℝ) : ℂ), (hball hmem).1, congrArg Prod.snd (hball hmem).2,
      Complex.ofReal_ne_zero.mpr (half_pos hε).ne'⟩
  have hf1 : AnalyticOnNhd ℂ (fun w => (f w).1) (ball (0 : ℂ) R) :=
    (differentiable_fst.comp_differentiableOn hf).analyticOnNhd isOpen_ball
  have hg1 : AnalyticOnNhd ℂ (fun w => (g w).1) (ball (0 : ℂ) R) :=
    (differentiable_fst.comp_differentiableOn hg).analyticOnNhd isOpen_ball
  have hf2 : AnalyticOnNhd ℂ (fun w => (f w).2) (ball (0 : ℂ) R) :=
    (differentiable_snd.comp_differentiableOn hf).analyticOnNhd isOpen_ball
  have hg2 : AnalyticOnNhd ℂ (fun w => (g w).2) (ball (0 : ℂ) R) :=
    (differentiable_snd.comp_differentiableOn hg).analyticOnNhd isOpen_ball
  have hpc : IsPreconnected (ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have h1 := hf1.eqOn_of_preconnected_of_frequently_eq hg1 hpc (mem_ball_self hR) hfreq1
  have h2 := hf2.eqOn_of_preconnected_of_frequently_eq hg2 hpc (mem_ball_self hR) hfreq2
  intro w hw; exact Prod.ext (h1 hw) (h2 hw)

/-- Any two holomorphic curve families `f, g : ℤ → ℂ → ℂ × ℂ` on `ball 0 R` vanishing at `0`,
agreeing at `J_peak`, and satisfying the exact one-step `centeredSectionLiftStep` recurrence along
the arm from `J_peak` to `o_ext` agree identically on `ball 0 R` at every arm date. -/
lemma eqOn_ball_of_arm_recurrence {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ} {orb : ℤ → Torus}
    {o_ext : ℤ} {inwardFwd : Bool} {armLen : ℕ} {R : ℝ} (hR : 0 < R)
    {f g : ℤ → ℂ → ℂ × ℂ}
    (hstep_inj : ∀ j < armLen,
      let t := if inwardFwd then inwardDate o_ext true j else inwardDate o_ext false (j + 1)
      ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
        ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
        centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂)
    (hpeak : ∀ w ∈ ball (0 : ℂ) R,
      f (inwardDate o_ext inwardFwd armLen) w = g (inwardDate o_ext inwardFwd armLen) w)
    (hf_diff : ∀ j ≤ armLen, DifferentiableOn ℂ (f (inwardDate o_ext inwardFwd j)) (ball (0 : ℂ) R))
    (hg_diff : ∀ j ≤ armLen, DifferentiableOn ℂ (g (inwardDate o_ext inwardFwd j)) (ball (0 : ℂ) R))
    (hf0 : ∀ j ≤ armLen, f (inwardDate o_ext inwardFwd j) 0 = (0, 0))
    (hg0 : ∀ j ≤ armLen, g (inwardDate o_ext inwardFwd j) 0 = (0, 0))
    (hf_rec : ∀ j < armLen, ∀ w ∈ ball (0 : ℂ) R,
      if inwardFwd then
        centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (f (inwardDate o_ext true j) w) =
          f (inwardDate o_ext true (j + 1)) w
      else
        f (inwardDate o_ext false j) w =
          centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))) (f (inwardDate o_ext false (j + 1)) w))
    (hg_rec : ∀ j < armLen, ∀ w ∈ ball (0 : ℂ) R,
      if inwardFwd then
        centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (g (inwardDate o_ext true j) w) =
          g (inwardDate o_ext true (j + 1)) w
      else
        g (inwardDate o_ext false j) w =
          centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))) (g (inwardDate o_ext false (j + 1)) w)) :
    ∀ j ≤ armLen, ∀ w ∈ ball (0 : ℂ) R,
      f (inwardDate o_ext inwardFwd j) w = g (inwardDate o_ext inwardFwd j) w := by
  have hind : ∀ d ≤ armLen, ∀ w ∈ ball (0 : ℂ) R,
      f (inwardDate o_ext inwardFwd (armLen - d)) w = g (inwardDate o_ext inwardFwd (armLen - d)) w := by
    intro d; induction d with
    | zero => intro _ w hw; simpa using hpeak w hw
    | succ d ih =>
      intro hd
      set j := armLen - (d + 1)
      have hj : j < armLen := by omega
      have hj1 : j + 1 = armLen - d := by omega
      have hnext : ∀ w ∈ ball (0 : ℂ) R,
          f (inwardDate o_ext inwardFwd (j + 1)) w = g (inwardDate o_ext inwardFwd (j + 1)) w := by
        rw [hj1]; exact ih (by omega)
      cases inwardFwd
      · intro w hw
        have h1 := hf_rec j hj w hw; have h2 := hg_rec j hj w hw
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [h1, h2, hnext w hw]
      · obtain ⟨r₂, hr₂, hinj⟩ := hstep_inj j hj
        simp only [↓reduceIte] at hinj
        have hfc : ContinuousAt (f (inwardDate o_ext true j)) 0 :=
          ((hf_diff j hj.le).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
        have hgc : ContinuousAt (g (inwardDate o_ext true j)) 0 :=
          ((hg_diff j hj.le).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
        have hU_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } :=
          isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
            ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
        have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } := by
          simp [sq_pos_of_pos hr₂]
        have hf_ev := hfc.eventually (hf0 j hj.le ▸ hU_open.mem_nhds h0_mem)
        have hg_ev := hgc.eventually (hg0 j hj.le ▸ hU_open.mem_nhds h0_mem)
        have heq_nhds : f (inwardDate o_ext true j) =ᶠ[𝓝 (0 : ℂ)] g (inwardDate o_ext true j) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), hf_ev, hg_ev] with w hw hfU hgU
          have h1 := hf_rec j hj w hw; have h2 := hg_rec j hj w hw
          simp only [↓reduceIte] at h1 h2
          exact hinj _ _ hfU hgU (by rw [h1, h2, hnext w hw])
        exact eqOn_ball_of_eventuallyEq_zero hR (hf_diff j hj.le) (hg_diff j hj.le) heq_nhds
  intro j hj w hw
  have h := hind (armLen - j) (Nat.sub_le armLen j) w hw
  rwa [Nat.sub_sub_self hj] at h

/-! ## 2. Real-Analytic Past Extension & Schedule Lift Lemmas -/

lemma scheduleLift_right_inv (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d j (scheduleLiftInv A d j w) = w := by
  ext <;> simp [scheduleLift, scheduleLiftInv]

lemma analyticOnNhd_scheduleLiftInv (A : ℝ) (d : SineSchedule) (j : ℤ) :
    AnalyticOnNhd ℝ (scheduleLiftInv A d j) univ := by
  unfold scheduleLiftInv
  have h1 : AnalyticOnNhd ℝ (fun w : ℝ × ℝ => w.2) univ := analyticOnNhd_snd
  have h2 : AnalyticOnNhd ℝ (fun w : ℝ × ℝ => 2 * w.2 + A * d.entry j.natAbs * Real.sin w.2 - w.1) univ :=
    ((analyticOnNhd_const.mul analyticOnNhd_snd).add
      (analyticOnNhd_const.mul (Real.analyticOnNhd_sin.comp analyticOnNhd_snd (mapsTo_univ _ _)))).sub
      analyticOnNhd_fst
  intro w _
  exact (h1 w (mem_univ _)).prod (h2 w (mem_univ _))

/-- Extends a forward real-analytic curve `Γ_nat : ℕ → ℝ → ℝ × ℝ` to `ℤ → ℝ → ℝ × ℝ` by iterating
`scheduleLiftInv` on negative dates. -/
def extendCurvePast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (Γ_nat : ℕ → ℝ → ℝ × ℝ) :
    ℤ → ℝ → ℝ × ℝ
  | Int.ofNat n, t => Γ_nat n t
  | Int.negSucc k, t => scheduleLiftPast A d i₀ (k + 1) (Γ_nat 0 t)

lemma analyticOnNhd_extendCurvePast (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    {Γ_nat : ℕ → ℝ → ℝ × ℝ} (han : ∀ n : ℕ, AnalyticOnNhd ℝ (Γ_nat n) univ) :
    ∀ i : ℤ, AnalyticOnNhd ℝ (extendCurvePast A d i₀ Γ_nat i) univ := by
  have hpast : ∀ k : ℕ, AnalyticOnNhd ℝ (fun t => scheduleLiftPast A d i₀ k (Γ_nat 0 t)) univ := by
    intro k; induction k with
    | zero => exact han 0
    | succ k ih => exact (analyticOnNhd_scheduleLiftInv A d _).comp ih (mapsTo_univ _ _)
  intro i; cases i with
  | ofNat n => exact han n
  | negSucc k => exact hpast (k + 1)

lemma transport_extendCurvePast (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    {Γ_nat : ℕ → ℝ → ℝ × ℝ}
    (htr : ∀ n : ℕ, ∀ t : ℝ, Γ_nat (n + 1) t = scheduleLift A d (i₀ + n) (Γ_nat n t)) :
    ∀ (i : ℤ) (t : ℝ),
      extendCurvePast A d i₀ Γ_nat (i + 1) t =
        scheduleLift A d (i₀ + i) (extendCurvePast A d i₀ Γ_nat i t) := by
  intro i t; cases i with
  | ofNat n => exact htr n t
  | negSucc k =>
    cases k with
    | zero =>
      change Γ_nat 0 t = scheduleLift A d (i₀ + -1) (scheduleLiftInv A d (i₀ - 1) (Γ_nat 0 t))
      rw [show i₀ + (-1 : ℤ) = i₀ - 1 by ring, scheduleLift_right_inv]
    | succ k =>
      change scheduleLiftPast A d i₀ (k + 1) (Γ_nat 0 t) =
        scheduleLift A d (i₀ + Int.negSucc (k + 1))
          (scheduleLiftInv A d (i₀ - ((k + 2 : ℕ) : ℤ)) (scheduleLiftPast A d i₀ (k + 1) (Γ_nat 0 t)))
      have heq : i₀ + Int.negSucc (k + 1) = i₀ - ((k + 2 : ℕ) : ℤ) := by omega
      rw [heq, scheduleLift_right_inv]

lemma scheduleLiftDeriv_det (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d i z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma scheduleLiftDerivIter_det (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (z : ℝ × ℝ) :
    (scheduleLiftDerivIter A d i₀ n z).det = 1 := by
  induction n with
  | zero => simp [scheduleLiftDerivIter]
  | succ n ih => rw [scheduleLiftDerivIter, Matrix.det_mul, scheduleLiftDeriv_det, ih, one_mul]

private lemma scheduleEntry_mod (d : SineSchedule) (n : ℕ) : d.entry (n % d.period) = d.entry n := by
  cases d with
  | constant => rfl
  | alternating γ => simp [SineSchedule.entry, SineSchedule.period]

/-- Agreement of lifted Jacobian cocycle `scheduleLiftDerivIter` with projected `cocycleProdGen`. -/
lemma scheduleLiftDerivIter_eq_cocycleProdGen (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z_lift : ℝ × ℝ) :
    ∀ n : ℕ,
      (((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift)).1.val = (i₀.val + n) % d.period ∧
       ((scheduleMap A d)^[n] (i₀, radianLiftProj z_lift)).2 =
         radianLiftProj (scheduleLiftIter A d (i₀.val : ℤ) n z_lift)) ∧
      scheduleLiftDerivIter A d (i₀.val : ℤ) n z_lift =
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj z_lift) n := by
  intro n
  induction n with
  | zero => refine ⟨⟨by simp [Nat.mod_eq_of_lt i₀.2], rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨⟨hidx, hpt⟩, hmat⟩ := ih
    rw [Function.iterate_succ_apply', scheduleLiftIter, scheduleLiftDerivIter, cocycleProdGen]
    set w := (scheduleMap A d)^[n] (i₀, radianLiftProj z_lift)
    set z_n := scheduleLiftIter A d (i₀.val : ℤ) n z_lift
    have hna : ((i₀.val : ℤ) + (n : ℤ)).natAbs = i₀.val + n := by omega
    have hent : d.entry w.1.val = d.entry ((i₀.val : ℤ) + (n : ℤ)).natAbs := by
      rw [hidx, hna, scheduleEntry_mod]
    have hcos : cosRad w.2.1 = Real.cos z_n.1 := by
      have h1 : w.2.1 = (z_n.1 : RadianCircle) := congrArg Prod.fst hpt
      rw [h1]; exact Real.cos_periodic.lift_coe z_n.1
    have hsin : sineRad w.2.1 = Real.sin z_n.1 := by
      have h1 : w.2.1 = (z_n.1 : RadianCircle) := congrArg Prod.fst hpt
      rw [h1]; exact Real.sin_periodic.lift_coe z_n.1
    have hdm : scheduleDerivMat A d w = scheduleLiftDeriv A d ((i₀.val : ℤ) + n) z_n := by
      unfold scheduleDerivMat scheduleLiftDeriv; rw [hent, hcos]
    refine ⟨⟨?_, ?_⟩, by rw [hdm, hmat]⟩
    · simp only [scheduleMap, hidx]; rw [Nat.mod_add_mod, add_assoc]
    · have h1 : w.2.1 = (z_n.1 : RadianCircle) := congrArg Prod.fst hpt
      have h2 : w.2.2 = (z_n.2 : RadianCircle) := congrArg Prod.snd hpt
      ext
      · dsimp only [scheduleMap, scheduleLift, radianLiftProj]
        rw [hsin, h1, h2, hent, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
          ← QuotientAddGroup.mk_add]
        congr 1; ring
      · exact h1

/-! ## 3. Limiting Fast Triple, `returnDeriv` Limit & Iterated Height Minimum -/

/-- The frame matrix `B_in` mapping angle coordinates `(q, p)` to physical coordinates `(x, w)`. -/
def inwardFrame (s₀ : ℝ) (inwardFwd : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if inwardFwd then actionFrame s₀ else actionFrame s₀ * reversalFrame

lemma inwardFrame_det_ne_zero {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (inwardFwd : Bool) :
    (inwardFrame s₀ inwardFwd).det ≠ 0 := by
  unfold inwardFrame; split_ifs
  · exact actionFrame_det_ne_zero hs₀
  · rw [Matrix.det_mul, reversalFrame_det]; exact mul_ne_zero (actionFrame_det_ne_zero hs₀) (by norm_num)

lemma inwardLimTriple_eq_scheduleLiftIter {D_plus D_minus s₀ A : ℝ} {d : SineSchedule}
    {inwardFwd i₀ : Bool} {q₀ p₀ : ℝ} {i_sched : ℤ}
    (hK : ∀ j : ℕ, A * d.entry (i_sched + j).natAbs =
      2 * Real.pi * (sheetD D_plus D_minus
        (inwardLimTriple D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ (if inwardFwd then j else j + 1)).1 / |s₀|)) :
    let z_lift := if inwardFwd then (q₀, p₀) else matApp reversalFrame (q₀, p₀)
    ∀ j : ℕ,
      ((inwardLimTriple D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j).2.1,
       (inwardLimTriple D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j).2.2) =
      if inwardFwd then scheduleLiftIter A d i_sched j z_lift
      else matApp reversalFrame (scheduleLiftIter A d i_sched j z_lift) := by
  intro z_lift j
  induction j with
  | zero =>
    cases inwardFwd
    · simp only [inwardLimTriple, scheduleLiftIter, Bool.false_eq_true, ↓reduceIte, z_lift]
      rw [← matApp_mul, reversalFrame_mul_self, matApp_one]
    · simp [inwardLimTriple, scheduleLiftIter, z_lift]
  | succ j ih =>
    cases inwardFwd
    · simp only [inwardLimTriple, Bool.false_eq_true, ↓reduceIte, scheduleLiftIter] at ih ⊢
      have hKj := hK j
      simp only [Bool.false_eq_true, ↓reduceIte, inwardLimTriple] at hKj
      have hq : (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ j).2.1 =
          -(scheduleLiftIter A d i_sched j z_lift).2 := by
        have := congrArg Prod.fst ih; simpa [matApp, reversalFrame] using this
      have hp : (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ j).2.2 =
          -(scheduleLiftIter A d i_sched j z_lift).1 := by
        have := congrArg Prod.snd ih; simpa [matApp, reversalFrame] using this
      ext
      · simp [matApp, reversalFrame, scheduleLift, hp]
      · simp only [matApp, reversalFrame, scheduleLift, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hq, hp, ← hKj, Real.sin_neg]
        ring
    · simp only [inwardLimTriple, ↓reduceIte, scheduleLiftIter] at ih ⊢
      have hKj := hK j; simp only [↓reduceIte] at hKj
      have hq : (inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j).2.1 =
          (scheduleLiftIter A d i_sched j z_lift).1 := congrArg Prod.fst ih
      have hp : (inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j).2.2 =
          (scheduleLiftIter A d i_sched j z_lift).2 := congrArg Prod.snd ih
      ext
      · simp [scheduleLift, hq, hp, ← hKj]; ring
      · simp [scheduleLift, hq]

/-- Complex derivative of `limitingCenteredPhysicalStep` at `(0, 0)` equals
`actionFrame s₀ * scheduleLiftDeriv A d idx (q, p) * (actionFrame s₀)⁻¹`. -/
lemma fderiv_limitingCenteredPhysicalStep_zero {D_plus D_minus s₀ A : ℝ} {d : SineSchedule}
    {sh : Bool} {idx : ℤ} {q p : ℝ} (_hs₀ : s₀ ≠ 0)
    (hK : A * d.entry idx.natAbs = 2 * Real.pi * (sheetD D_plus D_minus sh / |s₀|)) (w : ℂ × ℂ) :
    fderiv ℂ (limitingCenteredPhysicalStep D_plus D_minus s₀ sh q p) (0, 0) w =
      matAppComplex (actionFrame s₀ * scheduleLiftDeriv A d idx (q, p) * (actionFrame s₀)⁻¹) w := by
  let B := actionFrame s₀
  let L_mat : Matrix (Fin 2) (Fin 2) ℝ := B * scheduleLiftDeriv A d idx (q, p) * B⁻¹
  let B_clm (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ((M 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (M 0 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((M 1 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (M 1 1 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hBclm : ∀ M v, B_clm M v = matAppComplex M v := fun M v => by ext <;> simp [B_clm, matAppComplex]
  suffices hfd : HasFDerivAt (limitingCenteredPhysicalStep D_plus D_minus s₀ sh q p) (B_clm L_mat) (0, 0) by
    rw [hfd.fderiv, hBclm]
  let g_mid : ℂ × ℂ → ℂ × ℂ := fun u =>
    let base := limitingComplexStep D_plus D_minus s₀ sh ((q : ℂ), (p : ℂ))
    let shifted := limitingComplexStep D_plus D_minus s₀ sh ((q : ℂ) + u.1, (p : ℂ) + u.2)
    (shifted.1 - base.1, shifted.2 - base.2)
  have hmid_fd : HasFDerivAt g_mid (B_clm (scheduleLiftDeriv A d idx (q, p))) (0, 0) := by
    have hsin : HasFDerivAt (fun u : ℂ × ℂ => Complex.sin ((q : ℂ) + u.1))
        ((Complex.cos (q : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) (0, 0) := by
      have h1 : HasFDerivAt (fun u : ℂ × ℂ => (q : ℂ) + u.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0, 0) :=
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).const_add (q : ℂ)
      have h2 := (Complex.hasDerivAt_sin ((q : ℂ) + (0 : ℂ))).comp_hasFDerivAt ((0 : ℂ), (0 : ℂ)) h1
      simpa only [Function.comp_def, add_zero] using h2
    have hK_c : ((2 : ℂ) * (Real.pi : ℂ) * ((sheetD D_plus D_minus sh : ℂ) / ((|s₀| : ℝ) : ℂ))) =
        ((A * d.entry idx.natAbs : ℝ) : ℂ) := by rw [hK]; push_cast; rfl
    have h1 : HasFDerivAt (fun u : ℂ × ℂ => (g_mid u).1)
        (((2 + A * d.entry idx.natAbs * Real.cos q : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          ((-1 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
      have hfn : (fun u : ℂ × ℂ => (g_mid u).1) = fun u =>
          2 * u.1 - u.2 + ((A * d.entry idx.natAbs : ℝ) : ℂ) * (Complex.sin ((q : ℂ) + u.1) - Complex.sin (q : ℂ)) := by
        funext u; dsimp only [g_mid, limitingComplexStep]; rw [hK_c]; ring
      rw [hfn]
      have hd := (((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul (2 : ℂ)).sub
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt).add
        ((hsin.sub (hasFDerivAt_const (Complex.sin (q : ℂ)) ((0 : ℂ), (0 : ℂ)))).const_mul ((A * d.entry idx.natAbs : ℝ) : ℂ))
      convert hd using 1
      · funext u; simp
      · exact ContinuousLinearMap.ext fun v => by simp [Complex.ofReal_cos]; ring
    have h2 : HasFDerivAt (fun u : ℂ × ℂ => (g_mid u).2)
        (((1 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          ((0 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
      have hfn : (fun u : ℂ × ℂ => (g_mid u).2) = ⇑(ContinuousLinearMap.fst ℂ ℂ ℂ) := by
        funext u; dsimp only [g_mid, limitingComplexStep]; simp
      rw [hfn]
      convert (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun v => by simp
    convert h1.prodMk h2 using 1
    exact ContinuousLinearMap.ext fun v => Prod.ext (by simp [B_clm, scheduleLiftDeriv])
      (by simp [B_clm, scheduleLiftDeriv])
  have hcomp_eq : limitingCenteredPhysicalStep D_plus D_minus s₀ sh q p =
      ⇑(B_clm B) ∘ g_mid ∘ ⇑(B_clm B⁻¹) := by
    funext ζ; simp [limitingCenteredPhysicalStep, g_mid, hBclm, B]
  rw [hcomp_eq]
  have hmid_fd' : HasFDerivAt g_mid (B_clm (scheduleLiftDeriv A d idx (q, p))) ((B_clm B⁻¹) (0, 0)) := by
    simpa [hBclm, matAppComplex] using hmid_fd
  have hcomp := (B_clm B).hasFDerivAt.comp ((0 : ℂ), (0 : ℂ))
    (hmid_fd'.comp ((0 : ℂ), (0 : ℂ)) (B_clm B⁻¹).hasFDerivAt)
  convert hcomp using 1
  exact ContinuousLinearMap.ext fun v => by
    simp only [ContinuousLinearMap.comp_apply, hBclm, ← matAppComplex_mul, L_mat, Matrix.mul_assoc]

private lemma reversalFrame_conj_inv_scheduleLiftDeriv (A : ℝ) (d : SineSchedule) (idx : ℤ)
    (z : ℝ × ℝ) :
    reversalFrame * (scheduleLiftDeriv A d idx z)⁻¹ * reversalFrame =
      scheduleLiftDeriv A d idx z := by
  have hdet := scheduleLiftDeriv_det A d idx z
  have hinv : (scheduleLiftDeriv A d idx z)⁻¹ =
      !![0, 1; -1, 2 + A * d.entry idx.natAbs * Real.cos z.1] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp [scheduleLiftDeriv]
  rw [hinv]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [reversalFrame, scheduleLiftDeriv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Convergence of the inward linear transfer matrix `transferMat ... o_ext (inwardDate j)` to
`B_in * scheduleLiftDerivIter A d i_sched j z_lift * B_in⁻¹` along `ConvergingExteriorSeq`. -/
lemma returnDeriv_inward_tendsto {d_plus d_minus h_mult b : ℝ → ℝ} {C A : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (S : ConvergingExteriorSeq F)
    {d : SineSchedule} {i_sched : ℤ}
    (hK : ∀ j : ℕ, A * d.entry (i_sched + j).natAbs =
      2 * Real.pi * (sheetD S.D_plus S.D_minus
        (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀
          (if S.inwardFwd then j else j + 1)).1 / |S.s₀|)) :
    let B_in := inwardFrame S.s₀ S.inwardFwd
    let z_lift := if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀)
    ∀ j : ℕ,
      Tendsto (fun n => transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
          (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd j))
        atTop (𝓝 (B_in * scheduleLiftDerivIter A d i_sched j z_lift * B_in⁻¹)) := by
  intro B_in z_lift
  have hks_nhds : Tendsto S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ S.hks_lim (Eventually.of_forall S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hfast := inward_fast_state_converges S
  have htrip := inwardLimTriple_eq_scheduleLiftIter (D_plus := S.D_plus) (D_minus := S.D_minus)
    (s₀ := S.s₀) (A := A) (d := d) (inwardFwd := S.inwardFwd) (i₀ := S.i₀) (q₀ := S.q₀) (p₀ := S.p₀)
    (i_sched := i_sched) hK
  have hdetB := actionFrame_det_ne_zero S.hs₀
  have hdetBin := inwardFrame_det_ne_zero S.hs₀ S.inwardFwd
  have hstep_lim : ∀ (j' : ℕ) (idx : ℤ) (q_p : ℝ × ℝ),
      let tr := inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j'
      (tr.2.1, tr.2.2) = q_p →
      A * d.entry idx.natAbs = 2 * Real.pi * (sheetD S.D_plus S.D_minus tr.1 / |S.s₀|) →
      Tendsto (fun n => (F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')))
        atTop (𝓝 (actionFrame S.s₀ * scheduleLiftDeriv A d idx q_p * (actionFrame S.s₀)⁻¹)) := by
    intro j' idx q_p tr hqp hKj
    obtain ⟨hsh, hs, hq, hp⟩ := hfast j'
    obtain ⟨hunif, _, hdet⟩ := centered_germ_limit_eventually F S.hks_pos S.hks_lim S.hDp S.hDm
      S.hs₀ S.hs₀_le (S.horb_good.mono fun n hn => hn _) hsh hs hq hp
    set M_lim := actionFrame S.s₀ * scheduleLiftDeriv A d idx q_p * (actionFrame S.s₀)⁻¹
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b_i => ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.mp (hunif 2 (by norm_num))) (ε / 5) (by positivity)
    filter_upwards [hks_nhds.eventually hgerms, S.horb_good, hdet 2 (by norm_num), h1] with n hg hgd hdn hε5
    have hgz := hg.2.2.2.2.2 (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) (hgd _)
    obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hfd_n := fderiv_centeredSectionLiftStep_zero F ⟨hgz.2.2.2.2.2.2.1, germFwd, hg_d, hg_eq, hg_fd⟩
    have hfd_l := fderiv_limitingCenteredPhysicalStep_zero (D_plus := S.D_plus) (D_minus := S.D_minus)
      (sh := tr.1) (q := tr.2.1) (p := tr.2.2) (idx := idx) S.hs₀ hKj
    rw [hqp] at hfd_l
    have hdiff_sub : DifferentiableOn ℂ
        (fun ζ => centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) ζ -
          limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2 ζ)
        (ball ((0 : ℂ), (0 : ℂ)) (1 + 1)) := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      exact hdn.1.sub (differentiable_limitingCenteredPhysicalStep _ _ _ _ _ _).differentiableOn
    have hbd_sub : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (1 + 1),
        ‖centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) ζ -
          limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2 ζ‖ ≤ ε / 5 := fun ζ hζ => by
      have h := hε5 ζ (by rwa [show (1 : ℝ) + 1 = 2 by norm_num] at hζ)
      rw [dist_comm, dist_eq_norm] at h; exact h.le
    have hder_bd := polydisk_fderiv_norm_le (R := 1) (ε := ε / 5) zero_lt_one (by positivity)
      hdiff_sub hbd_sub (mem_closedBall_self zero_le_one)
    have hfd_sub : fderiv ℂ
        (fun ζ => centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) ζ -
          limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2 ζ) (0, 0) =
        fderiv ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j'))) (0, 0) -
          fderiv ℂ (limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2) (0, 0) :=
      ((hdn.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).hasFDerivAt.sub
        (differentiable_limitingCenteredPhysicalStep _ _ _ _ _ _ ((0 : ℂ), (0 : ℂ))).hasFDerivAt).fderiv
    let e_vec : ℂ × ℂ := if b_i = 0 then (1, 0) else (0, 1)
    have he_norm : ‖e_vec‖ = 1 := by fin_cases b_i <;> simp [e_vec, Prod.norm_def]
    have hval_le : ‖matAppComplex ((F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) - M_lim) e_vec‖ ≤
        4 * (ε / 5) := by
      have h1' := ContinuousLinearMap.le_opNorm
        (fderiv ℂ (fun ζ => centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) ζ -
          limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2 ζ) (0, 0)) e_vec
      rw [he_norm, mul_one] at h1'
      have heq_v : (fderiv ℂ (fun ζ => centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) ζ -
            limitingCenteredPhysicalStep S.D_plus S.D_minus S.s₀ tr.1 tr.2.1 tr.2.2 ζ) (0, 0)) e_vec =
          matAppComplex ((F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) - M_lim) e_vec := by
        rw [hfd_sub, sub_apply, hfd_n, hfd_l]
        ext <;> simp [matAppComplex, M_lim] <;> ring
      rw [← heq_v]; exact h1'.trans hder_bd
    have hent_le : |(F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) a b_i - M_lim a b_i| ≤
        4 * (ε / 5) := by
      set ΔM := (F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) S.inwardFwd j')) - M_lim
      fin_cases a <;> fin_cases b_i
      · have h := (le_max_left _ _).trans ((Prod.norm_def (matAppComplex ΔM e_vec)).symm ▸ hval_le)
        simpa [ΔM, e_vec, matAppComplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
      · have h := (le_max_left _ _).trans ((Prod.norm_def (matAppComplex ΔM e_vec)).symm ▸ hval_le)
        simpa [ΔM, e_vec, matAppComplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
      · have h := (le_max_right _ _).trans ((Prod.norm_def (matAppComplex ΔM e_vec)).symm ▸ hval_le)
        simpa [ΔM, e_vec, matAppComplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
      · have h := (le_max_right _ _).trans ((Prod.norm_def (matAppComplex ΔM e_vec)).symm ▸ hval_le)
        simpa [ΔM, e_vec, matAppComplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
    rw [Real.dist_eq]; linarith
  intro j
  induction j with
  | zero =>
    have h1 : B_in * scheduleLiftDerivIter A d i_sched 0 z_lift * B_in⁻¹ = 1 := by
      rw [scheduleLiftDerivIter, mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetBin)]
    simp only [inwardDate_zero, transferMat_self, h1]; exact tendsto_const_nhds
  | succ j ih =>
    have hmul_lim : ∀ M_step : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
        Tendsto M_step atTop (𝓝 (B_in * scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) * B_in⁻¹)) →
        (∀ᶠ n in atTop, transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
            (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd (j + 1)) =
          M_step n * transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
            (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd j)) →
        Tendsto (fun n => transferMat (F.sec (S.ks n)).returnDeriv (S.orb n)
            (S.o_ext n) (inwardDate (S.o_ext n) S.inwardFwd (j + 1)))
          atTop (𝓝 (B_in * scheduleLiftDerivIter A d i_sched (j + 1) z_lift * B_in⁻¹)) := by
      intro M_step hM hrec
      have hprod := hM.mul ih
      have hlim_eq : (B_in * scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) * B_in⁻¹) *
            (B_in * scheduleLiftDerivIter A d i_sched j z_lift * B_in⁻¹) =
          B_in * scheduleLiftDerivIter A d i_sched (j + 1) z_lift * B_in⁻¹ := by
        rw [scheduleLiftDerivIter]
        have hinvL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetBin)
        calc (B_in * scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) * B_in⁻¹) *
              (B_in * scheduleLiftDerivIter A d i_sched j z_lift * B_in⁻¹)
            = B_in * scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) *
                (B_in⁻¹ * B_in) * scheduleLiftDerivIter A d i_sched j z_lift * B_in⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = B_in * (scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) *
                scheduleLiftDerivIter A d i_sched j z_lift) * B_in⁻¹ := by
              rw [hinvL, mul_one]; simp only [Matrix.mul_assoc]
      rw [hlim_eq] at hprod
      exact hprod.congr' (hrec.mono fun n hn => hn.symm)
    cases hf : S.inwardFwd
    · rw [hf] at hmul_lim
      have hz_eq : z_lift = matApp reversalFrame (S.q₀, S.p₀) := by simp [z_lift, hf]
      have hKj := hK j; simp only [hf, Bool.false_eq_true, ↓reduceIte] at hKj
      have htr1 := htrip (j + 1); simp only [hf, Bool.false_eq_true, ↓reduceIte] at htr1
      have hlim_raw := hstep_lim (j + 1) (i_sched + j)
        (matApp reversalFrame (scheduleLiftIter A d i_sched (j + 1) z_lift))
        (by rw [hz_eq]; simpa [hf] using htr1) (by simpa [hf] using hKj)
      have hcos_eq : scheduleLiftDeriv A d (i_sched + j)
            (matApp reversalFrame (scheduleLiftIter A d i_sched (j + 1) z_lift)) =
          scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) := by
        unfold scheduleLiftDeriv
        have h1 : (matApp reversalFrame (scheduleLiftIter A d i_sched (j + 1) z_lift)).1 =
            -(scheduleLiftIter A d i_sched j z_lift).1 := by
          simp [scheduleLiftIter, scheduleLift, matApp, reversalFrame]
        rw [h1, Real.cos_neg]
      rw [hcos_eq] at hlim_raw
      let inv2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
        !![M 1 1, -M 0 1; -M 1 0, M 0 0]
      have hinv2_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 → M⁻¹ = inv2 M := fun M hM => by
        rw [Matrix.inv_def, hM, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
      have hinv2_cont : Continuous inv2 := by
        refine continuous_pi fun a => continuous_pi fun b => ?_
        fin_cases a <;> fin_cases b <;> dsimp [inv2]
        · exact ((continuous_apply (1 : Fin 2) : Continuous fun v : Fin 2 → ℝ => v 1).comp
            (continuous_apply (1 : Fin 2)))
        · exact ((continuous_apply (1 : Fin 2) : Continuous fun v : Fin 2 → ℝ => v 1).comp
            (continuous_apply (0 : Fin 2))).neg
        · exact ((continuous_apply (0 : Fin 2) : Continuous fun v : Fin 2 → ℝ => v 0).comp
            (continuous_apply (1 : Fin 2))).neg
        · exact ((continuous_apply (0 : Fin 2) : Continuous fun v : Fin 2 → ℝ => v 0).comp
            (continuous_apply (0 : Fin 2)))
      have hM_det : (actionFrame S.s₀ * scheduleLiftDeriv A d (i_sched + j)
            (scheduleLiftIter A d i_sched j z_lift) * (actionFrame S.s₀)⁻¹).det = 1 := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, scheduleLiftDeriv_det, mul_one,
          mul_comm, Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.mpr hdetB)]
      have hinv_lim : Tendsto (fun n =>
            ((F.sec (S.ks n)).returnDeriv (S.orb n (inwardDate (S.o_ext n) false (j + 1))))⁻¹)
          atTop (𝓝 (B_in * scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) * B_in⁻¹)) := by
        have h1 := (hinv2_cont.tendsto _).comp hlim_raw
        rw [← hinv2_eq _ hM_det] at h1
        have hBin_eq : (actionFrame S.s₀ * scheduleLiftDeriv A d (i_sched + j)
              (scheduleLiftIter A d i_sched j z_lift) * (actionFrame S.s₀)⁻¹)⁻¹ =
            B_in * scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) * B_in⁻¹ := by
          have hBin_def : B_in = actionFrame S.s₀ * reversalFrame := by simp [B_in, inwardFrame, hf]
          have hBin_inv : B_in⁻¹ = reversalFrame * (actionFrame S.s₀)⁻¹ := by
            rw [hBin_def, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv reversalFrame_mul_self]
          rw [hBin_inv, hBin_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
            Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetB), ← Matrix.mul_assoc]
          calc actionFrame S.s₀ * (scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift))⁻¹ *
                (actionFrame S.s₀)⁻¹
              = actionFrame S.s₀ * (reversalFrame * reversalFrame) *
                  (scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift))⁻¹ *
                  (reversalFrame * reversalFrame) * (actionFrame S.s₀)⁻¹ := by
                rw [reversalFrame_mul_self, mul_one, mul_one]
            _ = actionFrame S.s₀ * reversalFrame *
                  (reversalFrame * (scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift))⁻¹ *
                    reversalFrame) * (reversalFrame * (actionFrame S.s₀)⁻¹) := by
                simp only [Matrix.mul_assoc]
            _ = actionFrame S.s₀ * reversalFrame *
                  scheduleLiftDeriv A d (i_sched + j) (scheduleLiftIter A d i_sched j z_lift) *
                  (reversalFrame * (actionFrame S.s₀)⁻¹) := by
                rw [reversalFrame_conj_inv_scheduleLiftDeriv]
        rw [hBin_eq] at h1
        refine h1.congr' ?_
        filter_upwards [hks_nhds.eventually hgerms, S.horb_good] with n hg hgd
        dsimp only [Function.comp_apply]
        rw [hf, ← hinv2_eq _ (hg.2.2.2.2.2 _ (hgd _)).2.2.2.2.1]
      refine hmul_lim _ hinv_lim ?_
      filter_upwards [hks_nhds.eventually hgerms, S.horb_good] with n hg hgd
      have hdet_all : ∀ t : ℤ, ((F.sec (S.ks n)).returnDeriv (S.orb n t)).det = 1 :=
        fun t => (hg.2.2.2.2.2 (S.orb n t) (hgd t)).2.2.2.2.1
      rw [← transferMat_comp hdet_all (S.o_ext n) (inwardDate (S.o_ext n) false j)
        (inwardDate (S.o_ext n) false (j + 1))]
      congr 1; rw [← inwardDate_succ_false (S.o_ext n) j]; simp [transferMat, forwardTransfer]
    · rw [hf] at hmul_lim
      have hz_eq : z_lift = (S.q₀, S.p₀) := by simp [z_lift, hf]
      have hKj := hK j; simp only [hf, ↓reduceIte] at hKj
      have htr := htrip j; simp only [hf, ↓reduceIte] at htr
      have hBin_def : B_in = actionFrame S.s₀ := by simp [B_in, inwardFrame, hf]
      have hlim_raw := hstep_lim j (i_sched + j) (scheduleLiftIter A d i_sched j z_lift)
        (by rw [hz_eq]; simpa [hf] using htr) (by simpa [hf] using hKj)
      rw [← hBin_def] at hlim_raw
      refine hmul_lim _ (by simpa [hf] using hlim_raw) ?_
      filter_upwards [hks_nhds.eventually hgerms, S.horb_good] with n hg hgd
      have hdet_all : ∀ t : ℤ, ((F.sec (S.ks n)).returnDeriv (S.orb n t)).det = 1 :=
        fun t => (hg.2.2.2.2.2 (S.orb n t) (hgd t)).2.2.2.2.1
      rw [← transferMat_comp hdet_all (S.o_ext n) (inwardDate (S.o_ext n) true j)
        (inwardDate (S.o_ext n) true (j + 1))]
      congr 1; rw [inwardDate_succ_true (S.o_ext n) j]; simp [transferMat, forwardTransfer]

/-- **Iterated height-minimum asymptotic (`R22` L101):**
if `H n (inwardDate j) → h_∞ j` with `h_∞ j / j → χ > 0` and heights `≤ M` occur only at
bounded inward index `k ≤ K_M`, then for any `0 < ε ≤ χ`, for all large fixed `j`, eventually
`min_{k ∈ [j, armLen n]} H n (inwardDate k) ≥ (χ - ε) * j - 1`. -/
lemma iterated_height_minimum_asymp {H : ℕ → ℤ → ℝ} {h_lim : ℕ → ℝ} {o_ext : ℕ → ℤ}
    {inwardFwd : Bool} {armLen : ℕ → ℕ} {χ ε : ℝ} (hε : 0 < ε) (hεχ : ε ≤ χ)
    (hH_lim : ∀ j : ℕ, Tendsto (fun n => H n (inwardDate (o_ext n) inwardFwd j)) atTop (𝓝 (h_lim j)))
    (hχ : Tendsto (fun j : ℕ => h_lim j / (j : ℝ)) atTop (𝓝 χ))
    (hend : ∀ M : ℝ, ∃ K_M : ℕ, ∀ᶠ n in atTop, ∀ k ≤ armLen n,
      H n (inwardDate (o_ext n) inwardFwd k) ≤ M → k ≤ K_M) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ n in atTop, ∀ k : ℕ, j ≤ k → k ≤ armLen n →
      (χ - ε) * (j : ℝ) - 1 ≤ H n (inwardDate (o_ext n) inwardFwd k) := by
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp (hχ.eventually (Ioi_mem_nhds (show χ - ε < χ by linarith)))
  refine ⟨max j₀ 1, fun j hj => ?_⟩
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hM_ev : ∀ᶠ n in atTop, H n (inwardDate (o_ext n) inwardFwd j) ≤ h_lim j + 1 :=
    (hH_lim j).eventually (Iic_mem_nhds (by linarith))
  obtain ⟨K_M, hKM⟩ := hend (h_lim j + 1)
  have hfin_ev : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc j K_M,
      h_lim k - 1 ≤ H n (inwardDate (o_ext n) inwardFwd k) := by
    rw [eventually_all_finset]; intro k _; exact (hH_lim k).eventually (Ici_mem_nhds (by linarith))
  filter_upwards [hM_ev, hKM, hfin_ev] with n hHj hK hfin k hjk hkarm
  by_cases hle : H n (inwardDate (o_ext n) inwardFwd k) ≤ h_lim j + 1
  · have hk_le : k ≤ K_M := hK k hkarm hle
    have hk_j0 : j₀ ≤ k := by omega
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hhl : (χ - ε) * (k : ℝ) ≤ h_lim k := ((lt_div_iff₀ hk_pos).mp (hj₀ k hk_j0)).le
    have hfin_k := hfin k (Finset.mem_Icc.mpr ⟨hjk, hk_le⟩)
    have hjk_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have := mul_le_mul_of_nonneg_left hjk_r (show 0 ≤ χ - ε by linarith)
    linarith
  · have hj_j0 : j₀ ≤ j := by omega
    have hjl := ((lt_div_iff₀ hj_pos).mp (hj₀ j hj_j0)).le
    linarith

end

end SmallParameterStandardMap.R22.Step2b2
