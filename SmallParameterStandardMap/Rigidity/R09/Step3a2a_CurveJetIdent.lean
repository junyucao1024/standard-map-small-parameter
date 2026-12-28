module

public import SmallParameterStandardMap.Rigidity.R09.Step3a1b_JetSeriesBounds

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a2a): Exact Identification of Canonical Curve 2nd & 3rd Taylor Coefficients

Builds on `Step3a1b_JetSeriesBounds`:
1. `analytic_hasJet2`: converts `AnalyticOnNhd ℝ f univ` into `HasJet2`.
2. `canonicalCurve_sin_step_jets`: 1-step Taylor recurrence for `(v_k, Q_k, R_k)` along `C.Γ k`.
3. `canonicalCurve_tail_decay_QR`: `cocycleStep z N 0 (Q_N) → 0` and `cocycleStep z N 0 (R_N) → 0`
   via `R23.Core`'s Cauchy derivative bound `norm_deriv_Γ_C_sub_Y_le` + `cauchy_deriv_shifted_le`.
4. `canonicalCurve_jetQuad_and_jetCub_eq`: exact identity
   `(Γ_0''(0)/2, Γ_0'''(0)/6) = (jetQuadCoeff A d z Y, jetCubCoeff A d z Y)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24
open SmallParameterStandardMap.Rigidity.CanonicalCurve

lemma analytic_hasJet2 {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) :
    HasJet2 f ⟨f 0, deriv f 0, iteratedDeriv 2 f 0 / 2⟩ := by
  have h0 : AnalyticAt ℝ f 0 := hf 0 trivial
  exact ⟨Eventually.of_forall fun t => (hf t trivial).differentiableAt,
    h0.deriv.differentiableAt, rfl, rfl, rfl⟩

private lemma iteratedDeriv_re_of_toC2 {F : ℂ → ℂ × ℂ} {f : ℝ → ℝ × ℝ}
    (hF : Differentiable ℂ F) (hre : ∀ t : ℝ, f t = re2 (F (t : ℂ))) :
    (∀ t : ℝ, deriv (fun s => (f s).1) t = (deriv F (t : ℂ)).1.re ∧
              deriv (fun s => (f s).2) t = (deriv F (t : ℂ)).2.re) ∧
    (∀ t : ℝ, deriv (deriv (fun s => (f s).1)) t = (deriv (deriv F) (t : ℂ)).1.re ∧
              deriv (deriv (fun s => (f s).2)) t = (deriv (deriv F) (t : ℂ)).2.re) ∧
    (∀ t : ℝ, deriv (deriv (deriv (fun s => (f s).1))) t = (deriv (deriv (deriv F)) (t : ℂ)).1.re ∧
              deriv (deriv (deriv (fun s => (f s).2))) t = (deriv (deriv (deriv F)) (t : ℂ)).2.re) := by
  have hstep : ∀ {G : ℂ → ℂ × ℂ} {g : ℝ → ℝ × ℝ}, Differentiable ℂ G → (∀ t : ℝ, g t = re2 (G (t : ℂ))) →
      ∀ t : ℝ, deriv (fun s => (g s).1) t = (deriv G (t : ℂ)).1.re ∧
               deriv (fun s => (g s).2) t = (deriv G (t : ℂ)).2.re := fun {G g} hG hgre t => by
    have hdG : HasDerivAt G (deriv G (t : ℂ)) (t : ℂ) := (hG (t : ℂ)).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => (G (s : ℂ)).1) (deriv G (t : ℂ)).1 t :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (t : ℂ) hdG).comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (G (s : ℂ)).2) (deriv G (t : ℂ)).2 t :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (t : ℂ) hdG).comp_ofReal
    have hf1 : (fun s : ℝ => (g s).1) = fun s : ℝ => Complex.reCLM (G (s : ℂ)).1 :=
      funext fun s => by rw [hgre s]; rfl
    have hf2 : (fun s : ℝ => (g s).2) = fun s : ℝ => Complex.reCLM (G (s : ℂ)).2 :=
      funext fun s => by rw [hgre s]; rfl
    rw [hf1, hf2]
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1).deriv,
           (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2).deriv⟩
  have h1 := hstep hF hre
  have hF1 : Differentiable ℂ (deriv F) := differentiableOn_univ.mp (hF.differentiableOn.deriv isOpen_univ)
  have h2 := hstep (g := fun t => (deriv (fun s => (f s).1) t, deriv (fun s => (f s).2) t)) hF1
    (fun t => Prod.ext (h1 t).1 (h1 t).2)
  have hF2 : Differentiable ℂ (deriv (deriv F)) := differentiableOn_univ.mp (hF1.differentiableOn.deriv isOpen_univ)
  have h3 := hstep (g := fun t => (deriv (deriv (fun s => (f s).1)) t, deriv (deriv (fun s => (f s).2)) t)) hF2
    (fun t => Prod.ext (h2 t).1 (h2 t).2)
  exact ⟨h1, h2, h3⟩

private lemma canonicalCurve_sin_step_jets {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {d₀ : ℝ}
    (hz : radianLiftProj z_lift = z.2)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀) (k : ℕ) :
    let fk1 : ℝ → ℝ := fun t => (C.Γ (k : ℤ) t).1
    let fk2 : ℝ → ℝ := fun t => (C.Γ (k : ℤ) t).2
    let gn1 : ℝ → ℝ := fun t => (C.Γ ((k + 1 : ℕ) : ℤ) t).1
    let gn2 : ℝ → ℝ := fun t => (C.Γ ((k + 1 : ℕ) : ℤ) t).2
    let vk : ℝ × ℝ := (deriv fk1 0, deriv fk2 0)
    let Qk : ℝ × ℝ := (iteratedDeriv 2 fk1 0 / 2, iteratedDeriv 2 fk2 0 / 2)
    let Rk : ℝ × ℝ := (iteratedDeriv 3 fk1 0 / 6, iteratedDeriv 3 fk2 0 / 6)
    let vk1 : ℝ × ℝ := (deriv gn1 0, deriv gn2 0)
    let Qk1 : ℝ × ℝ := (iteratedDeriv 2 gn1 0 / 2, iteratedDeriv 2 gn2 0 / 2)
    let Rk1 : ℝ × ℝ := (iteratedDeriv 3 gn1 0 / 6, iteratedDeriv 3 gn2 0 / 6)
    let zk := orbitAt A d z (k : ℤ)
    vk1 = matApp (scheduleDerivMat A d zk) vk ∧
    Qk1 = matApp (scheduleDerivMat A d zk) Qk +
      (-(1 / 2 : ℝ) * A * d.entry zk.1.val * sineRad zk.2.1 * vk.1 ^ 2, 0) ∧
    Rk1 = matApp (scheduleDerivMat A d zk) Rk +
      (-(A * d.entry zk.1.val * (sineRad zk.2.1 * vk.1 * Qk.1 + (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3)), 0) := by
  intro fk1 fk2 gn1 gn2 vk Qk Rk vk1 Qk1 Rk1 zk
  have hΓ_iter : ∀ m : ℕ, C.Γ (m : ℤ) 0 = scheduleLiftIter A d z.1.val m z_lift := fun m => by
    induction m with
    | zero => exact C.base
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega, C.transport, ih]; rfl
  have hzk_proj : radianLiftProj (C.Γ (k : ℤ) 0) = zk.2 ∧ zk.1.val = (z.1.val + k) % d.period := by
    have h1 := scheduleMap_iter_lift A d z.1 z_lift k
    have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
    have hzk_eq : zk = (scheduleMap A d)^[k] (z.1, radianLiftProj z_lift) := by
      dsimp only [zk]; rw [orbitAt_nat, ← hzeq]
    rw [h1] at hzk_eq
    rw [hΓ_iter k, hzk_eq]; exact ⟨rfl, rfl⟩
  have hcos : Real.cos (C.Γ (k : ℤ) 0).1 = cosRad zk.2.1 := by rw [← hzk_proj.1]; rfl
  have hsin : Real.sin (C.Γ (k : ℤ) 0).1 = sineRad zk.2.1 := by rw [← hzk_proj.1]; rfl
  have hent : d.entry ((z.1.val : ℤ) + (k : ℤ)).natAbs = d.entry zk.1.val := by
    rw [hzk_proj.2]
    cases d with
    | constant => simp [SineSchedule.entry]
    | alternating γ =>
      have : ((z.1.val : ℤ) + (k : ℤ)).natAbs = z.1.val + k := by omega
      rw [this]; simp only [SineSchedule.entry, SineSchedule.period, Nat.mod_mod]
  set K : ℝ := A * d.entry zk.1.val
  have hstep1 : gn1 = fun t => 2 * fk1 t + K * Real.sin (fk1 t) - fk2 t := funext fun t => by
    dsimp only [gn1, fk1, fk2]
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, C.transport]
    dsimp only [scheduleLift]; rw [hent]
  have hstep2 : gn2 = fk1 := funext fun t => by
    dsimp only [gn2, fk1]
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, C.transport]; rfl
  have hfk1_ana : AnalyticOnNhd ℝ fk1 univ := fun t _ =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (C.analytic (k : ℤ) t trivial)
  have hfk2_ana : AnalyticOnNhd ℝ fk2 univ := fun t _ =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (C.analytic (k : ℤ) t trivial)
  have hfk1_d_ana : AnalyticOnNhd ℝ (deriv fk1) univ := fun t _ => (hfk1_ana t trivial).deriv
  have hfk2_d_ana : AnalyticOnNhd ℝ (deriv fk2) univ := fun t _ => (hfk2_ana t trivial).deriv
  have hJ_x : HasJet2 fk1 ⟨fk1 0, vk.1, Qk.1⟩ := analytic_hasJet2 hfk1_ana
  have hJ_dx : HasJet2 (deriv fk1) ⟨vk.1, 2 * Qk.1, 3 * Rk.1⟩ := by
    have h := analytic_hasJet2 hfk1_d_ana
    refine ⟨h.1, h.2.1, rfl, ?_, ?_⟩
    · have : deriv (deriv fk1) 0 = iteratedDeriv 2 fk1 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]; dsimp only [Qk]; ring
    · have : iteratedDeriv 2 (deriv fk1) 0 = iteratedDeriv 3 fk1 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]; dsimp only [Rk]; ring
  have hJ_dy : HasJet2 (deriv fk2) ⟨vk.2, 2 * Qk.2, 3 * Rk.2⟩ := by
    have h := analytic_hasJet2 hfk2_d_ana
    refine ⟨h.1, h.2.1, rfl, ?_, ?_⟩
    · have : deriv (deriv fk2) 0 = iteratedDeriv 2 fk2 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]; dsimp only [Qk]; ring
    · have : iteratedDeriv 2 (deriv fk2) 0 = iteratedDeriv 3 fk2 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]; dsimp only [Rk]; ring
  have hJ_dgn1 : HasJet2 (deriv gn1)
      (Jet2.sub (Jet2.add (Jet2.smul 2 ⟨vk.1, 2 * Qk.1, 3 * Rk.1⟩)
        (Jet2.smul K (Jet2.mul (Jet2.cosComp ⟨fk1 0, vk.1, Qk.1⟩) ⟨vk.1, 2 * Qk.1, 3 * Rk.1⟩)))
        ⟨vk.2, 2 * Qk.2, 3 * Rk.2⟩) := by
    have heq_d : deriv gn1 = fun t => 2 * deriv fk1 t + K * (Real.cos (fk1 t) * deriv fk1 t) - deriv fk2 t :=
      funext fun t => by
        rw [hstep1]
        have hd1 := (hfk1_ana t trivial).differentiableAt.hasDerivAt
        have hd2 := (hfk2_ana t trivial).differentiableAt.hasDerivAt
        exact (((hd1.const_mul 2).add (hd1.sin.const_mul K)).sub hd2).deriv
    rw [heq_d]
    exact hasJet2_sub (hasJet2_add (hasJet2_smul 2 hJ_dx) (hasJet2_smul K (hasJet2_mul (hasJet2_cosComp hJ_x) hJ_dx))) hJ_dy
  have hgn1_1 : deriv gn1 0 = (2 + K * cosRad zk.2.1) * vk.1 - vk.2 := by
    rw [hJ_dgn1.2.2.1]; simp only [Jet2.sub, Jet2.add, Jet2.smul, Jet2.mul, Jet2.cosComp, fk1, hcos]; ring
  have hgn1_2 : iteratedDeriv 2 gn1 0 / 2 =
      (2 + K * cosRad zk.2.1) * Qk.1 - Qk.2 - (1 / 2 : ℝ) * K * sineRad zk.2.1 * vk.1 ^ 2 := by
    have heq : iteratedDeriv 2 gn1 0 = deriv (deriv gn1) 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq, hJ_dgn1.2.2.2.1]; simp only [Jet2.sub, Jet2.add, Jet2.smul, Jet2.mul, Jet2.cosComp, fk1, hcos, hsin]; ring
  have hgn1_3 : iteratedDeriv 3 gn1 0 / 6 =
      (2 + K * cosRad zk.2.1) * Rk.1 - Rk.2 - K * (sineRad zk.2.1 * vk.1 * Qk.1 + (1 / 6 : ℝ) * cosRad zk.2.1 * vk.1 ^ 3) := by
    have heq : iteratedDeriv 3 gn1 0 / 6 = (iteratedDeriv 2 (deriv gn1) 0 / 2) / 3 := by
      rw [iteratedDeriv_succ']; ring
    rw [heq, hJ_dgn1.2.2.2.2]; simp only [Jet2.sub, Jet2.add, Jet2.smul, Jet2.mul, Jet2.cosComp, fk1, hcos, hsin]; ring
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · dsimp only [vk1]; rw [hgn1_1]; simp [scheduleDerivMat, matApp, K]; ring
    · dsimp only [vk1]; rw [hstep2]; simp [scheduleDerivMat, matApp, vk]
  · apply Prod.ext
    · dsimp only [Qk1]; rw [hgn1_2]; simp [scheduleDerivMat, matApp, K]; ring
    · dsimp only [Qk1]; rw [hstep2]; simp [scheduleDerivMat, matApp, Qk]
  · apply Prod.ext
    · dsimp only [Rk1]; rw [hgn1_3]; simp [scheduleDerivMat, matApp, K]; ring
    · dsimp only [Rk1]; rw [hstep2]; simp [scheduleDerivMat, matApp, Rk]

private lemma canonicalCurve_tail_decay_QR {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀) :
    Tendsto (fun N : ℕ => norm2 (matApp (cocycleStep A d z (N : ℤ) 0)
      (iteratedDeriv 2 (fun t => (C.Γ (N : ℤ) t).1) 0 / 2,
       iteratedDeriv 2 (fun t => (C.Γ (N : ℤ) t).2) 0 / 2))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => norm2 (matApp (cocycleStep A d z (N : ℤ) 0)
      (iteratedDeriv 3 (fun t => (C.Γ (N : ℤ) t).1) 0 / 6,
       iteratedDeriv 3 (fun t => (C.Γ (N : ℤ) t).2) 0 / 6))) atTop (𝓝 0) := by
  let D := mkRegularOrbitData hA hd₀ hz hreg hbr
  have hC_D : ∀ i, C.Γ i = D.Γ i := fun i =>
    funext (canonicalCurve_unique hA hd₀ hz hreg hbr C (mkCanonicalCurve hA hd₀ hz hreg hbr) i)
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  obtain ⟨_, hG⟩ := pointwise_greenKernel_bound hz_reg
  set χ_u := Classical.choose (unitU_unitS_spec hz_reg).2.2.2
  have hχ_eq : D.χ = χ_u := by
    have hsel1 := scheduleSel_spec_of_regular hreg
    have hsel2 := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hz_reg).2.2.2)
    have : D.χ = χ := rfl
    linarith [hsel1.1, hsel2.1]
  have hχ_pos : 0 < D.χ := D.χ_pos
  obtain ⟨C_G, hCG_pos, hCG_bd⟩ := hG (D.χ / 10) (by positivity) (by rw [← hχ_eq]; linarith)
  obtain ⟨_, K_g, hKg1, hKg⟩ := regular_unit_growth_bounds hz_reg (show 0 < D.χ / 10 by positivity)
  have hinv_bd : ∀ N : ℕ, ∀ x : ℝ × ℝ,
      norm2 (matApp (cocycleStep A d z (N : ℤ) 0) x) ≤
        ((K_g * C_G + K_g * C_G) * Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ))) * norm2 x := fun N x => by
    have h1 := norm2_cocycleStep_inv_le hz_reg (l := 0) (k := (N : ℤ)) x
    rw [orbitAt_zero] at h1
    have hang0 : |det2 (unitU A d z) (unitS A d z)|⁻¹ ≤ C_G := by
      have hG0 := hCG_bd 0 0; simp only [sub_self, Int.cast_zero, abs_zero, mul_zero, add_zero, Real.exp_zero, mul_one] at hG0
      have hgk : greenKernel A d z 0 0 = projMatS A d z := by simp [greenKernel, cocycleStep_self, orbitAt_zero]
      rw [hgk] at hG0; exact (inv_det2_unit_le_matNorm2_projMatS hz_reg).trans hG0
    have hangN : |det2 (unitU A d (orbitAt A d z (N : ℤ))) (unitS A d (orbitAt A d z (N : ℤ)))|⁻¹ ≤
        C_G * Real.exp ((2 / 10 : ℝ) * D.χ * (N : ℝ)) := by
      have hGN := hCG_bd (N : ℤ) (N : ℤ)
      simp only [sub_self, Int.cast_zero, abs_zero, mul_zero, zero_add] at hGN
      have hgk : greenKernel A d z (N : ℤ) (N : ℤ) = projMatS A d (orbitAt A d z (N : ℤ)) := by
        simp [greenKernel, cocycleStep_self]
      rw [hgk, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hGN
      exact ((inv_det2_unit_le_matNorm2_projMatS (scheduleRegSet_orbitAt hz_reg (N : ℤ))).trans hGN).trans_eq
        (by congr 2; ring)
    have ha_hi : norm2 (matApp (cocycleStep A d z 0 (N : ℤ)) (unitS A d z)) ≤
        K_g * Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ)) := by
      refine (hKg N).2.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
      change -(χ_u - D.χ / 10) * (N : ℝ) ≤ _
      rw [← hχ_eq]; nlinarith only [hχ_pos, Nat.cast_nonneg (α := ℝ) N]
    have ha_lo : (norm2 (matApp (cocycleStep A d z 0 (N : ℤ)) (unitS A d z)))⁻¹ ≤
        K_g * Real.exp ((11 / 10 : ℝ) * D.χ * (N : ℝ)) := by
      have hKg_pos : 0 < K_g := by linarith
      have hpos : 0 < K_g⁻¹ * Real.exp (-(χ_u + D.χ / 10) * (N : ℝ)) := by positivity
      refine (inv_anti₀ hpos (hKg N).2.2.1).trans_eq ?_
      rw [mul_inv, inv_inv, ← Real.exp_neg, ← hχ_eq]; congr 2; ring
    have ht1 : norm2 (matApp (cocycleStep A d z 0 (N : ℤ)) (unitS A d z)) *
        |det2 (unitU A d z) (unitS A d z)|⁻¹ ≤ K_g * C_G * Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ)) :=
      (mul_le_mul ha_hi hang0 (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq (by ring)
    have ht2 : (norm2 (matApp (cocycleStep A d z 0 (N : ℤ)) (unitS A d z)))⁻¹ *
        |det2 (unitU A d (orbitAt A d z (N : ℤ))) (unitS A d (orbitAt A d z (N : ℤ)))|⁻¹ ≤
        K_g * C_G * Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ)) := by
      refine (mul_le_mul ha_lo hangN (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq ?_
      calc K_g * Real.exp ((11 / 10 : ℝ) * D.χ * (N : ℝ)) * (C_G * Real.exp ((2 / 10 : ℝ) * D.χ * (N : ℝ)))
          = K_g * C_G * (Real.exp ((11 / 10 : ℝ) * D.χ * (N : ℝ)) * Real.exp ((2 / 10 : ℝ) * D.χ * (N : ℝ))) := by ring
        _ = K_g * C_G * Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [ht1, ht2]) (norm2_nonneg' x))
  have hQR_cau : ∀ N : ℕ, D.radAnchor 2 ≤ N →
      norm2 (iteratedDeriv 2 (fun t => (C.Γ (N : ℤ) t).1) 0 / 2,
             iteratedDeriv 2 (fun t => (C.Γ (N : ℤ) t).2) 0 / 2) ≤
        20 * D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * (N : ℝ)) ∧
      norm2 (iteratedDeriv 3 (fun t => (C.Γ (N : ℤ) t).1) 0 / 6,
             iteratedDeriv 3 (fun t => (C.Γ (N : ℤ) t).2) 0 / 6) ≤
        200 * D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * (N : ℝ)) := fun N hN => by
    have hF_diff : Differentiable ℂ (D.Γ_C (N : ℤ)) := fun ζ => D.differentiable_Γ_C (N : ℤ) ζ
    have hre := iteratedDeriv_re_of_toC2 (f := C.Γ (N : ℤ)) hF_diff
      (fun t => by rw [hC_D (N : ℤ)]; rfl)
    set G : ℂ → ℂ × ℂ := fun ζ => deriv (D.Γ_C (N : ℤ)) ζ - toC2 (D.Y_seq N)
    have hF1_diff : Differentiable ℂ (deriv (D.Γ_C (N : ℤ))) :=
      differentiableOn_univ.mp (hF_diff.differentiableOn.deriv isOpen_univ)
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) (0 + 1)) :=
      (hF1_diff.sub (differentiable_const _)).differentiableOn
    have hG_bd : ∀ ζ ∈ ball (0 : ℂ) (0 + 1), ‖G ζ‖ ≤ D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * (N : ℝ)) := fun ζ hζ =>
      D.norm_deriv_Γ_C_sub_Y_le (R := 2) (by norm_num) (by simpa using hN) (by rw [show (2 : ℝ) - 1 = 0 + 1 by norm_num]; exact hζ)
    have hcau := cauchy_deriv_shifted_le le_rfl one_pos (mul_nonneg D.opConst_nonneg (Real.exp_nonneg _))
      hG_diff hG_bd (mem_closedBall_self le_rfl)
    have hdG1 : deriv G = deriv (deriv (D.Γ_C (N : ℤ))) := funext fun ζ =>
      ((hF1_diff ζ).hasDerivAt.sub_const _).deriv
    rw [hdG1] at hcau
    have hre_norm : ∀ w : ℂ × ℂ, norm2 (w.1.re, w.2.re) ≤ 2 * ‖w‖ := fun w => by
      have h1 : |w.1.re| ≤ ‖w‖ := (Complex.abs_re_le_norm w.1).trans (le_max_left _ _)
      have h2 : |w.2.re| ≤ ‖w‖ := (Complex.abs_re_le_norm w.2).trans (le_max_right _ _)
      unfold norm2 normSq2; dsimp only
      conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖w‖)]
      exact Real.sqrt_le_sqrt (by
        have s1 : w.1.re ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have s2 : w.2.re ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith only [s1, s2, sq_nonneg ‖w‖])
    have hnonneg : 0 ≤ D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * (N : ℝ)) :=
      mul_nonneg D.opConst_nonneg (Real.exp_nonneg _)
    constructor
    · have heq2 : (iteratedDeriv 2 (fun t => (C.Γ (N : ℤ) t).1) 0 / 2,
          iteratedDeriv 2 (fun t => (C.Γ (N : ℤ) t).2) 0 / 2) =
          (1 / 2 : ℝ) • ((deriv (deriv (D.Γ_C (N : ℤ))) 0).1.re, (deriv (deriv (D.Γ_C (N : ℤ))) 0).2.re) := by
        apply Prod.ext <;> simp [iteratedDeriv_succ, (hre.2.1 0).1, (hre.2.1 0).2, div_eq_inv_mul]
      rw [heq2, norm2_smul', abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hc1 := hcau.1; rw [div_one] at hc1
      have := mul_le_mul_of_nonneg_left ((hre_norm _).trans (mul_le_mul_of_nonneg_left hc1 zero_le_two)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [this, hnonneg]
    · have heq3 : (iteratedDeriv 3 (fun t => (C.Γ (N : ℤ) t).1) 0 / 6,
          iteratedDeriv 3 (fun t => (C.Γ (N : ℤ) t).2) 0 / 6) =
          (1 / 6 : ℝ) • ((deriv (deriv (deriv (D.Γ_C (N : ℤ)))) 0).1.re, (deriv (deriv (deriv (D.Γ_C (N : ℤ)))) 0).2.re) := by
        apply Prod.ext <;> simp [iteratedDeriv_succ, (hre.2.2 0).1, (hre.2.2 0).2, div_eq_inv_mul]
      rw [heq3, norm2_smul', abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hc2 := hcau.2; rw [div_one] at hc2
      have := mul_le_mul_of_nonneg_left ((hre_norm _).trans (mul_le_mul_of_nonneg_left hc2 zero_le_two)) (by norm_num : (0 : ℝ) ≤ 1 / 6)
      linarith only [this, hnonneg]
  have hexp0 : Tendsto (fun N : ℕ => Real.exp (-(64 / 100 : ℝ) * D.χ * (N : ℝ))) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_nat (show 0 < (64 / 100 : ℝ) * D.χ by positivity)).congr fun N => by congr 1; ring
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => norm2_nonneg' _) ?_
      (by simpa only [mul_zero] using hexp0.const_mul ((K_g * C_G + K_g * C_G) * (20 * D.opConst)))
    filter_upwards [eventually_ge_atTop (D.radAnchor 2)] with N hN
    refine (hinv_bd N _).trans ((mul_le_mul_of_nonneg_left (hQR_cau N hN).1 (by positivity)).trans_eq ?_)
    calc _ = (K_g * C_G + K_g * C_G) * (20 * D.opConst) *
          (Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ)) * Real.exp (-(194 / 100 : ℝ) * D.χ * (N : ℝ))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · refine squeeze_zero' (Eventually.of_forall fun _ => norm2_nonneg' _) ?_
      (by simpa only [mul_zero] using hexp0.const_mul ((K_g * C_G + K_g * C_G) * (200 * D.opConst)))
    filter_upwards [eventually_ge_atTop (D.radAnchor 2)] with N hN
    refine (hinv_bd N _).trans ((mul_le_mul_of_nonneg_left (hQR_cau N hN).2 (by positivity)).trans_eq ?_)
    calc _ = (K_g * C_G + K_g * C_G) * (200 * D.opConst) *
          (Real.exp ((13 / 10 : ℝ) * D.χ * (N : ℝ)) * Real.exp (-(194 / 100 : ℝ) * D.χ * (N : ℝ))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring

lemma canonicalCurve_jetQuad_and_jetCub_eq {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀) :
    (iteratedDeriv 2 (fun t => (C.Γ 0 t).1) 0 / 2, iteratedDeriv 2 (fun t => (C.Γ 0 t).2) 0 / 2) =
      jetQuadCoeff A d z Y ∧
    (iteratedDeriv 3 (fun t => (C.Γ 0 t).1) 0 / 6, iteratedDeriv 3 (fun t => (C.Γ 0 t).2) 0 / 6) =
      jetCubCoeff A d z Y := by
  let vseq : ℕ → ℝ × ℝ := fun k => (deriv (fun t => (C.Γ (k : ℤ) t).1) 0, deriv (fun t => (C.Γ (k : ℤ) t).2) 0)
  let Qseq : ℕ → ℝ × ℝ := fun k => (iteratedDeriv 2 (fun t => (C.Γ (k : ℤ) t).1) 0 / 2,
    iteratedDeriv 2 (fun t => (C.Γ (k : ℤ) t).2) 0 / 2)
  let Rseq : ℕ → ℝ × ℝ := fun k => (iteratedDeriv 3 (fun t => (C.Γ (k : ℤ) t).1) 0 / 6,
    iteratedDeriv 3 (fun t => (C.Γ (k : ℤ) t).2) 0 / 6)
  have hv0 : vseq 0 = Y := by
    have hd0 : HasDerivAt (C.Γ 0) Y 0 := by simpa only [C.vel0] using (C.analytic 0 0 trivial).differentiableAt.hasDerivAt
    exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0).deriv
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0).deriv
  have hvseq : ∀ k : ℕ, vseq k = matApp (cocycleStep A d z 0 (k : ℤ)) Y := fun k => by
    induction k with
    | zero => simpa [cocycleStep_self, matApp_one] using hv0
    | succ k ih =>
      dsimp only [vseq]
      rw [(canonicalCurve_sin_step_jets hz C k).1,
        show (deriv (fun t => (C.Γ (k : ℤ) t).1) 0, deriv (fun t => (C.Γ (k : ℤ) t).2) 0) = vseq k from rfl,
        ih, ← matApp_mul_eq',
        show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, cocycleStep_add_one_right]
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  have hY_col : ∃ cY : ℝ, Y = cY • unitS A d z := by
    have hsel := scheduleSel_spec_of_regular hreg
    have hsu := scheduleSel_spec_of_regular (Classical.choose_spec (unitU_unitS_spec hz_reg).2.2.2)
    have hs_ne : unitS A d z ≠ 0 := fun h0 => by
      have := (unitU_unitS_spec hz_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
    have hcol : det2 Y (unitS A d z) = 0 := by
      have hy_ne : scheduleYSel A d z ≠ 0 := fun h0 => by
        have := normSq2_scheduleYSel A d z; rw [h0] at this; simp [normSq2] at this
      obtain ⟨c1, hc1⟩ := exists_smul_of_det2_zero hy_ne (by
        rw [show det2 Y (scheduleYSel A d z) = -det2 (scheduleYSel A d z) Y by unfold det2; ring, hsel.2.1, neg_zero])
      obtain ⟨c2, hc2⟩ := exists_smul_of_det2_zero hy_ne (by
        rw [show det2 (unitS A d z) (scheduleYSel A d z) = -det2 (scheduleYSel A d z) (unitS A d z) by unfold det2; ring,
          hsu.2.1, neg_zero])
      rw [hc1, hc2]; unfold det2; simp; ring
    exact exists_smul_of_det2_zero hs_ne hcol
  obtain ⟨cY, hcY⟩ := hY_col
  have hmul_inv : ∀ l k : ℕ, cocycleStep A d z ((k + 1 : ℕ) : ℤ) (l : ℤ) *
      scheduleDerivMat A d (orbitAt A d z (k : ℤ)) = cocycleStep A d z (k : ℤ) (l : ℤ) := fun l k => by
    have h1 := cocycleStep_add_one_right A d z (l : ℤ) (k : ℤ)
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h1
    have h2 := congrArg (cocycleStep A d z ((k + 1 : ℕ) : ℤ) (l : ℤ) * ·) h1
    rw [cocycleStep_comp, cocycleStep_self, ← Matrix.mul_assoc] at h2
    calc cocycleStep A d z ((k + 1 : ℕ) : ℤ) (l : ℤ) * scheduleDerivMat A d (orbitAt A d z (k : ℤ))
        = (cocycleStep A d z ((k + 1 : ℕ) : ℤ) (l : ℤ) * scheduleDerivMat A d (orbitAt A d z (k : ℤ))) *
            (cocycleStep A d z (l : ℤ) (k : ℤ) * cocycleStep A d z (k : ℤ) (l : ℤ)) := by
          rw [cocycleStep_comp, cocycleStep_self, Matrix.mul_one]
      _ = ((cocycleStep A d z ((k + 1 : ℕ) : ℤ) (l : ℤ) * scheduleDerivMat A d (orbitAt A d z (k : ℤ))) *
            cocycleStep A d z (l : ℤ) (k : ℤ)) * cocycleStep A d z (k : ℤ) (l : ℤ) := by simp only [Matrix.mul_assoc]
      _ = 1 * cocycleStep A d z (k : ℤ) (l : ℤ) := by rw [← h2]
      _ = cocycleStep A d z (k : ℤ) (l : ℤ) := Matrix.one_mul _
  obtain ⟨hQ_tail, hR_tail⟩ := canonicalCurve_tail_decay_QR hA hd₀ hz hreg hbr C
  have hQ_all : ∀ m : ℕ, Qseq m = jetQuadCoeff A d (orbitAt A d z (m : ℤ)) (vseq m) := fun m => by
    have htele : ∀ N : ℕ, matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N)) - Qseq m =
        (∑ j ∈ Finset.range N, (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).1,
         ∑ j ∈ Finset.range N, (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).2) := fun N => by
      induction N with
      | zero => simp [cocycleStep_self, matApp_one]; rfl
      | succ N ih =>
        have hstep := (canonicalCurve_sin_step_jets hz C (m + N)).2.1
        have hback := congrArg (matApp (cocycleStep A d z ((m + N + 1 : ℕ) : ℤ) (m : ℤ))) hstep
        rw [matApp_add, ← matApp_mul_eq', hmul_inv m (m + N)] at hback
        have hterm_eq : matApp (cocycleStep A d z ((m + N + 1 : ℕ) : ℤ) (m : ℤ))
            (-(1 / 2 : ℝ) * A * d.entry (orbitAt A d z ((m + N : ℕ) : ℤ)).1.val *
              sineRad (orbitAt A d z ((m + N : ℕ) : ℤ)).2.1 * (vseq (m + N)).1 ^ 2, 0) =
            jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) N := by
          unfold jetQuadTerm; dsimp only
          rw [show orbitAt A d (orbitAt A d z (m : ℤ)) (N : ℤ) = orbitAt A d z ((m + N : ℕ) : ℤ) by
            rw [← orbitAt_add]; push_cast; rfl]
          rw [show cocycleStep A d (orbitAt A d z (m : ℤ)) 0 (N : ℤ) = cocycleStep A d z (m : ℤ) ((m + N : ℕ) : ℤ) by
            have hsh := cocycleStep_shift A d z (m : ℤ) 0 (N : ℤ); rw [add_zero] at hsh; rw [hsh]; push_cast; rfl]
          rw [show cocycleStep A d (orbitAt A d z (m : ℤ)) ((N + 1 : ℕ) : ℤ) 0 =
            cocycleStep A d z ((m + N + 1 : ℕ) : ℤ) (m : ℤ) by
            have hsh := cocycleStep_shift A d z (m : ℤ) ((N + 1 : ℕ) : ℤ) 0; rw [add_zero] at hsh; rw [hsh]; push_cast; ring_nf]
          rw [hvseq (m + N), hvseq m, ← matApp_mul_eq', cocycleStep_comp]
        rw [hterm_eq] at hback
        have hsub : matApp (cocycleStep A d z ((m + (N + 1) : ℕ) : ℤ) (m : ℤ)) (Qseq (m + (N + 1))) - Qseq m =
            (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N)) - Qseq m) +
            jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) N := by
          rw [show m + (N + 1) = m + N + 1 by omega, hback]; abel
        rw [hsub, ih, Finset.sum_range_succ, Finset.sum_range_succ]; rfl
    have htail_m : Tendsto (fun N : ℕ => norm2 (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N))))
        atTop (𝓝 0) := by
      have hsh := hQ_tail.comp (tendsto_add_atTop_nat m)
      refine squeeze_zero (fun _ => norm2_nonneg' _) (fun N => ?_)
        (by simpa only [mul_zero] using hsh.const_mul (matNorm2 (cocycleStep A d z 0 (m : ℤ))))
      have hcomp : matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N)) =
          matApp (cocycleStep A d z 0 (m : ℤ)) (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) 0) (Qseq (m + N))) := by
        rw [← matApp_mul_eq', cocycleStep_comp]
      rw [hcomp, Nat.add_comm m N]; exact norm2_matApp_le _ _
    have hzm_reg := scheduleRegSet_orbitAt hz_reg (m : ℤ)
    obtain ⟨B₀, η, ε, hB₀, hη, hε, _, hang, hcon⟩ := pointwise_jet_bounds_of_reg hzm_reg
    have hsum_u := (norm2_jetQuadCoeff_le hzm_reg hB₀ hη hε (by linarith) hang (fun k => by
      simpa [orbitAt_zero] using hcon 0 k (Nat.zero_le k))).1
    have hvm_col : ∃ c : ℝ, vseq m = c • unitS A d (orbitAt A d z (m : ℤ)) := by
      have hs_ne : unitS A d (orbitAt A d z (m : ℤ)) ≠ 0 := fun h0 => by
        have := (unitU_unitS_spec hzm_reg).2.1; rw [h0] at this; simp [norm2, normSq2] at this
      obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hs_ne (cocycleStep_unitS_collinear hz_reg 0 (m : ℤ))
      rw [orbitAt_zero] at hc
      exact ⟨cY * c, by rw [hvseq m, hcY, matApp_smul, hc, smul_smul]⟩
    obtain ⟨cm, hcm⟩ := hvm_col
    have hsum_m : Summable (fun j : ℕ => norm2 (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j)) := by
      refine (hsum_u.mul_left (cm ^ 2)).congr fun j => ?_
      rw [hcm, jetQuadTerm_smul, norm2_smul', abs_of_nonneg (sq_nonneg _)]
    have hs1 : Summable (fun j : ℕ => (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).1) :=
      Summable.of_norm (hsum_m.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).2]))
    have hs2 : Summable (fun j : ℕ => (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).2) :=
      Summable.of_norm (hsum_m.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).1]))
    have ht1 : Tendsto (fun N : ℕ => (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N))).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N))).2])) htail_m
    have ht2 : Tendsto (fun N : ℕ => (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N))).2) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N => by
        rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (matApp (cocycleStep A d z ((m + N : ℕ) : ℤ) (m : ℤ)) (Qseq (m + N))).1])) htail_m
    have heq1 : -(Qseq m).1 = ∑' j : ℕ, (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).1 :=
      tendsto_nhds_unique (by simpa only [zero_sub] using ht1.sub_const (Qseq m).1)
        (hs1.hasSum.tendsto_sum_nat.congr fun N => by
          have h := congrArg Prod.fst (htele N); dsimp only [Prod.fst_sub] at h; exact h.symm)
    have heq2 : -(Qseq m).2 = ∑' j : ℕ, (jetQuadTerm A d (orbitAt A d z (m : ℤ)) (vseq m) j).2 :=
      tendsto_nhds_unique (by simpa only [zero_sub] using ht2.sub_const (Qseq m).2)
        (hs2.hasSum.tendsto_sum_nat.congr fun N => by
          have h := congrArg Prod.snd (htele N); dsimp only [Prod.snd_sub] at h; exact h.symm)
    apply Prod.ext <;> simp only [jetQuadCoeff, ← heq1, ← heq2, neg_neg]
  have hR_tele : ∀ N : ℕ, matApp (cocycleStep A d z (N : ℤ) 0) (Rseq N) - Rseq 0 =
      (∑ k ∈ Finset.range N, (jetCubTerm A d z Y k).1,
       ∑ k ∈ Finset.range N, (jetCubTerm A d z Y k).2) := fun N => by
    induction N with
    | zero => simp [cocycleStep_self, matApp_one]; rfl
    | succ N ih =>
      have hstep := (canonicalCurve_sin_step_jets hz C N).2.2
      have hback := congrArg (matApp (cocycleStep A d z ((N + 1 : ℕ) : ℤ) 0)) hstep
      have hmi0 : cocycleStep A d z ((N + 1 : ℕ) : ℤ) 0 * scheduleDerivMat A d (orbitAt A d z (N : ℤ)) =
          cocycleStep A d z (N : ℤ) 0 := by simpa using hmul_inv 0 N
      rw [matApp_add, ← matApp_mul_eq', hmi0] at hback
      have hterm_eq : matApp (cocycleStep A d z ((N + 1 : ℕ) : ℤ) 0)
          (-(A * d.entry (orbitAt A d z (N : ℤ)).1.val *
            (sineRad (orbitAt A d z (N : ℤ)).2.1 * (vseq N).1 * (Qseq N).1 +
              (1 / 6 : ℝ) * cosRad (orbitAt A d z (N : ℤ)).2.1 * (vseq N).1 ^ 3)), 0) =
          jetCubTerm A d z Y N := by
        unfold jetCubTerm; dsimp only; rw [hQ_all N, hvseq N]
      rw [hterm_eq] at hback
      have hsub : matApp (cocycleStep A d z ((N + 1 : ℕ) : ℤ) 0) (Rseq (N + 1)) - Rseq 0 =
          (matApp (cocycleStep A d z (N : ℤ) 0) (Rseq N) - Rseq 0) + jetCubTerm A d z Y N := by
        rw [hback]; abel
      rw [hsub, ih, Finset.sum_range_succ, Finset.sum_range_succ]; rfl
  obtain ⟨B₀, η, ε, hB₀, hη, hε, hεη, hang, hcon⟩ := pointwise_jet_bounds_of_reg hz_reg
  have hsum_R : Summable (fun k : ℕ => norm2 (jetCubTerm A d z Y k)) := by
    refine ((norm2_jetCubCoeff_le hz_reg hB₀ hη hε hεη hang hcon).1.mul_left |cY ^ 3|).congr fun k => ?_
    rw [hcY, jetCubTerm_smul, norm2_smul']
  have hsR1 : Summable (fun k : ℕ => (jetCubTerm A d z Y k).1) :=
    Summable.of_norm (hsum_R.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (jetCubTerm A d z Y k).2]))
  have hsR2 : Summable (fun k : ℕ => (jetCubTerm A d z Y k).2) :=
    Summable.of_norm (hsum_R.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (jetCubTerm A d z Y k).1]))
  have htR1 : Tendsto (fun N : ℕ => (matApp (cocycleStep A d z (N : ℤ) 0) (Rseq N)).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (matApp (cocycleStep A d z (N : ℤ) 0) (Rseq N)).2])) hR_tail
  have htR2 : Tendsto (fun N : ℕ => (matApp (cocycleStep A d z (N : ℤ) 0) (Rseq N)).2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by
      rw [Real.norm_eq_abs]; unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (matApp (cocycleStep A d z (N : ℤ) 0) (Rseq N)).1])) hR_tail
  have hR1 : -(Rseq 0).1 = ∑' k : ℕ, (jetCubTerm A d z Y k).1 :=
    tendsto_nhds_unique (by simpa only [zero_sub] using htR1.sub_const (Rseq 0).1)
      (hsR1.hasSum.tendsto_sum_nat.congr fun N => by
        have h := congrArg Prod.fst (hR_tele N); dsimp only [Prod.fst_sub] at h; exact h.symm)
  have hR2 : -(Rseq 0).2 = ∑' k : ℕ, (jetCubTerm A d z Y k).2 :=
    tendsto_nhds_unique (by simpa only [zero_sub] using htR2.sub_const (Rseq 0).2)
      (hsR2.hasSum.tendsto_sum_nat.congr fun N => by
        have h := congrArg Prod.snd (hR_tele N); dsimp only [Prod.snd_sub] at h; exact h.symm)
  change Qseq 0 = jetQuadCoeff A d z Y ∧ Rseq 0 = jetCubCoeff A d z Y
  refine ⟨by simpa [orbitAt_zero, hv0] using hQ_all 0, ?_⟩
  apply Prod.ext <;> simp only [jetCubCoeff, ← hR1, ← hR2, neg_neg]

end SmallParameterStandardMap.Rigidity.R09
