module

public import SmallParameterStandardMap.Rigidity.R08.Step4b2b1_BirkhoffStep

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4b2b, `≤ 600` lines): 4-Phase Orientation Rigidity

Proves `fourPhase_intertwining_det_one` (`R08` L153–161, consumed by `R10`):
at `A ∈ (0, ∞) \ D_exc_R08 γ hγ`, if a local real-analytic diffeomorphism `Ψ` at a lifted saddle
periodic point `z_lift` (whose first 4 orbit phases avoid `{0, π}` and are pairwise distinct up to
sign mod `2π`) intertwines the lifted `n`-return at `(i₀, z_lift)` with the lifted `m`-return at
`(j₀, Ψ z_lift)`, then `(fderiv ℝ Ψ z_lift).det = 1`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology

section FourPhaseOrientation

/-- **4-Phase Orientation Rigidity (`R08` L153–161, consumed by `R10`)**:
At `A ∈ (0, ∞) \ D_exc_R08 γ hγ`, any local real-analytic diffeomorphism `Ψ` at a lifted saddle
periodic point `z_lift` whose first 4 phases avoid `{0, π}` and are pairwise distinct up to sign
mod `2π`, intertwining the lifted `n`-return at `(i₀, z_lift)` with the lifted `m`-return at
`(j₀, Ψ z_lift)`, must preserve orientation and area at `z_lift`: `(fderiv ℝ Ψ z_lift).det = 1`. -/
theorem fourPhase_intertwining_det_one {γ : ℝ} (hγ : 1 < γ)
    {d : SineSchedule} (hd : d = .constant ∨ d = .alternating γ)
    {A : ℝ} (hA : 0 < A) (hnot : A ∉ D_exc_R08 γ hγ)
    {i₀ j₀ : Fin d.period} {z_lift : ℝ × ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdvd_n : d.period ∣ n) (hdvd_m : d.period ∣ m)
    {k_q k_p c_q c_p : ℤ}
    (hper_z : scheduleLiftIter A d i₀.val n z_lift =
      (z_lift.1 + 2 * Real.pi * k_q, z_lift.2 + 2 * Real.pi * k_p))
    {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ_an : AnalyticAt ℝ Ψ z_lift)
    (hΨ_det : (fderiv ℝ Ψ z_lift).det ≠ 0)
    (hinter : ∀ᶠ u in 𝓝 z_lift,
      Ψ (scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p)) =
        scheduleLiftIter A d j₀.val m (Ψ u) - (2 * Real.pi * c_q, 2 * Real.pi * c_p))
    (hhyp : 2 < |(cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (i₀, radianLiftProj z_lift) n).trace|)
    (havoid : ∀ j : Fin 4,
      ((scheduleMap A d)^[j.val] (i₀, radianLiftProj z_lift)).2.1 ≠ 0 ∧
      ((scheduleMap A d)^[j.val] (i₀, radianLiftProj z_lift)).2.1 ≠ (Real.pi : RadianCircle))
    (hdist : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      ((scheduleMap A d)^[j₁.val] (i₀, radianLiftProj z_lift)).2.1 ≠
        ((scheduleMap A d)^[j₂.val] (i₀, radianLiftProj z_lift)).2.1 ∧
      ((scheduleMap A d)^[j₁.val] (i₀, radianLiftProj z_lift)).2.1 ≠
        -((scheduleMap A d)^[j₂.val] (i₀, radianLiftProj z_lift)).2.1) :
    (fderiv ℝ Ψ z_lift).det = 1 := by
  have hnot1 : A ∉ D_exc_1_R08 γ hγ := not_mem_D_exc_1_of_not_mem_D_exc_R08 hγ hA hnot
  have hnot2 : A ∉ D_exc_2_R08 γ hγ := not_mem_D_exc_2_of_not_mem_D_exc_R08 hγ hA hnot
  set z : Fin d.period × RadianTorus := (i₀, radianLiftProj z_lift)
  set w_lift : ℝ × ℝ := Ψ z_lift
  set w : Fin d.period × RadianTorus := (j₀, radianLiftProj w_lift)
  let H1 : ℝ × ℝ → ℝ × ℝ := fun u =>
    scheduleLiftIter A d i₀.val n u - (2 * Real.pi * k_q, 2 * Real.pi * k_p)
  let H2 : ℝ × ℝ → ℝ × ℝ := fun v =>
    scheduleLiftIter A d j₀.val m v - (2 * Real.pi * c_q, 2 * Real.pi * c_p)
  have hH1_fix : H1 z_lift = z_lift := by dsimp only [H1]; rw [hper_z]; ext <;> simp
  have hH2_fix : H2 w_lift = w_lift := by
    have h0 : Ψ (H1 z_lift) = H2 w_lift := hinter.self_of_nhds
    rw [hH1_fix] at h0; exact h0.symm
  have hper_w : scheduleLiftIter A d j₀.val m w_lift =
      (w_lift.1 + 2 * Real.pi * c_q, w_lift.2 + 2 * Real.pi * c_p) := by
    have h0 : scheduleLiftIter A d j₀.val m w_lift - (2 * Real.pi * c_q, 2 * Real.pi * c_p) = w_lift := hH2_fix
    ext
    · have := congrArg Prod.fst h0; dsimp only [Prod.fst_sub] at this; linarith
    · have := congrArg Prod.snd h0; dsimp only [Prod.snd_sub] at this; linarith
  have hrad_shift : ∀ (x : ℝ) (k : ℤ), ((x + 2 * Real.pi * (k : ℝ) : ℝ) : RadianCircle) = (x : RadianCircle) :=
    fun x k => by
      rw [QuotientAddGroup.eq]
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
  have hz_per : (scheduleMap A d)^[n] z = z := by
    rw [scheduleMap_iterate_proj]
    refine Prod.ext (Fin.ext ?_) ?_
    · obtain ⟨q, hq⟩ := hdvd_n; dsimp only; rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₀.isLt]
    · rw [hper_z]; exact Prod.ext (hrad_shift z_lift.1 k_q) (hrad_shift z_lift.2 k_p)
  have hw_per : (scheduleMap A d)^[m] w = w := by
    rw [scheduleMap_iterate_proj]
    refine Prod.ext (Fin.ext ?_) ?_
    · obtain ⟨q, hq⟩ := hdvd_m; dsimp only; rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₀.isLt]
    · rw [hper_w]; exact Prod.ext (hrad_shift w_lift.1 c_q) (hrad_shift w_lift.2 c_p)
  -- Step 1: Differentiate `Ψ ∘ H1 = H2 ∘ Ψ` at `z_lift` to match return traces
  have hH1_fd : HasFDerivAt H1 (matAppCLM (scheduleLiftDerivIter A d i₀.val n z_lift)) z_lift := by
    simpa [H1] using (scheduleLiftIter_hasFDerivAt A d i₀.val n z_lift).sub_const
      (2 * Real.pi * k_q, 2 * Real.pi * k_p)
  have hH2_fd : HasFDerivAt H2 (matAppCLM (scheduleLiftDerivIter A d j₀.val m w_lift)) w_lift := by
    simpa [H2] using (scheduleLiftIter_hasFDerivAt A d j₀.val m w_lift).sub_const
      (2 * Real.pi * c_q, 2 * Real.pi * c_p)
  have hfd_eq : (fderiv ℝ Ψ z_lift).comp (matAppCLM (scheduleLiftDerivIter A d i₀.val n z_lift)) =
      (matAppCLM (scheduleLiftDerivIter A d j₀.val m w_lift)).comp (fderiv ℝ Ψ z_lift) := by
    have hL : HasFDerivAt (fun u => Ψ (H1 u))
        ((fderiv ℝ Ψ z_lift).comp (matAppCLM (scheduleLiftDerivIter A d i₀.val n z_lift))) z_lift :=
      (by rw [hH1_fix]; exact hΨ_an.differentiableAt.hasFDerivAt : HasFDerivAt Ψ _ (H1 z_lift)).comp z_lift hH1_fd
    have hR : HasFDerivAt (fun u => H2 (Ψ u))
        ((matAppCLM (scheduleLiftDerivIter A d j₀.val m w_lift)).comp (fderiv ℝ Ψ z_lift)) z_lift :=
      hH2_fd.comp z_lift hΨ_an.differentiableAt.hasFDerivAt
    have hev : (fun u => H2 (Ψ u)) =ᶠ[𝓝 z_lift] (fun u => Ψ (H1 u)) :=
      hinter.mono fun _ hu => hu.symm
    exact (hL.congr_of_eventuallyEq hev).unique hR
  let LΨ := fderiv ℝ Ψ z_lift
  let MΨ : Matrix (Fin 2) (Fin 2) ℝ := !![(LΨ (1, 0)).1, (LΨ (0, 1)).1; (LΨ (1, 0)).2, (LΨ (0, 1)).2]
  have hLΨ_eq : ∀ v : ℝ × ℝ, LΨ v = matApp MΨ v := fun v => by
    have hv : v = v.1 • ((1 : ℝ), 0) + v.2 • (0, (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; ext <;> simp [MΨ, matApp] <;> ring
  have hMΨ_det : MΨ.det = (fderiv ℝ Ψ z_lift).det :=
    (linearMap_det_eq_matrix_det LΨ.toLinearMap MΨ hLΨ_eq).symm
  have hMΨ_conj : MΨ * scheduleLiftDerivIter A d i₀.val n z_lift =
      scheduleLiftDerivIter A d j₀.val m w_lift * MΨ := by
    have happ : ∀ v : ℝ × ℝ,
        matApp (MΨ * scheduleLiftDerivIter A d i₀.val n z_lift) v =
        matApp (scheduleLiftDerivIter A d j₀.val m w_lift * MΨ) v := fun v => by
      have h := congrArg (fun g : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => g v) hfd_eq
      change LΨ (matApp (scheduleLiftDerivIter A d i₀.val n z_lift) v) =
        matApp (scheduleLiftDerivIter A d j₀.val m w_lift) (LΨ v) at h
      rw [hLΨ_eq, hLΨ_eq, ← matApp_mul_eq, ← matApp_mul_eq] at h
      exact h
    ext i j
    have h1 := happ (1, 0); have h2 := happ (0, 1)
    fin_cases i <;> fin_cases j
    · simpa [matApp] using congrArg Prod.fst h1
    · simpa [matApp] using congrArg Prod.fst h2
    · simpa [matApp] using congrArg Prod.snd h1
    · simpa [matApp] using congrArg Prod.snd h2
  have htr_eq : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).trace =
      (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w m).trace := by
    rw [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ z_lift n,
      cocycleProdGen_eq_scheduleLiftDerivIter A d j₀ w_lift m]
    have hu : IsUnit MΨ.det := isUnit_iff_ne_zero.mpr (hMΨ_det.symm ▸ hΨ_det)
    have hsim : scheduleLiftDerivIter A d j₀.val m w_lift =
        MΨ * scheduleLiftDerivIter A d i₀.val n z_lift * MΨ⁻¹ := by
      calc scheduleLiftDerivIter A d j₀.val m w_lift
          = (scheduleLiftDerivIter A d j₀.val m w_lift * MΨ) * MΨ⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv MΨ hu, Matrix.mul_one]
        _ = MΨ * scheduleLiftDerivIter A d i₀.val n z_lift * MΨ⁻¹ := by rw [← hMΨ_conj]
    rw [hsim, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul MΨ hu, Matrix.one_mul]
  obtain ⟨hnm, e, f, l, hw_orb⟩ :=
    fourPhase_self_match_orbit_id hγ hd hA hnot1 hn hm hz_per hw_per hhyp htr_eq havoid hdist
  subst hnm
  -- Step 2: Explicit global analytic lift `R_lift` and global inverse `R_lift_inv`
  let R_lift : ℝ × ℝ → ℝ × ℝ := fun u =>
    negLift^[e.val] (revLift^[f.val] (scheduleLiftIter A d i₀.val l u))
  let R_lift_inv : ℝ × ℝ → ℝ × ℝ := fun v =>
    scheduleLiftPast A d (i₀.val + l) l (revLift^[f.val] (negLift^[e.val] v))
  have hR_left_inv : ∀ u, R_lift_inv (R_lift u) = u := fun u => by
    dsimp only [R_lift, R_lift_inv]
    have hN : ∀ v, negLift^[e.val] (negLift^[e.val] v) = v := fun v => by fin_cases e <;> simp [negLift]
    have hJ : ∀ v, revLift^[f.val] (revLift^[f.val] v) = v := fun v => by fin_cases f <;> simp [revLift]
    rw [hN, hJ, scheduleLiftPast_scheduleLiftIter_exact]
  have hR_right_inv : ∀ v, R_lift (R_lift_inv v) = v := fun v => by
    dsimp only [R_lift, R_lift_inv]
    rw [scheduleLiftIter_scheduleLiftPast_exact]
    have hN : ∀ u, negLift^[e.val] (negLift^[e.val] u) = u := fun u => by fin_cases e <;> simp [negLift]
    have hJ : ∀ u, revLift^[f.val] (revLift^[f.val] u) = u := fun u => by fin_cases f <;> simp [revLift]
    rw [hJ, hN]
  have hR_proj : radianLiftProj (R_lift z_lift) = w.2 := by
    rw [hw_orb]
    have h1 : ((scheduleMap A d)^[l] z).2 = radianLiftProj (scheduleLiftIter A d i₀.val l z_lift) := by
      rw [scheduleMap_iterate_proj]
    have h2 : ((scheduleRev d)^[f.val] ((scheduleMap A d)^[l] z)).2 =
        radianLiftProj (revLift^[f.val] (scheduleLiftIter A d i₀.val l z_lift)) := by
      fin_cases f
      · exact h1
      · simp [scheduleRev, revLift, radianLiftProj, h1]
    fin_cases e
    · exact h2.symm
    · have h21 := congrArg Prod.fst h2; have h22 := congrArg Prod.snd h2
      dsimp only [radianLiftProj] at h21 h22
      refine Prod.ext ?_ ?_
      · change (-((revLift^[f.val] (scheduleLiftIter A d i₀.val l z_lift)).1) : RadianCircle) =
          -(((scheduleRev d)^[f.val] ((scheduleMap A d)^[l] z)).2.1)
        rw [h21]
      · change (-((revLift^[f.val] (scheduleLiftIter A d i₀.val l z_lift)).2) : RadianCircle) =
          -(((scheduleRev d)^[f.val] ((scheduleMap A d)^[l] z)).2.2)
        rw [h22]
  have hshift_ex : ∃ a₀ b₀ : ℤ, w_lift = R_lift z_lift + (2 * Real.pi * a₀, 2 * Real.pi * b₀) := by
    have h1 := congrArg Prod.fst hR_proj; have h2 := congrArg Prod.snd hR_proj
    dsimp only [w, radianLiftProj] at h1 h2
    rw [QuotientAddGroup.eq] at h1 h2
    obtain ⟨a₀, ha₀⟩ := h1; obtain ⟨b₀, hb₀⟩ := h2
    simp only [zsmul_eq_mul] at ha₀ hb₀
    exact ⟨a₀, b₀, by ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> linarith⟩
  obtain ⟨a₀, b₀, hw_shift⟩ := hshift_ex
  have hj₀_val : j₀.val = if f = 0 then (i₀.val + l) % d.period
      else ((i₀.val + l) % d.period + d.period - 1) % d.period := by
    have h1 := congrArg Prod.fst hw_orb; dsimp only [w] at h1
    have hFl : ((scheduleMap A d)^[l] z).1.val = (i₀.val + l) % d.period := by rw [scheduleMap_iterate_proj]
    have hN1 : ∀ x : Fin d.period × RadianTorus, ((scheduleNeg d)^[e.val] x).1 = x.1 := fun x => by
      fin_cases e <;> rfl
    rw [hN1] at h1
    fin_cases f
    · simp only [Fin.zero_eta, Function.iterate_zero, id_eq, ite_true] at h1 ⊢; rw [h1, hFl]
    · simp only [Fin.mk_one, Function.iterate_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] at h1 ⊢
      rw [h1]; simp only [scheduleRev, hFl]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun x =>
    R_lift_inv (Ψ (z_lift + x) - (2 * Real.pi * a₀, 2 * Real.pi * b₀)) - z_lift
  let H₀ : ℝ × ℝ → ℝ × ℝ := fun x => H1 (z_lift + x) - z_lift
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]; rw [add_zero, show Ψ z_lift - (2 * Real.pi * a₀, 2 * Real.pi * b₀) = R_lift z_lift by
      rw [show Ψ z_lift = w_lift from rfl, hw_shift]; ext <;> simp, hR_left_inv, sub_self]
  have hH₀0 : H₀ 0 = 0 := by dsimp only [H₀]; rw [add_zero, hH1_fix, sub_self]
  have hR_inv_an : ∀ v, AnalyticAt ℝ R_lift_inv v := fun v => by
    dsimp only [R_lift_inv]
    have hN : AnalyticAt ℝ (negLift^[e.val]) v := by
      fin_cases e
      · exact analyticAt_id
      · exact analyticAt_fst.neg.prod analyticAt_snd.neg
    have hJ : AnalyticAt ℝ (revLift^[f.val]) (negLift^[e.val] v) := by
      fin_cases f
      · exact analyticAt_id
      · exact analyticAt_snd.prod analyticAt_fst
    exact (scheduleLiftPast_analyticAt_all A d (i₀.val + l) l _).comp (hJ.comp hN)
  have hΦ_an : AnalyticAt ℝ Φ 0 := by
    have hshift_an : AnalyticAt ℝ (fun x => z_lift + x) 0 := analyticAt_const.add analyticAt_id
    have hΨ_comp : AnalyticAt ℝ (fun x => Ψ (z_lift + x)) 0 :=
      (show AnalyticAt ℝ Ψ (z_lift + 0) by rw [add_zero]; exact hΨ_an).comp hshift_an
    exact ((hR_inv_an _).comp (hΨ_comp.sub analyticAt_const)).sub analyticAt_const
  have hR_inv_det : ∀ v, (fderiv ℝ R_lift_inv v).det = (-1 : ℝ) ^ f.val := fun v => by
    let u := R_lift_inv v
    let MN : Matrix (Fin 2) (Fin 2) ℝ := if e = 0 then 1 else !![-1, 0; 0, -1]
    let MJ : Matrix (Fin 2) (Fin 2) ℝ := if f = 0 then 1 else !![0, 1; 1, 0]
    have hN_fd : ∀ y, HasFDerivAt (negLift^[e.val]) (matAppCLM MN) y := fun y => by
      fin_cases e
      · have hclm : ContinuousLinearMap.id ℝ (ℝ × ℝ) = matAppCLM MN :=
          ContinuousLinearMap.ext fun x => by ext <;> simp [MN, matApp]
        rw [← hclm]; exact hasFDerivAt_id y
      · have hclm : (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) = matAppCLM MN :=
          ContinuousLinearMap.ext fun x => by ext <;> simp [MN, matApp]
        rw [← hclm]; exact hasFDerivAt_fst.neg.prodMk hasFDerivAt_snd.neg
    have hJ_fd : ∀ y, HasFDerivAt (revLift^[f.val]) (matAppCLM MJ) y := fun y => by
      fin_cases f
      · have hclm : ContinuousLinearMap.id ℝ (ℝ × ℝ) = matAppCLM MJ :=
          ContinuousLinearMap.ext fun x => by ext <;> simp [MJ, matApp]
        rw [← hclm]; exact hasFDerivAt_id y
      · have hclm : (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) = matAppCLM MJ :=
          ContinuousLinearMap.ext fun x => by ext <;> simp [MJ, matApp]
        rw [← hclm]; exact hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have hR_deriv : HasFDerivAt R_lift
        (matAppCLM (MN * MJ * scheduleLiftDerivIter A d i₀.val l u)) u := by
      have hc := (hN_fd _).comp u ((hJ_fd _).comp u (scheduleLiftIter_hasFDerivAt A d i₀.val l u))
      have hclm : (matAppCLM MN).comp ((matAppCLM MJ).comp
          (matAppCLM (scheduleLiftDerivIter A d i₀.val l u))) =
          matAppCLM (MN * MJ * scheduleLiftDerivIter A d i₀.val l u) :=
        ContinuousLinearMap.ext fun x => by simp [matApp_mul_eq]
      rw [← hclm]; exact hc
    have hcomp_id : (fderiv ℝ R_lift u).comp (fderiv ℝ R_lift_inv v) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have hR_fd : HasFDerivAt R_lift (fderiv ℝ R_lift u) u := by rw [hR_deriv.fderiv]; exact hR_deriv
      have h1 : HasFDerivAt (R_lift ∘ R_lift_inv)
          ((fderiv ℝ R_lift u).comp (fderiv ℝ R_lift_inv v)) v :=
        HasFDerivAt.comp v hR_fd (hR_inv_an v).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (R_lift ∘ R_lift_inv) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) v := by
        rw [show R_lift ∘ R_lift_inv = id from funext hR_right_inv]; exact hasFDerivAt_id v
      exact h1.unique h2
    have hdet_mul : (fderiv ℝ R_lift u).det * (fderiv ℝ R_lift_inv v).det = 1 := by
      have h := congrArg (fun g : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => LinearMap.det g.toLinearMap) hcomp_id
      simpa [LinearMap.det_comp] using h
    have hdet_R : (fderiv ℝ R_lift u).det = (-1 : ℝ) ^ f.val := by
      change LinearMap.det (fderiv ℝ R_lift u).toLinearMap = _
      rw [hR_deriv.fderiv,
        linearMap_det_eq_matrix_det (matAppCLM _).toLinearMap _ (fun _ => rfl),
        Matrix.det_mul, Matrix.det_mul, scheduleLiftDerivIter_det_one, mul_one]
      have hMN : MN.det = 1 := by fin_cases e <;> simp [MN, Matrix.det_fin_two]
      have hMJ : MJ.det = (-1 : ℝ) ^ f.val := by fin_cases f <;> simp [MJ, Matrix.det_fin_two]
      rw [hMN, hMJ, one_mul]
    rw [hdet_R] at hdet_mul
    fin_cases f <;> simp at hdet_mul ⊢ <;> linarith
  have hΦ_det_eq : (fderiv ℝ Φ 0).det = (-1 : ℝ) ^ f.val * (fderiv ℝ Ψ z_lift).det := by
    have h1 : HasFDerivAt (fun x => z_lift + x) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
      (hasFDerivAt_id (0 : ℝ × ℝ)).const_add z_lift
    have h2 : HasFDerivAt (fun x => Ψ (z_lift + x) - (2 * Real.pi * a₀, 2 * Real.pi * b₀))
        (fderiv ℝ Ψ z_lift) 0 := by
      have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ z_lift) (z_lift + 0) := by
        rw [add_zero]; exact hΨ_an.differentiableAt.hasFDerivAt
      simpa using (hΨ_at.comp 0 h1).sub_const (2 * Real.pi * a₀, 2 * Real.pi * b₀)
    have h3 : HasFDerivAt Φ ((fderiv ℝ R_lift_inv (R_lift z_lift)).comp (fderiv ℝ Ψ z_lift)) 0 := by
      have hval : Ψ (z_lift + 0) - (2 * Real.pi * a₀, 2 * Real.pi * b₀) = R_lift z_lift := by
        rw [add_zero, show Ψ z_lift = w_lift from rfl, hw_shift]; ext <;> simp
      have hRinv_at : HasFDerivAt R_lift_inv (fderiv ℝ R_lift_inv (R_lift z_lift))
          (Ψ (z_lift + 0) - (2 * Real.pi * a₀, 2 * Real.pi * b₀)) := by
        rw [hval]; exact (hR_inv_an _).differentiableAt.hasFDerivAt
      simpa [Φ] using (hRinv_at.comp 0 h2).sub_const z_lift
    change LinearMap.det (fderiv ℝ Φ 0).toLinearMap = _
    rw [h3.fderiv]
    change LinearMap.det ((fderiv ℝ R_lift_inv (R_lift z_lift)).toLinearMap.comp
      (fderiv ℝ Ψ z_lift).toLinearMap) = _
    rw [LinearMap.det_comp]
    exact congrArg (· * (fderiv ℝ Ψ z_lift).det) (hR_inv_det (R_lift z_lift))
  -- Step 3: Intertwining equation for `Φ` and `H₀` near `0`
  have hΦ_inter : (f = 0 → ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), Φ (H₀ x) = H₀ (Φ x)) ∧
      (f = 1 → ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), H₀ (Φ (H₀ x)) = Φ x) := by
    have hshift_t : Tendsto (fun x : ℝ × ℝ => z_lift + x) (𝓝 0) (𝓝 z_lift) := by
      have h := (continuous_const_add z_lift).continuousAt (x := (0 : ℝ × ℝ))
      simpa only [add_zero] using h.tendsto
    have hinter0 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
        Ψ (z_lift + H₀ x) = scheduleLiftIter A d j₀.val n (Ψ (z_lift + x)) -
          (2 * Real.pi * c_q, 2 * Real.pi * c_p) := by
      filter_upwards [hshift_t.eventually hinter] with x hx
      simpa only [H₀, add_sub_cancel] using hx
    obtain ⟨k1, hk1⟩ := scheduleLiftIter_shift A d j₀.val n (a₀, b₀)
    let shift1 : ℤ × ℤ := (k1.1 - c_q - a₀, k1.2 - c_p - b₀)
    have hRinv_shift : ∃ k2 : ℤ × ℤ, ∀ v : ℝ × ℝ,
        R_lift_inv (v + (2 * Real.pi * shift1.1, 2 * Real.pi * shift1.2)) =
          R_lift_inv v + (2 * Real.pi * k2.1, 2 * Real.pi * k2.2) := by
      let sN : ℤ × ℤ := if e = 0 then shift1 else (-shift1.1, -shift1.2)
      let sJ : ℤ × ℤ := if f = 0 then sN else (sN.2, sN.1)
      obtain ⟨k2, hk2⟩ := scheduleLiftPast_shift A d (i₀.val + l) l sJ
      refine ⟨k2, fun v => ?_⟩
      dsimp only [R_lift_inv]
      have hN : negLift^[e.val] (v + (2 * Real.pi * shift1.1, 2 * Real.pi * shift1.2)) =
          negLift^[e.val] v + (2 * Real.pi * sN.1, 2 * Real.pi * sN.2) := by
        fin_cases e
        · rfl
        · ext <;> simp [negLift, sN] <;> ring
      have hJ : revLift^[f.val] (negLift^[e.val] v + (2 * Real.pi * sN.1, 2 * Real.pi * sN.2)) =
          revLift^[f.val] (negLift^[e.val] v) + (2 * Real.pi * sJ.1, 2 * Real.pi * sJ.2) := by
        fin_cases f
        · rfl
        · ext <;> simp [revLift, sJ]
      rw [hN, hJ, hk2]
    obtain ⟨k2, hk2⟩ := hRinv_shift
    have hR_conj_0 : f = 0 → ∀ u : ℝ × ℝ,
        R_lift_inv (scheduleLiftIter A d j₀.val n (R_lift u)) = scheduleLiftIter A d i₀.val n u := by
      intro hf0 u
      have hj0 : j₀.val = (i₀.val + l) % d.period := by rw [hj₀_val, ite_eq_left hf0]
      dsimp only [R_lift, R_lift_inv]; rw [hf0]; dsimp only [Fin.val_zero, Function.iterate_zero, id_eq]
      have hN_comm : ∀ v, scheduleLiftIter A d j₀.val n (negLift^[e.val] v) =
          negLift^[e.val] (scheduleLiftIter A d j₀.val n v) := fun v => by
        fin_cases e
        · rfl
        · exact (negLift_scheduleLiftIter A d j₀.val n v).symm
      rw [hN_comm]
      have hNN : ∀ v, negLift^[e.val] (negLift^[e.val] v) = v := fun v => by fin_cases e <;> simp [negLift]
      rw [hNN, scheduleLiftIter_congr_nat A d (show j₀.val % d.period = (i₀.val + l) % d.period by rw [hj0, Nat.mod_mod]) n]
      have hcast : ((i₀.val + l : ℕ) : ℤ) = (i₀.val : ℤ) + (l : ℤ) := by push_cast; ring
      rw [hcast, ← scheduleLiftIter_add A d i₀.val l n u, Nat.add_comm l n,
        scheduleLiftIter_add A d i₀.val n l u]
      have hmod_n : (i₀.val + n) % d.period = i₀.val % d.period := by
        obtain ⟨q, hq⟩ := hdvd_n; rw [hq, Nat.add_mul_mod_self_left]
      have hcast2 : (i₀.val : ℤ) + (n : ℤ) = ((i₀.val + n : ℕ) : ℤ) := by push_cast; ring
      rw [hcast2, scheduleLiftIter_congr_nat A d hmod_n l, scheduleLiftPast_scheduleLiftIter_exact]
    have hR_conj_1 : f = 1 → ∀ u : ℝ × ℝ,
        scheduleLiftIter A d i₀.val n (R_lift_inv (scheduleLiftIter A d j₀.val n (R_lift u))) = u := by
      intro hf1 u
      have hj1 : j₀.val = ((i₀.val + l) % d.period + d.period - 1) % d.period := by
        rw [hj₀_val, ite_eq_right (by rw [hf1]; decide)]
      have hmod_j : j₀.val % d.period = ((i₀.val + l + d.period - 1) % d.period) % d.period := by
        rw [hj1, Nat.mod_mod, Nat.mod_mod]
        rcases hd with rfl | rfl
        · simp [SineSchedule.period]
        · simp only [SineSchedule.period]; omega
      dsimp only [R_lift, R_lift_inv]; rw [hf1]; simp only [Fin.val_one, Function.iterate_one]
      have hN_comm : ∀ v, scheduleLiftIter A d j₀.val n (negLift^[e.val] v) =
          negLift^[e.val] (scheduleLiftIter A d j₀.val n v) := fun v => by
        fin_cases e
        · rfl
        · exact (negLift_scheduleLiftIter A d j₀.val n v).symm
      rw [hN_comm]
      have hNN : ∀ v, negLift^[e.val] (negLift^[e.val] v) = v := fun v => by fin_cases e <;> simp [negLift]
      have hJJ : ∀ v, revLift (revLift v) = v := fun v => by simp [revLift]
      rw [hNN, scheduleLiftIter_congr_nat A d hmod_j n,
        scheduleLiftIter_revLift hd A (i₀.val + l) n (scheduleLiftIter A d i₀.val l u), hJJ]
      have hstep_n : scheduleLiftIter A d (i₀.val + l) n
          (scheduleLiftPast A d ((i₀.val + l : ℕ) : ℤ) n (scheduleLiftIter A d i₀.val l u)) =
          scheduleLiftIter A d i₀.val l u := by
        have hmod_p : ((i₀.val + l : ℕ) : ℤ).natAbs % d.period =
            (((i₀.val + l : ℕ) : ℤ) + n).natAbs % d.period := by
          obtain ⟨q, hq⟩ := hdvd_n
          have h1 : (((i₀.val + l : ℕ) : ℤ) + n).natAbs = i₀.val + l + d.period * q := by omega
          rw [h1, Int.natAbs_natCast, Nat.add_mul_mod_self_left]
        rw [scheduleLiftPast_congr_period hd A hmod_p n,
          show ((i₀.val + l : ℕ) : ℤ) = (i₀.val : ℤ) + (l : ℤ) by push_cast; ring,
          scheduleLiftIter_scheduleLiftPast_exact]
      set v := scheduleLiftPast A d (i₀.val + l) l
        (scheduleLiftPast A d ((i₀.val + l : ℕ) : ℤ) n (scheduleLiftIter A d i₀.val l u))
      have hv_lift : scheduleLiftIter A d i₀.val l v =
          scheduleLiftPast A d ((i₀.val + l : ℕ) : ℤ) n (scheduleLiftIter A d i₀.val l u) :=
        scheduleLiftIter_scheduleLiftPast_exact A d i₀.val l _
      have hmod_n : (i₀.val + n) % d.period = i₀.val % d.period := by
        obtain ⟨q, hq⟩ := hdvd_n; rw [hq, Nat.add_mul_mod_self_left]
      have htot : scheduleLiftIter A d i₀.val l (scheduleLiftIter A d i₀.val n v) =
          scheduleLiftIter A d i₀.val l u := by
        calc scheduleLiftIter A d i₀.val l (scheduleLiftIter A d i₀.val n v)
            = scheduleLiftIter A d ((i₀.val + n : ℕ) : ℤ) l (scheduleLiftIter A d i₀.val n v) :=
                (scheduleLiftIter_congr_nat A d hmod_n l _).symm
          _ = scheduleLiftIter A d i₀.val (n + l) v := by
                rw [scheduleLiftIter_add, Nat.cast_add]
          _ = scheduleLiftIter A d i₀.val (l + n) v := by rw [Nat.add_comm]
          _ = scheduleLiftIter A d (i₀.val + l) n (scheduleLiftIter A d i₀.val l v) :=
                scheduleLiftIter_add A d i₀.val l n v
          _ = scheduleLiftIter A d i₀.val l u := by rw [hv_lift, hstep_n]
      calc scheduleLiftIter A d i₀.val n v
          = scheduleLiftPast A d (i₀.val + l) l
              (scheduleLiftIter A d i₀.val l (scheduleLiftIter A d i₀.val n v)) :=
              (scheduleLiftPast_scheduleLiftIter_exact A d i₀.val l _).symm
        _ = scheduleLiftPast A d (i₀.val + l) l (scheduleLiftIter A d i₀.val l u) := by rw [htot]
        _ = u := scheduleLiftPast_scheduleLiftIter_exact A d i₀.val l u
    have hshift_eq : ∀ v : ℝ × ℝ,
        v + (2 * Real.pi * k1.1, 2 * Real.pi * k1.2) - (2 * Real.pi * c_q, 2 * Real.pi * c_p) -
          (2 * Real.pi * a₀, 2 * Real.pi * b₀) =
        v + (2 * Real.pi * shift1.1, 2 * Real.pi * shift1.2) := fun v => by
      ext <;> simp only [shift1, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
        push_cast <;> ring
    refine ⟨fun hf0 => ?_, fun hf1 => ?_⟩
    · have hbase : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
          Φ (H₀ x) = H₀ (Φ x) + (2 * Real.pi * (k2.1 + k_q : ℤ), 2 * Real.pi * (k2.2 + k_p : ℤ)) := by
        filter_upwards [hinter0] with x hx
        have hΨx : Ψ (z_lift + x) = R_lift (z_lift + Φ x) + (2 * Real.pi * a₀, 2 * Real.pi * b₀) := by
          dsimp only [Φ]; rw [add_sub_cancel, hR_right_inv]; ext <;> simp
        have hLHS : Φ (H₀ x) = R_lift_inv (scheduleLiftIter A d j₀.val n (R_lift (z_lift + Φ x)) +
            (2 * Real.pi * shift1.1, 2 * Real.pi * shift1.2)) - z_lift := by
          conv_lhs => dsimp only [Φ]
          rw [hx, hΨx, hk1, hshift_eq]
        rw [hLHS, hk2, hR_conj_0 hf0]
        dsimp only [H₀, H1]; ext <;> simp <;> ring
      have h0 := hbase.self_of_nhds
      rw [hH₀0, hΦ0, hH₀0, zero_add] at h0
      filter_upwards [hbase] with x hx; rw [hx, ← h0, add_zero]
    · obtain ⟨k3, hk3⟩ := scheduleLiftIter_shift A d i₀.val n k2
      have hstep : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
          H₀ (Φ (H₀ x)) = Φ x + (2 * Real.pi * (k3.1 - k_q : ℤ), 2 * Real.pi * (k3.2 - k_p : ℤ)) := by
        filter_upwards [hinter0] with x hx
        have hΨx : Ψ (z_lift + x) = R_lift (z_lift + Φ x) + (2 * Real.pi * a₀, 2 * Real.pi * b₀) := by
          dsimp only [Φ]; rw [add_sub_cancel, hR_right_inv]; ext <;> simp
        have hΦH : z_lift + Φ (H₀ x) =
            R_lift_inv (scheduleLiftIter A d j₀.val n (R_lift (z_lift + Φ x))) +
              (2 * Real.pi * k2.1, 2 * Real.pi * k2.2) := by
          conv_lhs => dsimp only [Φ]
          rw [add_sub_cancel, hx, hΨx, hk1, hshift_eq, hk2]
        dsimp only [H₀, H1]; rw [hΦH, hk3, hR_conj_1 hf1]
        ext <;> simp <;> ring
      have h0 := hstep.self_of_nhds
      rw [hH₀0, hΦ0, hH₀0, zero_add] at h0
      filter_upwards [hstep] with x hx; rw [hx, ← h0, add_zero]
  -- Step 4: Apply `fourPhase_birkhoff_det_step` to conclude `(fderiv ℝ Φ 0).det = (-1)^f.val`
  have hΦ_det_ne : (fderiv ℝ Φ 0).det ≠ 0 := by
    rw [hΦ_det_eq]; exact mul_ne_zero (by fin_cases f <;> simp) hΨ_det
  have hdet_ok := fourPhase_birkhoff_det_step hγ hd hA hnot2 hn hper_z hz_per hhyp
    hΦ_an hΦ0 hΦ_det_ne f hΦ_inter
  rw [hΦ_det_eq] at hdet_ok
  fin_cases f <;> simp at hdet_ok <;> linarith

end FourPhaseOrientation

end SmallParameterStandardMap.Rigidity.R08
