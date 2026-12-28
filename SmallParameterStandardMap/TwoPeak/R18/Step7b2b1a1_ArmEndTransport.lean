module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3b2_SinglePeakHyp

@[expose] public section

/-!
# `R18` Step 7b2b1a1: Arm End-Vector Transport & Canonical Expanding-Vector Limit (`R07` L132–137)

Exports `arm_end_recenter_and_E_tendsto`: upgrades `arm_end_recentering_of_bounded_shift` to ALSO
prove that the transported physical expanding vector
`matApp (transferMat returnDeriv (orb' n) (o'_end n) (base n)) (E'_end n)` converges to
`matApp (limInwardFrame isLeft (limX w 0).1) (canonRecenter τ X).E`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma tendsto_of_subseq_subseq_aet {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {x : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => f (φ (ψ n))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot; push Not at hnot
  obtain ⟨U, hU_nhds, hU_not⟩ := hnot
  have hfreq : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ∉ U := by
    intro N; by_contra hall; push Not at hall
    exact hU_not (Filter.eventually_atTop.mpr ⟨N, hall⟩)
  let φ : ℕ → ℕ := fun k => Nat.recOn k (Classical.choose (hfreq 0)) (fun _ prev => Classical.choose (hfreq (prev + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hfreq (φ k + 1))).1
  have hφ_out : ∀ k, f (φ k) ∉ U := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ k => exact (Classical.choose_spec (hfreq (φ k + 1))).2
  obtain ⟨ψ, _, hψ_lim⟩ := h φ hφ_mono
  obtain ⟨k, hk⟩ := (hψ_lim.eventually hU_nhds).exists
  exact hφ_out (ψ k) hk

private lemma tendsto_transferMat_aet {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {orb' : ℕ → ℤ → Torus} {base : ℕ → ℤ} {M_lim : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n))
    (hdet_lim : ∀ k : ℤ, (M_lim k).det = 1)
    (hder : ∀ k : ℤ, Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + k))) atTop (𝓝 (M_lim k)))
    (a c : ℤ) :
    Tendsto (fun n => transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + c)) atTop
      (𝓝 (transferMat M_lim id a c)) := by
  have hdet_n : ∀ n (k : ℤ), ((F.sec (ks n)).returnDeriv (orb' n k)).det = 1 :=
    fun n k => ((SD n).good_germs (orb' n k) (horb' n k)).2.2.2.2.1
  have hinv_adj : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 →
      M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := fun M hM => by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rw [Matrix.det_fin_two] at hM <;> linarith
  have hfwd : ∀ (s : ℤ) (m : ℕ),
      Tendsto (fun n => forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m) atTop
        (𝓝 (forwardTransfer M_lim id s m)) := fun s m => by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ r ih =>
      simp only [forwardTransfer, id_eq]
      have h1' : Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + s + (r : ℤ))))
          atTop (𝓝 (M_lim (s + (r : ℤ)))) := by simpa only [add_assoc] using hder (s + (r : ℤ))
      exact h1'.mul ih
  by_cases hac : a ≤ c
  · have hsub : ∀ n, base n + c - (base n + a) = c - a := fun n => by omega
    have hle : ∀ n, base n + a ≤ base n + c := fun n => by omega
    simp only [transferMat, hac, hle, ↓reduceIte, hsub]
    exact hfwd a (c - a).toNat
  · have hlt : ∀ n, ¬ (base n + a ≤ base n + c) := fun n => by omega
    have hsub : ∀ n, base n + a - (base n + c) = a - c := fun n => by omega
    have hinv_fwd : ∀ (s : ℤ) (m : ℕ),
        Tendsto (fun n => (forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m)⁻¹) atTop
          (𝓝 (forwardTransfer M_lim id s m)⁻¹) := fun s m => by
      have hdet_f : ∀ n (r : ℕ), (forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) r).det = 1 := fun n r => by
        induction r with
        | zero => simp [forwardTransfer]
        | succ t ih => simp only [forwardTransfer, Matrix.det_mul, hdet_n, ih, mul_one]
      have hdet_l : ∀ r : ℕ, (forwardTransfer M_lim id s r).det = 1 := fun r => by
        induction r with
        | zero => simp [forwardTransfer]
        | succ t ih => simp only [forwardTransfer, id_eq, Matrix.det_mul, hdet_lim, ih, mul_one]
      have hf := hfwd s m
      refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
      have hent : ∀ i j : Fin 2, Tendsto (fun n => forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m i j) atTop
          (𝓝 (forwardTransfer M_lim id s m i j)) := fun i j => (continuous_apply_apply i j).tendsto _ |>.comp hf
      have hn : ∀ n, (forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m)⁻¹ p q =
          !![forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 1 1,
             -(forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 0 1);
             -(forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 1 0),
             forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 0 0] p q := fun n =>
        congrArg (fun M => M p q) (hinv_adj _ (hdet_f n m))
      have hl : (forwardTransfer M_lim id s m)⁻¹ p q =
          !![forwardTransfer M_lim id s m 1 1, -(forwardTransfer M_lim id s m 0 1);
             -(forwardTransfer M_lim id s m 1 0), forwardTransfer M_lim id s m 0 0] p q :=
        congrArg (fun M => M p q) (hinv_adj _ (hdet_l m))
      simp_rw [hn, hl]
      fin_cases p <;> fin_cases q
      · exact hent 1 1
      · exact (hent 0 1).neg
      · exact (hent 1 0).neg
      · exact hent 0 0
    simp only [transferMat, hac, hlt, ↓reduceIte, hsub]
    exact hinv_fwd c (a - c).toNat

private lemma scheduleMap_canon_step_aet {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (τ : ℝ) (j : ℤ) :
    scheduleMap A d (⟨(i₀ + j).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ j τ)) =
      (⟨(i₀ + (j + 1)).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ (j + 1) τ)) := by
  rw [C.transport j τ]
  unfold scheduleMap scheduleLift radianLiftProj
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ rfl)
  · cases d with
    | constant => simp [SineSchedule.period, Nat.mod_one]
    | alternating γ => simp only [SineSchedule.period]; omega
  · have hsin : sineRad ((C.Γ j τ).1 : RadianCircle) = Real.sin (C.Γ j τ).1 := rfl
    have hper : d.entry ((i₀ + j).natAbs % d.period) = d.entry (i₀ + j).natAbs := by
      cases d with | constant => rfl | alternating γ => simp [SineSchedule.entry, SineSchedule.period]
    simp only [hsin, hper, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    congr 1; ring

private lemma goodLim_inward_sheet_and_mod {D_plus D_minus C₁ C_act : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C_act)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (u_lim : ℝ) :
    let X := limInwardCrossing hDp hDm hC isLeft w u_lim
    let s₀ := (limX w 0).1
    (0 < s₀ → ∀ j : ℤ,
      (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1) ∧
    (∀ j : ℤ,
      ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1) := by
  intro X s₀
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs0 : s₀ ≠ 0 := hG0.1
  have hlim_step : ∀ j : ℤ, limX w (j + 1) = limitingMap D_plus D_minus (limX w j) := fun j => by
    rw [hw.2.1 (j + 1), hw.2.1 j]; exact (limSys D_plus D_minus hC).orb_add_one hG0 j
  have hinw_step : ∀ j : ℤ,
      limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1))) =
        limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then j else -j))) := fun j => by
    cases isLeft
    · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
      have h1 := hlim_step (-(j + 1)); rw [show -(j + 1) + 1 = -j by omega] at h1
      have h2 := congrArg (limitingInvMap D_plus D_minus) h1; rw [limitingInvMap_left_inv] at h2
      rw [← h2, limitingRightRev_limitingInvMap D_plus D_minus (by rw [limX_fst_eq hw]; exact hs0)]
    · exact hlim_step j
  have hsh_step : ∀ j : ℤ,
      (limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1)))).2.1 =
        if 0 < s₀ then (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1
        else !(limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 := fun j => by
    rw [hinw_step j]
    have h1 : (limInwardState isLeft (limX w (if isLeft then j else -j))).1 = s₀ := by
      cases isLeft <;> simp [limInwardState, limitingRightRev, limX_fst_eq hw, s₀]
    simp [limitingMap, h1, hs0]
  have hsh_const : 0 < s₀ → ∀ j : ℤ,
      (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun hpos j => by
    have hf : ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun m => by
      induction m with
      | zero => simp
      | succ r ih => rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hsh_step]; simp only [hpos, ↓reduceIte]; exact ih
    have hb : ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then -(m : ℤ) else -(-(m : ℤ))))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun m => by
      induction m with
      | zero => simp
      | succ r ih =>
        have hst := hsh_step (-((r + 1 : ℕ) : ℤ)); rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at hst
        simp only [hpos, ↓reduceIte] at hst; exact hst.symm.trans ih
    by_cases hj : 0 ≤ j
    · have := hf j.toNat; rwa [Int.toNat_of_nonneg hj] at this
    · have := hb (-j).toNat; rwa [show -(((-j).toNat : ℤ)) = j by omega] at this
  refine ⟨hsh_const, fun j => ?_⟩
  have h0 : ((X.point.1.val : ℤ) + 0).natAbs % X.label.schedule.period =
      limIdxValAt s₀ (limInwardState isLeft (limX w 0)).2.1 := by
    simp only [add_zero, Int.natAbs_natCast]
    have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
    simpa only [X, limInwardCrossing, mkLimitingCrossing, limPointAt, h1] using Nat.mod_eq_of_lt X.point.1.isLt
  have hper : X.label.schedule.period = if 0 < s₀ then 1 else 2 := by
    dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limSchedule]
    have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
    rw [h1]; split_ifs <;> rfl
  generalize (X.point.1 : ℕ) = idx at h0 ⊢; rw [hper] at h0 ⊢
  by_cases hpos : 0 < s₀
  · simp only [hpos, ↓reduceIte, Nat.mod_one, limIdxValAt]
  · simp only [hpos, ↓reduceIte] at h0 ⊢
    have hf : ∀ m : ℕ, ((idx : ℤ) + (m : ℤ)).natAbs % 2 =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 := fun m => by
      induction m with
      | zero => simpa using h0
      | succ r ih =>
        rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hsh_step (r : ℤ)]
        simp only [hpos, ↓reduceIte, limIdxValAt] at ih ⊢
        cases hbr : (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).2.1 <;>
          simp only [hbr, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> omega
    have hb : ∀ m : ℕ, ((idx : ℤ) + -(m : ℤ)).natAbs % 2 =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then -(m : ℤ) else -(-(m : ℤ))))).2.1 := fun m => by
      induction m with
      | zero => simpa using h0
      | succ r ih =>
        have hst := hsh_step (-((r + 1 : ℕ) : ℤ)); rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at hst
        simp only [hpos, ↓reduceIte] at hst; rw [hst] at ih
        simp only [limIdxValAt, hpos, ↓reduceIte] at ih ⊢
        cases hbr : (limInwardState isLeft (limX w (if isLeft then -((r + 1 : ℕ) : ℤ) else -(-((r + 1 : ℕ) : ℤ))))).2.1 <;>
          simp only [hbr, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> omega
    by_cases hj : 0 ≤ j
    · have := hf j.toNat; rwa [Int.toNat_of_nonneg hj] at this
    · have := hb (-j).toNat; rwa [show -(((-j).toNat : ℤ)) = j by omega] at this

private lemma physTransfer_conj_shiftDate {D_plus D_minus C₁ C_act : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C_act)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (u_lim : ℝ)
    {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    (C_curv : CanonicalStableCurve (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val z₀
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.multiplier)
    (τ : ℝ) (k : ℤ) (W : LabeledCrossing (D_minus / D_plus))
    (hWlbl : W.label = (limInwardCrossing hDp hDm hC isLeft w u_lim).label)
    (hWpt1 : W.point.1.val = (((limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val : ℤ) + k).natAbs %
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule.period)
    (hWpt2 : W.point.2 = radianLiftProj (C_curv.Γ k τ)) :
    matApp (transferMat (limitingPhysDeriv D_plus D_minus)
      (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ) (if isLeft then k else -k) 0)
      (matApp (limInwardFrame isLeft (limX w 0).1) W.E) =
    matApp (limInwardFrame isLeft (limX w 0).1) (W.shiftDate (-k)).E := by
  let X := limInwardCrossing hDp hDm hC isLeft w u_lim
  let x' := canonPhysState hDp hDm hC isLeft w u_lim C_curv τ
  let s₀ := (limX w 0).1
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs0 : s₀ ≠ 0 := hG0.1
  obtain ⟨hx'_s, hx'_orb, _, _⟩ := canonCurve_phys_state_and_vel hDp hDm hC isLeft hw u_lim hz₀ C_curv τ
  obtain ⟨hsh_const, hmod_all⟩ := goodLim_inward_sheet_and_mod hDp hDm hC isLeft hw u_lim
  have hdetF : (limInwardFrame isLeft s₀).det ≠ 0 := by
    rw [limInwardFrame_det]; exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hinvF : limInwardFrame isLeft s₀ * limInwardFrameInv isLeft s₀ = 1 := by
    rw [limInwardFrameInv_eq hs0]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF)
  have hdetP : ∀ i : ℤ, (limitingPhysDeriv D_plus D_minus (x' i)).det = 1 := fun i => by
    have hne : (x' i).1 ≠ 0 := (hx'_s i).symm ▸ hs0
    unfold limitingPhysDeriv; simp only [hne, ↓reduceIte]
    have hdetA : (actionFrame (x' i).1).det ≠ 0 := by
      rw [actionFrame_det, hx'_s]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
    have hdetL : (limitingAngleDeriv D_plus D_minus (x' i)).det = 1 := by
      simp only [limitingAngleDeriv, hne, ↓reduceIte, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hdetA]
  have hstep_conj : ∀ (j : ℤ) (v : ℝ × ℝ),
      matApp (limInwardFrame isLeft s₀)
        (matApp (scheduleDerivMat X.label.scale X.label.schedule
          (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
            radianLiftProj (C_curv.Γ j τ))) v) =
      matApp (transferMat (limitingPhysDeriv D_plus D_minus) x'
        (if isLeft then j else -j) (if isLeft then j + 1 else -(j + 1)))
        (matApp (limInwardFrame isLeft s₀) v) := fun j v => by
    have hmat_eq : scheduleDerivMat X.label.scale X.label.schedule
        (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
          radianLiftProj (C_curv.Γ j τ)) =
        scheduleLiftDeriv X.label.scale X.label.schedule ((X.point.1.val : ℤ) + j) (C_curv.Γ j τ) := by
      unfold scheduleLiftDeriv scheduleDerivMat radianLiftProj
      have hcos : cosRad ((C_curv.Γ j τ).1 : RadianCircle) = Real.cos (C_curv.Γ j τ).1 := rfl
      have hper : ∀ (d : SineSchedule) (n : ℕ), d.entry (n % d.period) = d.entry n := fun d n => by
        cases d with | constant => rfl | alternating γ => simp [SineSchedule.entry, SineSchedule.period]
      rw [hcos, hper]
    rw [hmat_eq]
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh_eq : (limInwardState false (x' (-j))).2.1 = (limInwardState false (limX w (-j))).2.1 := by
        dsimp only [x', canonPhysState]; simp [limInwardState, limitingRightRev_involutive]
      have hlbl_eq : limLabel hDp hDm false (limInwardState false (x' (-j))) = X.label := by
        have h1 : (limInwardState false (x' (-j))).1 = s₀ := hx'_s (-j)
        have h0 : (limInwardState false (limX w 0)).1 = s₀ := rfl
        dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limScale, limSchedule, limMult]
        simp only [h1, h0]
        by_cases hpos : 0 < s₀
        · have hsh0 := hsh_const hpos j; simp only [Bool.false_eq_true, ↓reduceIte] at hsh0
          simp only [hpos, ↓reduceIte, hsh_eq, hsh0]
        · simp only [hpos, ↓reduceIte]
      have hxs : (x' (-j)).1 = s₀ := hx'_s (-j)
      have hconj := limInward_step_deriv_conj hDp hDm false (x := x' (-j)) (hxs.symm ▸ hs0)
        ((X.point.1.val : ℤ) + j) (C_curv.Γ j τ)
        (by dsimp only [x', canonPhysState]; simp [limInwardState, limitingRightRev_involutive])
        (by rw [hlbl_eq, hsh_eq]; simpa [limInwardState, limitingRightRev, hxs] using hmod_all j)
      simp only [hlbl_eq, hxs, Bool.false_eq_true, ↓reduceIte] at hconj
      have hinv_j : limitingInvMap D_plus D_minus (x' (-j)) = x' (-(j + 1)) := by
        have h1 : x' (-j) = limitingMap D_plus D_minus (x' (-(j + 1))) := by
          simpa [show -(j + 1) + 1 = -j by omega] using hx'_orb (-(j + 1))
        rw [h1, limitingInvMap_left_inv]
      rw [hinv_j] at hconj
      have htr_eq : transferMat (limitingPhysDeriv D_plus D_minus) x' (-j) (-(j + 1)) =
          (limitingPhysDeriv D_plus D_minus (x' (-(j + 1))))⁻¹ := by
        rw [transferMat_inv_eq hdetP (-(j + 1)) (-j), show -j = -(j + 1) + 1 by omega]
        simp [transferMat, forwardTransfer]
      rw [hconj, htr_eq]
      change sl2MatApp _ (sl2MatApp _ v) = sl2MatApp _ (sl2MatApp _ v)
      rw [← sl2MatApp_mul, ← sl2MatApp_mul]; congr 1
      calc limInwardFrame false s₀ * (limInwardFrameInv false s₀ * (limitingPhysDeriv D_plus D_minus (x' (-(j + 1))))⁻¹ * limInwardFrame false s₀)
          = (limInwardFrame false s₀ * limInwardFrameInv false s₀) * (limitingPhysDeriv D_plus D_minus (x' (-(j + 1))))⁻¹ * limInwardFrame false s₀ := by
            simp only [Matrix.mul_assoc]
        _ = (limitingPhysDeriv D_plus D_minus (x' (-(j + 1))))⁻¹ * limInwardFrame false s₀ := by rw [hinvF, Matrix.one_mul]
    · simp only [↓reduceIte]
      have hsh_eq : (limInwardState true (x' j)).2.1 = (limInwardState true (limX w j)).2.1 := by
        dsimp only [x', canonPhysState]; simp [limInwardState]
      have hlbl_eq : limLabel hDp hDm true (limInwardState true (x' j)) = X.label := by
        have h1 : (limInwardState true (x' j)).1 = s₀ := hx'_s j
        have h0 : (limInwardState true (limX w 0)).1 = s₀ := rfl
        dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limScale, limSchedule, limMult]
        simp only [h1, h0]
        by_cases hpos : 0 < s₀
        · have hsh0 := hsh_const hpos j; simp only [↓reduceIte] at hsh0
          simp only [hpos, ↓reduceIte, hsh_eq, hsh0]
        · simp only [hpos, ↓reduceIte]
      have hxs : (x' j).1 = s₀ := hx'_s j
      have hconj := limInward_step_deriv_conj hDp hDm true (x := x' j) (hxs.symm ▸ hs0)
        ((X.point.1.val : ℤ) + j) (C_curv.Γ j τ)
        (by dsimp only [x', canonPhysState]; simp [limInwardState])
        (by rw [hlbl_eq, hsh_eq]; simpa [limInwardState, hxs] using hmod_all j)
      simp only [hlbl_eq, hxs, ↓reduceIte] at hconj
      have htr_eq : transferMat (limitingPhysDeriv D_plus D_minus) x' j (j + 1) = limitingPhysDeriv D_plus D_minus (x' j) := by
        simp [transferMat, forwardTransfer]
      rw [hconj, htr_eq]
      change sl2MatApp _ (sl2MatApp _ v) = sl2MatApp _ (sl2MatApp _ v)
      rw [← sl2MatApp_mul, ← sl2MatApp_mul]; congr 1
      calc limInwardFrame true s₀ * (limInwardFrameInv true s₀ * limitingPhysDeriv D_plus D_minus (x' j) * limInwardFrame true s₀)
          = (limInwardFrame true s₀ * limInwardFrameInv true s₀) * limitingPhysDeriv D_plus D_minus (x' j) * limInwardFrame true s₀ := by
            simp only [Matrix.mul_assoc]
        _ = limitingPhysDeriv D_plus D_minus (x' j) * limInwardFrame true s₀ := by rw [hinvF, Matrix.one_mul]
  have hstep_fwd : ∀ (j : ℤ) (U : LabeledCrossing (D_minus / D_plus)), U.label = X.label →
      U.point.1.val = ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period →
      U.point.2 = radianLiftProj (C_curv.Γ j τ) →
      U.stepFwd.label = X.label ∧
      U.stepFwd.point.1.val = ((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period ∧
      U.stepFwd.point.2 = radianLiftProj (C_curv.Γ (j + 1) τ) ∧
      matApp (limInwardFrame isLeft s₀) U.stepFwd.E =
        matApp (transferMat (limitingPhysDeriv D_plus D_minus) x'
          (if isLeft then j else -j) (if isLeft then j + 1 else -(j + 1)))
          (matApp (limInwardFrame isLeft s₀) U.E) := fun j U hUl hUp1 hUp2 => by
    cases U with | mk lbl pt E Y hbr =>
    dsimp only at hUl hUp1 hUp2; subst hUl
    have hpt_eq : pt = (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period,
        Nat.mod_lt _ X.label.schedule.period_pos⟩, radianLiftProj (C_curv.Γ j τ)) :=
      Prod.ext (Fin.ext hUp1) hUp2
    subst hpt_eq
    have hpt_f := scheduleMap_canon_step_aet C_curv τ j
    refine ⟨rfl, by dsimp only [LabeledCrossing.stepFwd]; rw [hpt_f], by dsimp only [LabeledCrossing.stepFwd]; rw [hpt_f], ?_⟩
    exact hstep_conj j E
  have hstep_bwd : ∀ (j : ℤ) (U : LabeledCrossing (D_minus / D_plus)), U.label = X.label →
      U.point.1.val = ((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period →
      U.point.2 = radianLiftProj (C_curv.Γ (j + 1) τ) →
      U.stepBwd.label = X.label ∧
      U.stepBwd.point.1.val = ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period ∧
      U.stepBwd.point.2 = radianLiftProj (C_curv.Γ j τ) ∧
      matApp (limInwardFrame isLeft s₀) U.stepBwd.E =
        matApp (transferMat (limitingPhysDeriv D_plus D_minus) x'
          (if isLeft then j + 1 else -(j + 1)) (if isLeft then j else -j))
          (matApp (limInwardFrame isLeft s₀) U.E) := fun j U hUl hUp1 hUp2 => by
    have hstep_b_pt : U.stepBwd.label = X.label ∧
        U.stepBwd.point.1.val = ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period ∧
        U.stepBwd.point.2 = radianLiftProj (C_curv.Γ j τ) := by
      cases U with | mk lbl pt E Y hbr =>
      dsimp only at hUl hUp1 hUp2; subst hUl
      have hpt_eq : pt = (⟨((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period,
          Nat.mod_lt _ X.label.schedule.period_pos⟩, radianLiftProj (C_curv.Γ (j + 1) τ)) :=
        Prod.ext (Fin.ext hUp1) hUp2
      subst hpt_eq
      have hpt_b : scheduleInvMap X.label.scale X.label.schedule
          (⟨((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
            radianLiftProj (C_curv.Γ (j + 1) τ)) =
          (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
            radianLiftProj (C_curv.Γ j τ)) := by
        rw [← scheduleMap_canon_step_aet C_curv τ j]
        have h1 : (scheduleInvMap X.label.scale X.label.schedule (scheduleMap X.label.scale X.label.schedule
            (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
              radianLiftProj (C_curv.Γ j τ)))).1.val =
            ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period ∧
          (scheduleInvMap X.label.scale X.label.schedule (scheduleMap X.label.scale X.label.schedule
            (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
              radianLiftProj (C_curv.Γ j τ)))).2 = radianLiftProj (C_curv.Γ j τ) := by
          have h0 := congrArg (fun W : LabeledCrossing (D_minus / D_plus) => (W.point.1.val, W.point.2))
            (shiftDate_neg_cancel (Int.negSucc 0)
              { label := X.label
                point := (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
                  radianLiftProj (C_curv.Γ j τ))
                E := X.E, Y := X.Y, bracket_one := X.bracket_one })
          exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
        exact Prod.ext (Fin.ext h1.1) h1.2
      exact ⟨rfl, by dsimp only [LabeledCrossing.stepBwd]; rw [hpt_b], by dsimp only [LabeledCrossing.stepBwd]; rw [hpt_b]⟩
    refine ⟨hstep_b_pt.1, hstep_b_pt.2.1, hstep_b_pt.2.2, ?_⟩
    have hf := (hstep_fwd j U.stepBwd hstep_b_pt.1 hstep_b_pt.2.1 hstep_b_pt.2.2).2.2.2
    have hfb : U.stepBwd.stepFwd = U := shiftDate_neg_cancel 1 U
    rw [hfb] at hf
    have hmul := congrArg (matApp (transferMat (limitingPhysDeriv D_plus D_minus) x'
      (if isLeft then j + 1 else -(j + 1)) (if isLeft then j else -j))) hf
    change matApp _ _ = sl2MatApp _ (sl2MatApp _ _) at hmul
    rw [← sl2MatApp_mul, transferMat_mul_of_det_one hdetP,
      show transferMat (limitingPhysDeriv D_plus D_minus) x' (if isLeft then j else -j) (if isLeft then j else -j) = 1 by
        simp [transferMat, forwardTransfer], sl2MatApp_one] at hmul
    exact hmul.symm
  cases k with
  | ofNat m =>
    have hnb : ∀ (n : ℕ) (U : LabeledCrossing (D_minus / D_plus)), U.label = X.label →
        U.point.1.val = ((X.point.1.val : ℤ) + (n : ℤ)).natAbs % X.label.schedule.period →
        U.point.2 = radianLiftProj (C_curv.Γ (n : ℤ) τ) →
        matApp (transferMat (limitingPhysDeriv D_plus D_minus) x' (if isLeft then (n : ℤ) else -(n : ℤ)) 0)
          (matApp (limInwardFrame isLeft s₀) U.E) =
        matApp (limInwardFrame isLeft s₀) (LabeledCrossing.stepBwd^[n] U).E := fun n => by
      induction n with
      | zero =>
        intro U _ _ _
        simp only [Nat.cast_zero, neg_zero, ite_self, Function.iterate_zero, id_eq,
          show transferMat (limitingPhysDeriv D_plus D_minus) x' 0 0 = 1 by simp [transferMat, forwardTransfer]]
        exact sl2MatApp_one _
      | succ r ih =>
        intro U hUl hUp1 hUp2
        rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl] at hUp1 hUp2 ⊢
        obtain ⟨hl1, hp1, hp2, hE1⟩ := hstep_bwd (r : ℤ) U hUl hUp1 hUp2
        rw [Function.iterate_succ_apply, ← ih U.stepBwd hl1 hp1 hp2, hE1]
        change sl2MatApp _ _ = sl2MatApp _ (sl2MatApp _ _)
        rw [← sl2MatApp_mul, transferMat_mul_of_det_one hdetP]
    cases m with
    | zero => exact hnb 0 W hWlbl hWpt1 hWpt2
    | succ r => exact hnb (r + 1) W hWlbl hWpt1 hWpt2
  | negSucc m =>
    have hnf : ∀ (n : ℕ) (U : LabeledCrossing (D_minus / D_plus)), U.label = X.label →
        U.point.1.val = ((X.point.1.val : ℤ) + -(n : ℤ)).natAbs % X.label.schedule.period →
        U.point.2 = radianLiftProj (C_curv.Γ (-(n : ℤ)) τ) →
        matApp (transferMat (limitingPhysDeriv D_plus D_minus) x' (if isLeft then -(n : ℤ) else -(-(n : ℤ))) 0)
          (matApp (limInwardFrame isLeft s₀) U.E) =
        matApp (limInwardFrame isLeft s₀) (LabeledCrossing.stepFwd^[n] U).E := fun n => by
      induction n with
      | zero =>
        intro U _ _ _
        simp only [Nat.cast_zero, neg_zero, ite_self, Function.iterate_zero, id_eq,
          show transferMat (limitingPhysDeriv D_plus D_minus) x' 0 0 = 1 by simp [transferMat, forwardTransfer]]
        exact sl2MatApp_one _
      | succ r ih =>
        intro U hUl hUp1 hUp2
        obtain ⟨hl1, hp1, hp2, hE1⟩ := hstep_fwd (-((r + 1 : ℕ) : ℤ)) U hUl hUp1 hUp2
        have hrew : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
        rw [hrew] at hp1 hp2 hE1
        rw [Function.iterate_succ_apply, ← ih U.stepFwd hl1 hp1 hp2, hE1]
        change sl2MatApp _ _ = sl2MatApp _ (sl2MatApp _ _)
        rw [← sl2MatApp_mul, transferMat_mul_of_det_one hdetP]
    have hneg : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hneg] at hWpt1 hWpt2
    have hsh_eq : W.shiftDate (-(Int.negSucc m : ℤ)) = LabeledCrossing.stepFwd^[m + 1] W := rfl
    rw [hsh_eq]
    simpa only [hneg] using hnf (m + 1) W hWlbl hWpt1 hWpt2

/-- Upgrades `arm_end_recentering_of_bounded_shift` to also prove convergence of the transported
physical expanding vector `transferMat returnDeriv (orb' n) (o'_end n) (base n) • E'_end n` to
`matApp (limInwardFrame isLeft (limX w 0).1) (canonRecenter τ X).E`. -/
theorem arm_end_recenter_and_E_tendsto {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {B_lift : ℕ → ℕ → Set (ℝ × ℝ)} {B_torus : ℕ → Set Torus}
    (hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0)
    (hB_step : ∀ n (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier (ks n) → p ∈ stepBall F (ks n) z →
      p ∈ B_lift n m → ∀ k_int : ℤ,
        ((stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).2) ∈ B_lift n (m + 1))
    (hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks n) → z' ∉ B_torus n →
      (F.phaseLift (ks n) z', (F.sec (ks n)).energy z') ∉ B_lift n m)
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {C_B C_T d_min κ m_cut : ℝ}
    (hCB_eq : ∀ n, (ctx n).C_B = C_B) (hCT_eq : ∀ n, (ctx n).C_T = C_T)
    (hdmin_eq : ∀ n, (ctx n).d_min = d_min) (hκ_eq : ∀ n, (ctx n).κ = κ)
    (hmcut_eq : ∀ n, (ctx n).m_cut = m_cut)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hblk : ∀ n, HasArmBlockChain (ctx n).Δ (ctx n).T (ctx n).j (ctx n).p
      (if isLeft then 0 else (ctx n).j) (ctx n).κ (ctx n).M_cut)
    (hstep_pk : ∀ᶠ n in atTop, (F.sec (ks n)).stepBound ((ctx n).orb ((ctx n).p : ℤ)) <
      Real.exp ((1 - 14 * armPropEps κ) * (ctx n).Δ (ctx n).p))
    {w w' : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (u_lim u'_lim : ℝ) {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    {χ χ' : ℝ}
    (hreg : IsScheduleRegular (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y χ)
    (hXE : (limInwardCrossing hDp hDm hC isLeft w u_lim).E = limInwardVec isLeft w u_lim)
    (hreg' : IsScheduleRegular (limInwardCrossing hDp hDm hC isLeft w' u'_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).point
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).E
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).Y χ')
    (hX'E : (limInwardCrossing hDp hDm hC isLeft w' u'_lim).E = limInwardVec isLeft w' u'_lim)
    (C_curv : CanonicalStableCurve (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val z₀
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.multiplier)
    (hfast : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n)
      ((ctx n).orb ((if isLeft then 0 else ((ctx n).j : ℤ)) + i))) atTop (𝓝 (limX w i)))
    (hH_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus C₁ w i - u_lim)))
    (he_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).e ((if isLeft then 0 else ((ctx n).j : ℤ)) + i)) atTop (𝓝 (limE w i)))
    {orb' : ℕ → ℤ → Torus} {t_seq : ℕ → ℝ} {τ : ℝ}
    (ht_lim : Tendsto t_seq atTop (𝓝 τ))
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n) ∧ orb' n (i + 1) = (F.sec (ks n)).returnMap (orb' n i))
    (hnotB : ∀ n, orb' n ((ctx n).p : ℤ) ∉ B_torus n)
    (hanc : ∀ n,
      (F.sec (ks n)).sheet (orb' n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb' n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) =
        (t_seq n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb' n ((ctx n).p : ℤ)) + (m₀ : ℝ) -
        F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_seq n • (ctx n).X₀ (ctx n).p).1)
    {o'_end : ℕ → ℤ} {R_bd : ℕ}
    (hshift_bd : ∀ᶠ n in atTop, |o'_end n - (if isLeft then 0 else ((ctx n).j : ℤ))| ≤ (R_bd : ℤ))
    (hfast' : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (o'_end n))) atTop (𝓝 (limX w' 0)))
    {E'_end : ℕ → ℝ × ℝ}
    (hE'_lim : Tendsto E'_end atTop (𝓝 (Real.exp (-u'_lim) • limE w' 0)))
    (hbr_lim : Tendsto (fun n => det2 (E'_end n)
      (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (o'_end n))
        ((ctx n).X₀ (ctx n).p))) atTop (𝓝 1)) :
    let X := limInwardCrossing hDp hDm hC isLeft w u_lim
    let X' := limInwardCrossing hDp hDm hC isLeft w' u'_lim
    let base : ℕ → ℤ := fun n => if isLeft then 0 else ((ctx n).j : ℤ)
    IsCanonicalRecentering X X' τ ∧
    Tendsto (fun n => matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_end n) (base n)) (E'_end n))
      atTop (𝓝 (matApp (limInwardFrame isLeft (limX w 0).1) (canonRecenter τ X).E)) := by
  intro X X' base
  have hrec : IsCanonicalRecentering X X' τ := arm_end_recentering_of_bounded_shift hDp hDm hC hks_pos hks_lim hh_lim
    hDp_lim hDm_lim SD hB0 hB_step hB_avoid isLeft ctx hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk
    hw u_lim u'_lim hz₀ hreg hXE hreg' hX'E C_curv hfast hH_lim he_lim ht_lim horb' hnotB hanc hshift_bd hfast' hE'_lim hbr_lim
  refine ⟨hrec, ?_⟩
  obtain ⟨hpt_c, hY_c, χ_c, hreg_c⟩ := (canonRecenter_spec_of_recentering hrec).2.2 z₀ C_curv hz₀
  have hdisp := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid isLeft ctx hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk
    hw u_lim hz₀ hreg hXE C_curv hfast hH_lim he_lim ht_lim horb' hnotB hanc
  have hC_dec := canon_curve_deriv_tendsto_zero hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid isLeft ctx hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk
    hw u_lim hz₀ hreg hXE C_curv hfast hH_lim he_lim ht_lim horb' hnotB hanc
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  set s₀ : ℝ := (limX w 0).1; have hs0 : s₀ ≠ 0 := hG0.1
  obtain ⟨hx'_s, _, _, _⟩ := canonCurve_phys_state_and_vel hDp hDm hC isLeft hw u_lim hz₀ C_curv τ
  obtain ⟨hsh_const, hmod_all⟩ := goodLim_inward_sheet_and_mod hDp hDm hC isLeft hw u_lim
  have hdetP : ∀ i : ℤ, (limitingPhysDeriv D_plus D_minus (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ i)).det = 1 := fun i => by
    have hne : (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ i).1 ≠ 0 := (hx'_s i).symm ▸ hs0
    unfold limitingPhysDeriv; simp only [hne, ↓reduceIte]
    have hdetA : (actionFrame (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ i).1).det ≠ 0 := by
      rw [actionFrame_det, hx'_s]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
    have hdetL : (limitingAngleDeriv D_plus D_minus (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ i)).det = 1 := by
      simp only [limitingAngleDeriv, hne, ↓reduceIte, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hdetA]
  refine tendsto_of_subseq_subseq_aet fun φ₀ hφ₀_mono => ?_
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hφ₀_mono.tendsto_atTop.eventually hshift_bd)
  let shiftNat (m : ℕ) : ℕ := (o'_end (φ₀ (m + N₀)) - base (φ₀ (m + N₀)) + (R_bd : ℤ)).toNat
  have hsh_le : ∀ m, shiftNat m ≤ 2 * R_bd := fun m => by
    have h1 := hN₀ (m + N₀) (Nat.le_add_left N₀ m); dsimp only [shiftNat, base] at h1 ⊢; rw [abs_le] at h1; omega
  obtain ⟨ψ₀, c_sh, hψ₀_mono, _, hψ₀_eq⟩ := exists_subseq_const_of_le hsh_le
  let ψ (m : ℕ) : ℕ := ψ₀ m + N₀
  have hψ_mono : StrictMono ψ := fun a b hab => Nat.add_lt_add_right (hψ₀_mono hab) N₀
  let φ (m : ℕ) : ℕ := φ₀ (ψ m)
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
  let d_shift : ℤ := (c_sh : ℤ) - (R_bd : ℤ)
  have ho_eq : ∀ m, o'_end (φ m) = base (φ m) + d_shift := fun m => by
    have h1 := hN₀ (ψ m) (Nat.le_add_left N₀ _); have h2 := hψ₀_eq m
    dsimp only [shiftNat, base, φ, ψ] at h1 h2 ⊢; rw [abs_le] at h1; omega
  let k_inw : ℤ := if isLeft then d_shift else -d_shift
  have hd_eq_k : (if isLeft then k_inw else -k_inw) = d_shift := by cases isLeft <;> simp [k_inw]
  have hx'_eq : limX w' 0 = canonPhysState hDp hDm hC isLeft w u_lim C_curv τ d_shift := by
    have h1 : Tendsto (fun m => fastLiftOf h_mult F (ks (φ m)) (orb' (φ m) (base (φ m) + d_shift))) atTop (𝓝 (limX w' 0)) :=
      (hfast'.comp hφ_mono.tendsto_atTop).congr fun m => by dsimp only [Function.comp_apply]; rw [ho_eq m]
    exact tendsto_nhds_unique h1 ((hdisp d_shift).1.comp hφ_mono.tendsto_atTop)
  have hinw_eq : limInwardState isLeft (limX w' 0) =
      (s₀, (limInwardState isLeft (limX w (if isLeft then k_inw else -k_inw))).2.1, radianLiftProj (C_curv.Γ k_inw τ)) := by
    rw [hx'_eq]; unfold canonPhysState
    have hinv_inw : ∀ x : LimitingState, limInwardState isLeft (limInwardState isLeft x) = x := fun x => by
      cases isLeft
      · exact limitingRightRev_involutive x
      · rfl
    exact hinv_inw _
  have hlbl_eq : X'.label = X.label := by
    dsimp only [X, X', limInwardCrossing, mkLimitingCrossing, limLabel]
    have h1 : (limInwardState isLeft (limX w' 0)).1 = s₀ := by rw [hinw_eq]
    have h2 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
    have hsc : limScale D_plus D_minus (limInwardState isLeft (limX w' 0)) =
        limScale D_plus D_minus (limInwardState isLeft (limX w 0)) := by
      unfold limScale; rw [h1, h2]; by_cases hpos : 0 < s₀
      · simp only [hpos, ↓reduceIte, hinw_eq, hsh_const hpos k_inw]
      · simp only [hpos, ↓reduceIte]
    simp only [h1, h2, hsc]
  have hFE' : matApp (limInwardFrame isLeft s₀) X'.E = Real.exp (-u'_lim) • limE w' 0 := by
    rw [hX'E]; dsimp only [limInwardVec]
    have hs' : (limX w' 0).1 = s₀ := by
      have := congrArg Prod.fst hinw_eq; cases isLeft <;> simpa [limInwardState, limitingRightRev] using this
    rw [hs']
    have hdetF : (limInwardFrame isLeft s₀).det ≠ 0 := by
      rw [limInwardFrame_det]; exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
    have hinvR : limInwardFrame isLeft s₀ * limInwardFrameInv isLeft s₀ = 1 := by
      rw [limInwardFrameInv_eq hs0]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF)
    change sl2MatApp _ (_ • sl2MatApp _ _) = _
    rw [sl2MatApp_smul, ← sl2MatApp_mul, hinvR, sl2MatApp_one]
  have hbr_k : X.label.multiplier * det2 X'.E (deriv (C_curv.Γ k_inw) τ) = 1 := by
    have hdet_lim : Tendsto (fun m => det2 (E'_end (φ m))
        (matApp (transferMat (F.sec (ks (φ m))).returnDeriv (orb' (φ m)) ((ctx (φ m)).p : ℤ) (o'_end (φ m)))
          ((ctx (φ m)).X₀ (ctx (φ m)).p))) atTop
        (𝓝 (det2 (Real.exp (-u'_lim) • limE w' 0) (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ k_inw) τ)))) := by
      have hv' : Tendsto (fun m => matApp (transferMat (F.sec (ks (φ m))).returnDeriv (orb' (φ m))
          ((ctx (φ m)).p : ℤ) (o'_end (φ m))) ((ctx (φ m)).X₀ (ctx (φ m)).p)) atTop
          (𝓝 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ k_inw) τ))) :=
        ((hdisp d_shift).2.2.comp hφ_mono.tendsto_atTop).congr fun m => by dsimp only [Function.comp_apply]; rw [ho_eq m]
      have hdet_c : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2) :=
        ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
          ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
      exact (hdet_c.tendsto _).comp ((hE'_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hv')
    have h1 := tendsto_nhds_unique hdet_lim (hbr_lim.comp hφ_mono.tendsto_atTop)
    have hdetF : (limInwardFrame isLeft s₀).det = X.label.multiplier := by
      dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limMult]
      have hw0_s : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
      rw [hw0_s, limInwardFrame_det]; simp only [hs0, ↓reduceIte]
    rw [← hFE'] at h1
    have hdet_m : det2 (matApp (limInwardFrame isLeft s₀) X'.E)
        (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ k_inw) τ)) =
        (limInwardFrame isLeft s₀).det * det2 X'.E (deriv (C_curv.Γ k_inw) τ) := by
      simp [det2, matApp, Matrix.det_fin_two]; ring
    rw [hdet_m, hdetF] at h1; exact h1
  have hX'_pt : X'.point.1.val = ((X.point.1.val : ℤ) + k_inw).natAbs % X.label.schedule.period ∧
      X'.point.2 = radianLiftProj (C_curv.Γ k_inw τ) := by
    refine ⟨?_, ?_⟩
    · change limIdxValAt (limInwardState isLeft (limX w' 0)).1 (limInwardState isLeft (limX w' 0)).2.1 = _
      rw [hinw_eq]; exact (hmod_all k_inw).symm
    · change (limInwardState isLeft (limX w' 0)).2.2 = _; rw [hinw_eq]
  have hE0_eq : (X'.shiftDate (-k_inw)).E = (canonRecenter τ X).E := by
    have hreg₀ := isScheduleRegular_shiftDate (-k_inw) hreg'
    obtain ⟨hX₀_lbl, hX₀_pt1, hX₀_pt2, hX₀_br⟩ := shiftDate_pullback_canon C_curv τ k_inw X' hlbl_eq hX'_pt.1 hX'_pt.2 hbr_k
    have hbr_c : X.label.multiplier * det2 (canonRecenter τ X).E (deriv (C_curv.Γ 0) τ) = 1 := by
      rw [← hY_c]; exact (canonRecenter τ X).bracket_one
    have hY_eq : deriv (C_curv.Γ 0) τ = (X'.shiftDate (-k_inw)).Y := by
      generalize X'.shiftDate (-k_inw) = X₀ at hreg₀ hX₀_lbl hX₀_pt1 hX₀_pt2 hX₀_br
      cases X₀ with | mk lbl₀ pt₀ E₀ Y₀ hbr₀ =>
      dsimp only at hreg₀ hX₀_lbl hX₀_pt1 hX₀_pt2 hX₀_br; subst hX₀_lbl
      have hpt₀ : pt₀ = (X.point.1, radianLiftProj (C_curv.Γ 0 τ)) := Prod.ext (Fin.ext hX₀_pt1) hX₀_pt2
      subst hpt₀
      refine contracting_vec_unique_of_bracket hreg₀ hbr₀ hX₀_br (hC_dec.congr fun n => ?_)
      have hmod0 : (⟨(X.point.1.val : ℤ).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩ :
          Fin X.label.schedule.period) = X.point.1 := Fin.ext (by simp [Nat.mod_eq_of_lt X.point.1.isLt])
      rw [canon_deriv_transport C_curv τ n, hmod0]
    have hreg_c' : IsScheduleRegular X.label.scale X.label.schedule (X.point.1, radianLiftProj (C_curv.Γ 0 τ))
        (canonRecenter τ X).E (deriv (C_curv.Γ 0) τ) χ_c := by
      rw [← hpt_c, ← hY_c]; exact hreg_c
    have hreg₀' : IsScheduleRegular X.label.scale X.label.schedule (X.point.1, radianLiftProj (C_curv.Γ 0 τ))
        (X'.shiftDate (-k_inw)).E (deriv (C_curv.Γ 0) τ) χ' := by
      rw [hY_eq]
      generalize X'.shiftDate (-k_inw) = X₀ at hreg₀ hX₀_lbl hX₀_pt1 hX₀_pt2
      cases X₀ with | mk lbl₀ pt₀ E₀ Y₀ hbr₀ =>
      dsimp only at hreg₀ hX₀_lbl hX₀_pt1 hX₀_pt2 ⊢; subst hX₀_lbl
      have hpt₀ : pt₀ = (X.point.1, radianLiftProj (C_curv.Γ 0 τ)) := Prod.ext (Fin.ext hX₀_pt1) hX₀_pt2
      subst hpt₀; exact hreg₀
    exact expanding_vec_unique_of_bracket hreg₀' hreg_c' hX₀_br hbr_c
  refine ⟨ψ, hψ_mono, ?_⟩
  have htr_lim : Tendsto (fun m => transferMat (F.sec (ks (φ m))).returnDeriv (orb' (φ m))
      (base (φ m) + d_shift) (base (φ m) + 0)) atTop
      (𝓝 (transferMat (fun k => limitingPhysDeriv D_plus D_minus (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ k)) id d_shift 0)) :=
    tendsto_transferMat_aet (fun m => SD (φ m)) (orb' := fun m => orb' (φ m)) (base := fun m => base (φ m))
      (fun m i => (horb' (φ m) i).1) hdetP (fun k => (hdisp k).2.1.comp hφ_mono.tendsto_atTop) d_shift 0
  have hmatApp_c : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => matApp p.1 p.2) := by
    unfold matApp
    exact (((continuous_apply_apply 0 0).comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.add
      (((continuous_apply_apply 0 1).comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      (((continuous_apply_apply 1 0).comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.add
      (((continuous_apply_apply 1 1).comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
  have hprod_lim := (hmatApp_c.tendsto _).comp (htr_lim.prodMk_nhds (hE'_lim.comp hφ_mono.tendsto_atTop))
  have hconj_eq := physTransfer_conj_shiftDate hDp hDm hC isLeft hw u_lim hz₀ C_curv τ k_inw X' hlbl_eq hX'_pt.1 hX'_pt.2
  rw [hd_eq_k] at hconj_eq
  change matApp (transferMat (limitingPhysDeriv D_plus D_minus) (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ) d_shift 0)
      (matApp (limInwardFrame isLeft s₀) X'.E) =
    matApp (limInwardFrame isLeft s₀) (X'.shiftDate (-k_inw)).E at hconj_eq
  rw [hFE', hE0_eq] at hconj_eq
  have htr_id : transferMat (fun k => limitingPhysDeriv D_plus D_minus (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ k)) id d_shift 0 =
      transferMat (limitingPhysDeriv D_plus D_minus) (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ) d_shift 0 := by
    have hfwd_id : ∀ s m, forwardTransfer (fun k => limitingPhysDeriv D_plus D_minus (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ k)) id s m =
        forwardTransfer (limitingPhysDeriv D_plus D_minus) (canonPhysState hDp hDm hC isLeft w u_lim C_curv τ) s m := fun s m => by
      induction m with | zero => rfl | succ r ih => simp [forwardTransfer, ih]
    unfold transferMat; split_ifs <;> simp [hfwd_id]
  have hprod_lim' : Tendsto (fun m => matApp (transferMat (F.sec (ks (φ m))).returnDeriv (orb' (φ m))
      (base (φ m) + d_shift) (base (φ m) + 0)) (E'_end (φ m))) atTop
      (𝓝 (matApp (limInwardFrame isLeft s₀) (canonRecenter τ X).E)) := by
    rw [← hconj_eq, ← htr_id]; exact hprod_lim.congr fun m => rfl
  exact hprod_lim'.congr fun m => by dsimp only [φ]; rw [ho_eq m, add_zero]

end

end SmallParameterStandardMap.TwoPeak.R18
