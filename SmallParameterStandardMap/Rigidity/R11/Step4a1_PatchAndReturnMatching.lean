/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Step3b4b2_UnstableArcTransport

@[expose] public section

/-!
# R11 Stage 4a1: Positive-Weight Patch Selection and Forward Return Matching

Constructs the positive-area base patch `E_core` on a single graph piece `D.P n₀` and proves
the forward return-matching property (`R11` L152–154) required by `R10`
(`TwoTransverseFamiliesObstructionProp`):
1. `σ_fin_fst_eq_withDensity`: exact Radon–Nikodym formula
   `C.σ_fin.fst = (orientedArea L₁.schedule).withDensity (fun q => C.φ q * (1 + C.φ q)⁻¹)`.
2. `GraphDecomp.Θ_piece`, `GraphDecomp.baseLift`, and two-sided measure comparison between
   `C.σ_fin (D.baseLift n₀ P)` and `scheduleArea L₁.schedule P` on any subset with positive
   lower bounds on `D.w n₀` and `C.φ`.
3. `GraphDecomp.return_matching_on_piece`: for ANY compact `P` inside such a patch with
   `0 < scheduleArea L₁.schedule P`, forward Poincaré recurrence of `compDateStep γ L₁` on
   `C.σ_fin` plus stable contraction (`logC1Fwd → +∞`) forces `0 < m` and yields a.e. return
   matching `Θ_piece ((scheduleMap L₁)^[n] z) = (scheduleMap L₂)^[m] (Θ_piece z)` for arbitrarily
   large `n`.
4. `GraphDecomp.exists_good_base_patch`: selects `n₀`, `b > 0`, `0 < c_φ ≤ M_φ`, and a positive-area
   measurable set `E_core` on `(D.P n₀).i₁` where weight, density, Eq. (6) Jacobian, lifted
   differentiability, and both stable & unstable transported-atom properties hold everywhere.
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

/-! ### 1. Exact density of `C.σ_fin.fst` wrt `orientedArea` -/

lemma σ_fin_fst_eq_withDensity {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    C.σ_fin.fst =
      (orientedArea L₁.schedule).withDensity (fun q => C.φ q * (1 + C.φ q)⁻¹) := by
  have hden_m : Measurable (fun q => (1 + C.φ q)⁻¹) :=
    (measurable_const.add C.φ_meas).inv
  have hprod_m : Measurable (fun q => C.φ q * (1 + C.φ q)⁻¹) := C.φ_meas.mul hden_m
  ext A hA
  rw [Measure.fst_apply hA, C.σ_fin_def,
    withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have hmap : ∫⁻ x in Prod.fst ⁻¹' A, (1 + C.φ x.1)⁻¹ ∂C.σ =
      ∫⁻ q in A, (1 + C.φ q)⁻¹ ∂C.σ.fst := by
    change ∫⁻ x in Prod.fst ⁻¹' A, ((fun q => (1 + C.φ q)⁻¹) ∘ Prod.fst) x ∂C.σ =
      ∫⁻ q in A, (1 + C.φ q)⁻¹ ∂(C.σ.map Prod.fst)
    exact (setLIntegral_map hA hden_m measurable_fst).symm
  rw [hmap, C.σ_fst, setLIntegral_withDensity_eq_setLIntegral_mul _ C.φ_meas hden_m hA]; rfl

private lemma ennreal_mul_inv_add_le_one (a : ℝ≥0∞) : a * (1 + a)⁻¹ ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  · have hpos : (1 + a) ≠ 0 := by positivity
    have htop : (1 + a) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ha⟩
    rw [mul_comm, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl htop),
      one_mul]
    exact le_add_self

private lemma ennreal_mul_inv_add_ge_of_bounds {a : ℝ≥0∞} {c M : ℝ}
    (hc : 0 < c) (hM : c ≤ M) (hlo : ENNReal.ofReal c ≤ a) (hhi : a ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (c / (1 + M)) ≤ a * (1 + a)⁻¹ := by
  have hM_nn : 0 ≤ M := le_trans hc.le hM
  have h1M_pos : 0 < 1 + M := by linarith
  have hinv_le : (1 + ENNReal.ofReal M)⁻¹ ≤ (1 + a)⁻¹ :=
    ENNReal.inv_le_inv.mpr (add_le_add le_rfl hhi)
  have h1M_eq : (1 : ℝ≥0∞) + ENNReal.ofReal M = ENNReal.ofReal (1 + M) := by
    rw [ENNReal.ofReal_add zero_le_one hM_nn, ENNReal.ofReal_one]
  calc ENNReal.ofReal (c / (1 + M))
      = ENNReal.ofReal c * (ENNReal.ofReal (1 + M))⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_inv_of_pos h1M_pos]
    _ = ENNReal.ofReal c * (1 + ENNReal.ofReal M)⁻¹ := by rw [h1M_eq]
    _ ≤ a * (1 + a)⁻¹ := mul_le_mul' hlo hinv_le

/-! ### 2. Piece map `Θ_piece`, lift `baseLift`, and two-sided area comparison -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Base-to-base target map on piece `n₀`, using the fixed orientation `(D.P n₀).o₁` and target
sheet `(D.P n₀).i₂`. -/
def Θ_piece (n₀ : ℕ) (z : Fin L₁.schedule.period × RadianTorus) :
    Fin L₂.schedule.period × RadianTorus :=
  ((D.P n₀).i₂, (D.Θ n₀ (z, (D.P n₀).o₁)).2.2.2.2.1)

lemma Θ_piece_eq_of_mem_K (n₀ : ℕ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n₀).K) :
    D.Θ_piece n₀ x.1.1 = ((D.P n₀).i₂, x.2.2.2.2.2.1) := by
  have hσ : x.1.2 = (D.P n₀).o₁ := ((D.P n₀).mem_spec x hx).2.1
  have hq : (x.1.1, (D.P n₀).o₁) = x.1 := Prod.ext rfl hσ.symm
  unfold Θ_piece
  rw [hq, D.Θ_eq n₀ x hx]

lemma Θ_piece_eq_liftPosExt (n₀ : ℕ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n₀).K) :
    D.Θ_piece n₀ x.1.1 = ((D.P n₀).i₂, radianLiftProj (D.liftPosExt n₀ ((D.P n₀).z₁ x))) := by
  rw [D.Θ_piece_eq_of_mem_K n₀ hx, D.liftPosExt_eq n₀ hx, ((D.P n₀).mem_spec x hx).2.2.2.2.2.1]

/-- Lift of a base set `P ⊆ Fin L₁.schedule.period × RadianTorus` into graph piece `D.G n₀`. -/
def baseLift (n₀ : ℕ) (P : Set (Fin L₁.schedule.period × RadianTorus)) :
    Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
  { x | x ∈ D.G n₀ ∧ x.1.1 ∈ P }

lemma measurableSet_baseLift (n₀ : ℕ) {P : Set (Fin L₁.schedule.period × RadianTorus)}
    (hP : MeasurableSet P) : MeasurableSet (D.baseLift n₀ P) :=
  (D.measurableSet_G n₀).inter ((measurable_fst.comp measurable_fst) hP)

lemma baseLift_eq_inter_preimage (n₀ : ℕ) (P : Set (Fin L₁.schedule.period × RadianTorus)) :
    D.baseLift n₀ P = D.G n₀ ∩ Prod.fst ⁻¹' (P ×ˢ {(D.P n₀).o₁}) := by
  ext x; simp only [baseLift, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨hxG, hxP⟩
    have hxK : x ∈ (D.P n₀).K := by rw [D.G_eq_diff n₀] at hxG; exact hxG.1
    exact ⟨hxG, hxP, ((D.P n₀).mem_spec x hxK).2.1⟩
  · rintro ⟨hxG, hxP, _⟩
    exact ⟨hxG, hxP⟩

lemma σ_fin_baseLift_eq_lintegral (n₀ : ℕ) {P : Set (Fin L₁.schedule.period × RadianTorus)}
    (hP : MeasurableSet P) :
    C.σ_fin (D.baseLift n₀ P) =
      ∫⁻ q in P ×ˢ {(D.P n₀).o₁},
        C.φ q * (1 + C.φ q)⁻¹ * D.w n₀ q ∂(orientedArea L₁.schedule) := by
  have hQ_m : MeasurableSet (P ×ˢ ({(D.P n₀).o₁} : Set Bool)) :=
    hP.prod (measurableSet_singleton _)
  have h1 : C.σ_fin (D.baseLift n₀ P) = D.ν n₀ (P ×ˢ {(D.P n₀).o₁}) := by
    unfold ν
    rw [Measure.map_apply measurable_fst hQ_m, Measure.restrict_apply (measurable_fst hQ_m),
      inter_comm, ← D.baseLift_eq_inter_preimage n₀ P]
  rw [h1, ← D.withDensity_w n₀, withDensity_apply _ hQ_m, σ_fin_fst_eq_withDensity C]
  have hden_m : Measurable (fun q => C.φ q * (1 + C.φ q)⁻¹) :=
    C.φ_meas.mul (measurable_const.add C.φ_meas).inv
  exact setLIntegral_withDensity_eq_setLIntegral_mul _ hden_m (D.measurable_w n₀) hQ_m

lemma σ_fin_baseLift_le_scheduleArea (n₀ : ℕ) {P : Set (Fin L₁.schedule.period × RadianTorus)}
    (hP : MeasurableSet P) :
    C.σ_fin (D.baseLift n₀ P) ≤ scheduleArea L₁.schedule P := by
  rw [D.σ_fin_baseLift_eq_lintegral n₀ hP]
  have hQ_m : MeasurableSet (P ×ˢ ({(D.P n₀).o₁} : Set Bool)) :=
    hP.prod (measurableSet_singleton _)
  have h1 : C.σ_fin (D.baseLift n₀ P) =
      ∫⁻ q in P ×ˢ {(D.P n₀).o₁}, D.w n₀ q ∂C.σ_fin.fst := by
    rw [D.σ_fin_baseLift_eq_lintegral n₀ hP, σ_fin_fst_eq_withDensity C]
    have hden_m : Measurable (fun q => C.φ q * (1 + C.φ q)⁻¹) :=
      C.φ_meas.mul (measurable_const.add C.φ_meas).inv
    exact (setLIntegral_withDensity_eq_setLIntegral_mul _ hden_m (D.measurable_w n₀) hQ_m).symm
  rw [← D.σ_fin_baseLift_eq_lintegral n₀ hP, h1]
  have hle1 : ∫⁻ q in P ×ˢ {(D.P n₀).o₁}, D.w n₀ q ∂C.σ_fin.fst ≤
      ∫⁻ _ in P ×ˢ {(D.P n₀).o₁}, (1 : ℝ≥0∞) ∂C.σ_fin.fst :=
    setLIntegral_mono_ae' hQ_m ((D.w_le_one_ae n₀).mono fun q hq _ => hq)
  refine hle1.trans ?_
  rw [setLIntegral_one, σ_fin_fst_eq_withDensity C, withDensity_apply _ hQ_m]
  have hle2 : ∫⁻ q in P ×ˢ {(D.P n₀).o₁}, C.φ q * (1 + C.φ q)⁻¹ ∂(orientedArea L₁.schedule) ≤
      ∫⁻ _ in P ×ˢ {(D.P n₀).o₁}, (1 : ℝ≥0∞) ∂(orientedArea L₁.schedule) :=
    setLIntegral_mono' hQ_m fun q _ => ennreal_mul_inv_add_le_one (C.φ q)
  refine hle2.trans ?_
  rw [setLIntegral_one, orientedArea, Measure.prod_prod, Measure.count_singleton, mul_one]

lemma lower_bound_σ_fin_baseLift (n₀ : ℕ) {b c_φ M_φ : ℝ}
    (_hb : 0 < b) (hc : 0 < c_φ) (hM : c_φ ≤ M_φ)
    {P : Set (Fin L₁.schedule.period × RadianTorus)} (hP : MeasurableSet P)
    (hbounds : ∀ z ∈ P,
      ENNReal.ofReal b ≤ D.w n₀ (z, (D.P n₀).o₁) ∧
      ENNReal.ofReal c_φ ≤ C.φ (z, (D.P n₀).o₁) ∧
      C.φ (z, (D.P n₀).o₁) ≤ ENNReal.ofReal M_φ) :
    ENNReal.ofReal (c_φ / (1 + M_φ) * b) * scheduleArea L₁.schedule P ≤
      C.σ_fin (D.baseLift n₀ P) := by
  rw [D.σ_fin_baseLift_eq_lintegral n₀ hP]
  have hQ_m : MeasurableSet (P ×ˢ ({(D.P n₀).o₁} : Set Bool)) :=
    hP.prod (measurableSet_singleton _)
  have hcM_nn : 0 ≤ c_φ / (1 + M_φ) := div_nonneg hc.le (by linarith)
  have hconst : ENNReal.ofReal (c_φ / (1 + M_φ) * b) * scheduleArea L₁.schedule P =
      ∫⁻ _ in P ×ˢ {(D.P n₀).o₁}, ENNReal.ofReal (c_φ / (1 + M_φ) * b) ∂(orientedArea L₁.schedule) := by
    rw [setLIntegral_const, orientedArea, Measure.prod_prod, Measure.count_singleton, mul_one]
  rw [hconst]
  refine setLIntegral_mono' hQ_m fun q hq => ?_
  rcases hq with ⟨hzP, hσ⟩
  rw [mem_singleton_iff] at hσ
  have hq_eq : q = (q.1, (D.P n₀).o₁) := Prod.ext rfl hσ
  rw [hq_eq]
  obtain ⟨hw, hlo, hhi⟩ := hbounds q.1 hzP
  rw [ENNReal.ofReal_mul hcM_nn]
  exact mul_le_mul' (ennreal_mul_inv_add_ge_of_bounds hc hM hlo hhi) hw

lemma scheduleArea_null_of_σ_fin_baseLift_null (n₀ : ℕ) {b c_φ M_φ : ℝ}
    (hb : 0 < b) (hc : 0 < c_φ) (hM : c_φ ≤ M_φ)
    {P : Set (Fin L₁.schedule.period × RadianTorus)} (hP : MeasurableSet P)
    (hbounds : ∀ z ∈ P,
      ENNReal.ofReal b ≤ D.w n₀ (z, (D.P n₀).o₁) ∧
      ENNReal.ofReal c_φ ≤ C.φ (z, (D.P n₀).o₁) ∧
      C.φ (z, (D.P n₀).o₁) ≤ ENNReal.ofReal M_φ)
    (h0 : C.σ_fin (D.baseLift n₀ P) = 0) :
    scheduleArea L₁.schedule P = 0 := by
  have hle := D.lower_bound_σ_fin_baseLift n₀ hb hc hM hP hbounds
  rw [h0] at hle
  have hcoef_pos : 0 < ENNReal.ofReal (c_φ / (1 + M_φ) * b) :=
    ENNReal.ofReal_pos.mpr (mul_pos (div_pos hc (by linarith)) hb)
  have hzero : ENNReal.ofReal (c_φ / (1 + M_φ) * b) * scheduleArea L₁.schedule P = 0 :=
    le_antisymm hle bot_le
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact False.elim (hcoef_pos.ne' h1)
  · exact h2

/-! ### 3. Elementary cocycle limits for forward return matching -/

private lemma tendsto_norm2_cocycle_fwd_Y_4a {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d p E Y χ) :
    Tendsto (fun n : ℕ =>
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n) Y))
      atTop (𝓝 0) := by
  have hpos := hreg.1
  have hlim := hreg.2.2.2.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hlim.eventually (gt_mem_nhds (show -χ < -(χ / 2) by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (2 * |Real.log ε| / χ + 1))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hN₂)) hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm2_nonneg_r11 _)]
  by_cases h0 : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n) Y) = 0
  · rwa [h0]
  · have hv_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n) Y) :=
      lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
    have hlog := (div_lt_iff₀ hn_pos).mp (hN₁ n hn1)
    have hlt_log : Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p n) Y)) <
        Real.log ε := by
      have hgt : 2 * |Real.log ε| / χ + 1 < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₂) hn2
      have h1 : 2 * |Real.log ε| < χ * n := by
        have := (div_lt_iff₀ hpos).mp (show 2 * |Real.log ε| / χ < n by linarith)
        linarith
      linarith [neg_abs_le (Real.log ε)]
    rw [← Real.exp_log hv_pos, ← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr hlt_log

private lemma exists_pos_lower_bound_bwd_Y_4a {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d p E Y χ) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ m : ℕ,
      c_min ≤ norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y) := by
  have hpos := hreg.1
  have hlim := hreg.2.2.2.2.2
  have hev := hlim.eventually (lt_mem_nhds (show χ / 2 < χ by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hdet_bwd : ∀ m : ℕ, (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m).det = 1 := fun m => by
    induction m with
    | zero => simp [cocycleProdGen]
    | succ m ih =>
      simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one]
      unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
  have hY_ne : Y ≠ 0 := fun h0 => by have := hreg.2.1; rw [h0] at this; simp [det2] at this
  have hpos_m : ∀ m : ℕ, 0 < norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y) := fun m => by
    have hne : matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y ≠ 0 := fun h0 => by
      have hM1 := det2_matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y (1, 0)
      have hM2 := det2_matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y (0, 1)
      rw [h0, hdet_bwd m, one_mul, show det2 (0 : ℝ × ℝ) _ = 0 by simp [det2]] at hM1 hM2
      simp only [det2, mul_zero, mul_one, zero_sub, sub_zero] at hM1 hM2
      exact hY_ne (Prod.ext (by change Y.1 = 0; linarith) (by change Y.2 = 0; linarith))
    unfold norm2 normSq2
    let v := matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y
    change 0 < Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    apply Real.sqrt_pos.mpr
    by_contra hle; push Not at hle
    exact hne (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])))
  let S : Finset ℕ := Finset.range (N + 1)
  let c₀ : ℝ := S.inf' (by simp [S]) (fun m =>
    norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y))
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun m _ => hpos_m m
  refine ⟨min 1 c₀, lt_min zero_lt_one hc₀_pos, fun m => ?_⟩
  by_cases hm : m ≤ N
  · exact (min_le_right 1 c₀).trans (Finset.inf'_le (f := fun j =>
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p j) Y))
      (Finset.mem_range.mpr (by omega)))
  · have hmN : N ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlog := (lt_div_iff₀ hm_pos).mp (hN m hmN)
    have hge0 : 0 ≤ Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y)) := by
      nlinarith
    have hge1 : 1 ≤ norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) Y) := by
      rw [← Real.exp_zero, ← Real.exp_log (hpos_m m)]
      exact Real.exp_le_exp.mpr hge0
    exact (min_le_left 1 c₀).trans hge1

/-! ### 4. Forward return matching on ANY positive-area compact subset `P` of a good patch -/

/-- **Forward Return Matching (`R11` L154)**: on any compact positive-area set `P` inside a
piece `n₀` with positive lower weight & density bounds, `scheduleArea`-a.e. `z ∈ P` admits
arbitrarily large forward returns `n ≥ N` (`0 < n`, `0 < m`) matching `(scheduleMap L₁)^[n] z ∈ P`
to `(scheduleMap L₂)^[m] (D.Θ_piece n₀ z)`. -/
theorem return_matching_on_piece (n₀ : ℕ) {b c_φ M_φ : ℝ}
    (hb : 0 < b) (hc : 0 < c_φ) (hM : c_φ ≤ M_φ)
    {P : Set (Fin L₁.schedule.period × RadianTorus)} (hP_comp : IsCompact P)
    (hbounds : ∀ z ∈ P,
      (z, (D.P n₀).o₁) ∈ D.S n₀ ∧
      ENNReal.ofReal b ≤ D.w n₀ (z, (D.P n₀).o₁) ∧
      ENNReal.ofReal c_φ ≤ C.φ (z, (D.P n₀).o₁) ∧
      C.φ (z, (D.P n₀).o₁) ≤ ENNReal.ofReal M_φ) :
    ∀ᵐ z ∂(scheduleArea L₁.schedule).restrict P,
      ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
        (scheduleMap L₁.scale L₁.schedule)^[n] z ∈ P ∧
        D.Θ_piece n₀ ((scheduleMap L₁.scale L₁.schedule)^[n] z) =
          (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n₀ z) := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have hP_m : MeasurableSet P := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have : T2Space RadianCircle := inferInstance
    have : T2Space RadianTorus := inferInstance
    have : T2Space (Fin L₁.schedule.period × RadianTorus) := inferInstance
    have : SecondCountableTopology RadianCircle := inferInstance
    have : BorelSpace RadianCircle := inferInstance
    have : BorelSpace RadianTorus := inferInstance
    have : BorelSpace (Fin L₁.schedule.period × RadianTorus) := inferInstance
    exact hP_comp.isClosed.measurableSet
  -- Uniform upper bound on `norm2 x.2.2.2.2.2.2.2` over compact `(D.P n₀).K`
  have hcont_Y : Continuous (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      norm2 x.2.2.2.2.2.2.2) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  obtain ⟨M_Y₂, hMY₂⟩ := (D.P n₀).K_compact.exists_bound_of_continuousOn hcont_Y.continuousOn
  -- Forward Poincaré recurrence of `compDateStep γ L₁` on `C.σ_fin`
  let P_G := D.baseLift n₀ P
  have hPG_m : MeasurableSet P_G := D.measurableSet_baseLift n₀ hP_m
  have hcons : Conservative (compDateStep γ L₁) C.σ_fin :=
    (MeasurePreserving.mk (measurable_compDateStep γ L₁) C.σ_fin_inv).conservative
  have hrec := hcons.ae_mem_imp_frequently_image_mem hPG_m.nullMeasurableSet
  -- Bad set in `P` where return matching fails
  let Bad : Set (Fin L₁.schedule.period × RadianTorus) :=
    { z ∈ P | ¬ ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
        (scheduleMap L₁.scale L₁.schedule)^[n] z ∈ P ∧
        D.Θ_piece n₀ ((scheduleMap L₁.scale L₁.schedule)^[n] z) =
          (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n₀ z) }
  have hBad_m : MeasurableSet Bad := by
    have hΘ_m : Measurable (D.Θ_piece n₀) := by
      unfold Θ_piece
      refine measurable_const.prodMk ?_
      have hproj : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd)))
      exact hproj.comp ((D.Θ_meas n₀).comp (measurable_id.prodMk measurable_const))
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have : T2Space RadianCircle := inferInstance
    have : T2Space RadianTorus := inferInstance
    have : T2Space (Fin L₂.schedule.period × RadianTorus) := inferInstance
    have : SecondCountableTopology RadianCircle := inferInstance
    have : SecondCountableTopology RadianTorus := inferInstance
    have : SecondCountableTopology (Fin L₂.schedule.period × RadianTorus) := inferInstance
    have : BorelSpace RadianCircle := inferInstance
    have : BorelSpace RadianTorus := inferInstance
    have : BorelSpace (Fin L₂.schedule.period × RadianTorus) := inferInstance
    have hinner : ∀ N : ℕ, MeasurableSet { z | ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
        (scheduleMap L₁.scale L₁.schedule)^[n] z ∈ P ∧
        D.Θ_piece n₀ ((scheduleMap L₁.scale L₁.schedule)^[n] z) =
          (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n₀ z) } := fun N => by
      have heq : { z | ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
          (scheduleMap L₁.scale L₁.schedule)^[n] z ∈ P ∧
          D.Θ_piece n₀ ((scheduleMap L₁.scale L₁.schedule)^[n] z) =
            (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n₀ z) } =
          ⋃ n : ℕ, ⋃ m : ℕ, ⋃ (_ : N ≤ n ∧ 0 < n ∧ 0 < m),
            (((scheduleMap L₁.scale L₁.schedule)^[n] ⁻¹' P) ∩
              { z | D.Θ_piece n₀ ((scheduleMap L₁.scale L₁.schedule)^[n] z) =
                (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n₀ z) }) := by
        ext z; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
        exact ⟨fun ⟨n, m, h1, h2, h3, h4, h5⟩ => ⟨n, m, ⟨h1, h2, h3⟩, h4, h5⟩,
          fun ⟨n, m, ⟨h1, h2, h3⟩, h4, h5⟩ => ⟨n, m, h1, h2, h3, h4, h5⟩⟩
      rw [heq]
      refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => ?_
      have hF_m : Measurable ((scheduleMap L₁.scale L₁.schedule)^[n]) :=
        (measurable_scheduleMap L₁.scale L₁.schedule).iterate n
      have hG_m : Measurable ((scheduleMap L₂.scale L₂.schedule)^[m]) :=
        (measurable_scheduleMap L₂.scale L₂.schedule).iterate m
      exact (hF_m hP_m).inter (measurableSet_eq_fun (hΘ_m.comp hF_m) (hG_m.comp hΘ_m))
    have heqB : Bad = P ∩ (⋂ N : ℕ, { z | ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
        (scheduleMap L₁.scale L₁.schedule)^[n] z ∈ P ∧
        D.Θ_piece n₀ ((scheduleMap L₁.scale L₁.schedule)^[n] z) =
          (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n₀ z) })ᶜ := by
      ext z; simp [Bad]
    rw [heqB]
    exact hP_m.inter (MeasurableSet.iInter hinner).compl
  -- Show `C.σ_fin (D.baseLift n₀ Bad) = 0`
  have hBad_σ0 : C.σ_fin (D.baseLift n₀ Bad) = 0 := by
    refine measure_mono_null (s := D.baseLift n₀ Bad)
      (t := { x | ¬ (x ∈ P_G → ∃ᶠ n : ℕ in atTop, (compDateStep γ L₁)^[n] x ∈ P_G) } ∪
        { x | ¬ (x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
          labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
          IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ) }) ?_
      (measure_union_null (ae_iff.mp hrec) (ae_iff.mp C.supp_ae))
    intro x ⟨hxG, hxP, hxNot⟩
    by_contra hok
    have hrec_x : x ∈ P_G → ∃ᶠ n : ℕ in atTop, (compDateStep γ L₁)^[n] x ∈ P_G := by
      by_contra h; exact hok (Or.inl h)
    have hsupp_x : x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
        labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ := by
      by_contra h; exact hok (Or.inr h)
    have hxPG : x ∈ P_G := ⟨hxG, hxP⟩
    have hfreq := hrec_x hxPG
    apply hxNot
    -- Source regularity for `(E₁, Y₁)` at `x.1.1`
    let E₁ := normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1
    let Y₁ := normStableVel L₁.scale L₁.schedule x.1
    obtain ⟨E₁_0, Y₁_0, χ₁_0, hreg₁_0⟩ := hsupp_x.1
    have hsel₁ := scheduleSel_spec_of_regular hreg₁_0
    obtain ⟨_, hreg₁_sel, _⟩ := hsel₁.2.2.2.2.2.2 L₁.multiplier L₁.multiplier_ne_zero
    have hY₁_eq : Y₁ = (orientSign x.1.2 * Real.exp (logNormStableVel L₁.scale L₁.schedule x.1)) •
        scheduleYSel L₁.scale L₁.schedule x.1.1 := rfl
    have hY₁_lim : Tendsto (fun n : ℕ =>
        norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
          (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁)) atTop (𝓝 0) := by
      have h0 := tendsto_norm2_cocycle_fwd_Y_4a hreg₁_sel
      have hmul := (tendsto_const_nhds (x := |orientSign x.1.2 * Real.exp (logNormStableVel L₁.scale L₁.schedule x.1)|)).mul h0
      rw [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      rw [hY₁_eq, matApp_smul, norm2_smul]
    -- Target regularity at `x.2`
    obtain ⟨X₂, χ₂, hX₂L, hX₂_enc, hreg₂_X⟩ := crossing_of_isRegCode_label_2b L₂ hsupp_x.2.1 hsupp_x.2.2.1
    subst hX₂L
    have hxK : x ∈ (D.P n₀).K := by rw [D.G_eq_diff n₀] at hxG; exact hxG.1
    have hi₂_eq : X₂.point.1 = (D.P n₀).i₂ := by
      apply Fin.ext
      have h1 : X₂.point.1.val = x.2.2.2.2.1 := by rw [← hX₂_enc]; rfl
      rw [h1, ((D.P n₀).mem_spec x hxK).2.2.2.1]
    have hpt₂ : X₂.point = ((D.P n₀).i₂, x.2.2.2.2.2.1) :=
      Prod.ext hi₂_eq (by rw [← hX₂_enc]; rfl)
    have hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule
        ((D.P n₀).i₂, x.2.2.2.2.2.1) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂ := by
      have hE₂ : X₂.E = x.2.2.2.2.2.2.1 := by rw [← hX₂_enc]; rfl
      have hY₂ : X₂.Y = x.2.2.2.2.2.2.2 := by rw [← hX₂_enc]; rfl
      rwa [hpt₂, hE₂, hY₂] at hreg₂_X
    obtain ⟨c_min, hc_min_pos, hc_min⟩ := exists_pos_lower_bound_bwd_Y_4a hreg₂
    -- Choose `N₀` so that for all `n ≥ N₀`, `norm2 (DF^n Y₁) < c_min / (|M_Y₂| + 1)`
    have hε_pos : 0 < c_min / (|M_Y₂| + 1) := div_pos hc_min_pos (by positivity)
    have hev_Y₁ := hY₁_lim.eventually (gt_mem_nhds hε_pos)
    rw [Filter.eventually_atTop] at hev_Y₁
    obtain ⟨N₀, hN₀⟩ := hev_Y₁
    intro N
    obtain ⟨n, hn_ge, hn_mem⟩ := (Filter.frequently_atTop.mp hfreq) (max (max N 1) N₀)
    have hnN : N ≤ n := (le_max_left N 1).trans ((le_max_left _ N₀).trans hn_ge)
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans ((le_max_left _ N₀).trans hn_ge))
    have hnN₀ : N₀ ≤ n := (le_max_right _ N₀).trans hn_ge
    -- Extract target date `m : ℤ` from `exists_target_date_compDateStepZ`
    obtain ⟨i₂', m, hi₂'_val, hm_i, hm_z, _, hm_Y⟩ :=
      exists_target_date_compDateStepZ L₁ X₂.label (Int.ofNat n) hsupp_x.2.1 hsupp_x.2.2.1 hsupp_x.2.2.2
    have hi₂'_eq : i₂' = (D.P n₀).i₂ := Fin.ext (hi₂'_val.trans ((D.P n₀).mem_spec x hxK).2.2.2.1)
    subst hi₂'_eq
    -- Relate `compDateStepZ γ L₁ (Int.ofNat n) x` to `(compDateStep γ L₁)^[n] x`
    have hcomp_eq : compDateStepZ γ L₁ (Int.ofNat n) x = (compDateStep γ L₁)^[n] x := rfl
    have hcomp_in_K : compDateStepZ γ L₁ (Int.ofNat n) x ∈ (D.P n₀).K := by
      rw [hcomp_eq]; have hG := hn_mem.1; rw [D.G_eq_diff n₀] at hG; exact hG.1
    have hfst_n : (compDateStepZ γ L₁ (Int.ofNat n) x).1.1 = (scheduleMap L₁.scale L₁.schedule)^[n] x.1.1 := by
      have h1 := congrArg Prod.fst (compDateStepZ_eq_codeToFund_heightShift L₁ X₂.label (Int.ofNat n)
        hsupp_x.2.1 hsupp_x.2.2.1 hsupp_x.2.2.2)
      rw [h1, orientedBaseMapZ_fst]; rfl
    have hFn_P : (scheduleMap L₁.scale L₁.schedule)^[n] x.1.1 ∈ P := by
      rw [← hfst_n, hcomp_eq]; exact hn_mem.2
    -- Show `Real.exp (logC1Z ... (Int.ofNat n) x.1) * norm2 (DF^n Y₁) ≥ 1`
    have hsrc_vel := normStableVel_orientedBaseMapZ (Int.ofNat n) hsupp_x.1
    have hsrc_ge1 : 1 ≤ Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) *
        norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
          (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) := by
      have hb1 := (norm2_normStableVel_bounds L₁.scale L₁.schedule
        (orientedBaseMapZ L₁.scale L₁.schedule (Int.ofNat n) x.1)).1
      rw [hsrc_vel, norm2_smul, abs_of_pos (Real.exp_pos _)] at hb1
      exact hb1
    -- Target velocity upper bound at return time `n`
    have hY_le : norm2 (compDateStepZ γ L₁ (Int.ofNat n) x).2.2.2.2.2.2.2 ≤ |M_Y₂| := by
      have h := hMY₂ _ hcomp_in_K
      rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg_r11 _)] at h
      exact h.trans (le_abs_self M_Y₂)
    have hnorm_Y_m : norm2 (matApp (cocycleZMat X₂.label.scale X₂.label.schedule
        ((D.P n₀).i₂, x.2.2.2.2.2.1) m) x.2.2.2.2.2.2.2) < c_min := by
      rw [hm_Y, norm2_smul, abs_of_pos (Real.exp_pos _)] at hY_le
      have hexp_pos : 0 < Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) := Real.exp_pos _
      have hY1_lt := hN₀ n hnN₀
      have hM_pos : 0 < |M_Y₂| + 1 := by positivity
      have hY1_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
          (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) := by
        by_contra h0; push Not at h0
        have heq0 : norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
            (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) = 0 :=
          le_antisymm h0 (norm2_nonneg_r11 _)
        rw [heq0, mul_zero] at hsrc_ge1; linarith
      have hexp_gt : (|M_Y₂| + 1) / c_min < Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) := by
        rw [div_lt_iff₀ hc_min_pos]
        have h1 : norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
            (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) * (|M_Y₂| + 1) < c_min := by
          rwa [lt_div_iff₀ hM_pos] at hY1_lt
        have h2 : |M_Y₂| + 1 ≤ Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) *
            (norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
              (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) * (|M_Y₂| + 1)) := by
          nlinarith only [hsrc_ge1, hM_pos]
        have h3 : Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) *
            (norm2 (matApp (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
              (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) * (|M_Y₂| + 1)) <
            Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) * c_min :=
          mul_lt_mul_of_pos_left h1 hexp_pos
        linarith only [h2, h3]
      have h4 : |M_Y₂| < Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) * c_min := by
        have := (div_lt_iff₀ hc_min_pos).mp hexp_gt
        linarith only [this]
      have h5 : Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) *
          norm2 (matApp (cocycleZMat X₂.label.scale X₂.label.schedule
            ((D.P n₀).i₂, x.2.2.2.2.2.1) m) x.2.2.2.2.2.2.2) <
          Real.exp (logC1Z L₁.scale L₁.schedule (Int.ofNat n) x.1) * c_min :=
        lt_of_le_of_lt hY_le h4
      exact lt_of_mul_lt_mul_left h5 hexp_pos.le
    -- Therefore `m` MUST be `Int.ofNat m'` with `0 < m'`!
    have hm_pos : ∃ m' : ℕ, 0 < m' ∧ m = Int.ofNat m' := by
      cases m with
      | ofNat m' =>
        cases m' with
        | zero =>
          have h0 := hc_min 0
          change c_min ≤ norm2 (matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) x.2.2.2.2.2.2.2) at h0
          change norm2 (matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) x.2.2.2.2.2.2.2) < c_min at hnorm_Y_m
          linarith only [h0, hnorm_Y_m]
        | succ k => exact ⟨k + 1, Nat.succ_pos k, rfl⟩
      | negSucc k =>
        have h0 := hc_min (k + 1)
        change norm2 (matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
          (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) ((D.P n₀).i₂, x.2.2.2.2.2.1) (k + 1))
          x.2.2.2.2.2.2.2) < c_min at hnorm_Y_m
        linarith only [h0, hnorm_Y_m]
    obtain ⟨m', hm'_pos, rfl⟩ := hm_pos
    refine ⟨n, m', hnN, hn_pos, hm'_pos, hFn_P, ?_⟩
    rw [← hfst_n, D.Θ_piece_eq_of_mem_K n₀ hcomp_in_K, D.Θ_piece_eq_of_mem_K n₀ hxK]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [← ((D.P n₀).mem_spec _ hcomp_in_K).2.2.2.1, hm_i]; rfl
    · exact hm_z
  -- Transfer `C.σ_fin (D.baseLift n₀ Bad) = 0` to `(scheduleArea L₁.schedule).restrict P Bad = 0`
  have hBad_area0 : scheduleArea L₁.schedule Bad = 0 :=
    D.scheduleArea_null_of_σ_fin_baseLift_null n₀ hb hc hM hBad_m
      (fun z hz => let h := hbounds z hz.1; ⟨h.2.1, h.2.2.1, h.2.2.2⟩) hBad_σ0
  rw [ae_iff, Measure.restrict_apply' hP_m]
  exact measure_mono_null (t := Bad) (fun z hz => ⟨hz.2, hz.1⟩) hBad_area0

/-! ### 5. Positive-area base core selection (`exists_good_base_patch`) -/

/-- Selects a single graph piece `n₀`, positive thresholds `b, c_φ, M_φ`, and a positive-area
measurable base core `E_core` where weight, marginal density, Eq. (6) Jacobian, lifted
differentiability, and both stable & unstable transported-atom properties hold everywhere. -/
theorem exists_good_base_patch (hγ : 1 < γ)
    (hnorm : ∀ n : ℕ, ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) :
    ∃ (n₀ : ℕ) (b c_φ M_φ : ℝ) (E_core : Set (Fin L₁.schedule.period × RadianTorus)),
      0 < b ∧ 0 < c_φ ∧ c_φ ≤ M_φ ∧
      MeasurableSet E_core ∧ 0 < scheduleArea L₁.schedule E_core ∧
      ∀ z ∈ E_core,
        let q := (z, (D.P n₀).o₁)
        let x := (q, D.Θ n₀ q)
        x ∈ D.G n₀ ∧
        ENNReal.ofReal b ≤ D.w n₀ q ∧
        ENNReal.ofReal c_φ ≤ C.φ q ∧
        C.φ q ≤ ENNReal.ofReal M_φ ∧
        HasFDerivAt (D.liftPosExt n₀) (matToCLM (D.L_mat x)) ((D.P n₀).z₁ x) ∧
        (D.L_mat x).det = L₁.multiplier / L₂.multiplier ∧
        (∀ᵐ t ∂(volume : Measure ℝ),
          IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
          IsRegCode γ (stableShiftRaw γ t x.2) ∧
          stableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
          D.α (stableArcStep γ L₁ t x) = D.α x) ∧
        (∀ᵐ t ∂(volume : Measure ℝ),
          IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
          IsRegCode γ (unstableShiftRaw γ t x.2) ∧
          unstableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
          D.α (unstableArcStep γ L₁ t x) = D.α x) := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  -- First show `0 < C.φ x.1 ∧ C.φ x.1 < ⊤` `C.σ_fin`-a.e.
  have hφ_pos_ae : ∀ᵐ x ∂C.σ_fin, 0 < C.φ x.1 ∧ C.φ x.1 < ⊤ := by
    have hlt_top : C.σ_fin (Prod.fst ⁻¹' { q | ¬ C.φ q < ⊤ }) = 0 := by
      have hm : MeasurableSet { q | ¬ C.φ q < ⊤ } := (measurableSet_lt C.φ_meas measurable_const).compl
      rw [← Measure.fst_apply hm]
      exact σ_fin_fst_ac_orientedArea (C := C) (ae_iff.mp C.φ_lt_top)
    have hzero : C.σ_fin (Prod.fst ⁻¹' { q | C.φ q = 0 }) = 0 := by
      have hm : MeasurableSet { q | C.φ q = 0 } := C.φ_meas (measurableSet_singleton 0)
      rw [← Measure.fst_apply hm, σ_fin_fst_eq_withDensity C, withDensity_apply _ hm]
      refine (setLIntegral_eq_zero_iff' hm (C.φ_meas.mul (measurable_const.add C.φ_meas).inv).aemeasurable).mpr ?_
      filter_upwards with q hq
      simp [hq]
    refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) (measure_union_null hzero hlt_top))
    by_cases h0 : C.φ x.1 = 0
    · exact Or.inl h0
    · exact Or.inr fun hlt => hx ⟨pos_iff_ne_zero.mpr h0, hlt⟩
  -- Combine all full-measure conditions on `C.σ_fin`
  have hGood_ae : ∀ᵐ x ∂C.σ_fin,
      x ∈ (⋃ n : ℕ, D.G n) ∧
      0 < D.α x ∧ 0 < C.φ x.1 ∧ C.φ x.1 < ⊤ ∧
      (∀ n : ℕ, x ∈ D.G n → HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) ((D.P n).z₁ x)) ∧
      (D.L_mat x).det = L₁.multiplier / L₂.multiplier ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
        IsRegCode γ (stableShiftRaw γ t x.2) ∧
        stableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
        D.α (stableArcStep γ L₁ t x) = D.α x) ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
        IsRegCode γ (unstableShiftRaw γ t x.2) ∧
        unstableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
        D.α (unstableArcStep γ L₁ t x) = D.α x) := by
    filter_upwards [ae_iff.mpr D.iUnion_G_compl_null, D.α_pos_and_le_one_ae, hφ_pos_ae,
      ae_all_iff.mpr D.hasFDerivAt_liftPosExt_ae, D.L_mat_eq6_ae hnorm,
      D.stable_arc_transported_atom_ae,
      D.unstable_arc_transported_atom_ae_of_hnorm (by linarith) hnorm] with x h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2.1, h3.1, h3.2, h4, h5.2.2, h6, h7⟩
  obtain ⟨N_bad, hNbad_sub, hNbad_m, hNbad_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood_ae)
  -- Exhaust `N_badᶜ` by `(n₀, k)` where `((k+1) : ℝ)⁻¹ ≤ D.α x`, `((k+1) : ℝ)⁻¹ ≤ C.φ x.1 ≤ k + 1`, `x ∈ D.G n₀`
  let A (n₀ k : ℕ) : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    D.G n₀ ∩ N_badᶜ ∩
      { x | ENNReal.ofReal (((k : ℝ) + 1)⁻¹) ≤ D.w n₀ x.1 ∧
            ENNReal.ofReal (((k : ℝ) + 1)⁻¹) ≤ C.φ x.1 ∧
            C.φ x.1 ≤ ENNReal.ofReal ((k : ℝ) + 1) }
  have hA_m : ∀ n₀ k, MeasurableSet (A n₀ k) := fun n₀ k =>
    ((D.measurableSet_G n₀).inter hNbad_m.compl).inter
      ((measurableSet_le measurable_const ((D.measurable_w n₀).comp measurable_fst)).inter
        ((measurableSet_le measurable_const (C.φ_meas.comp measurable_fst)).inter
          (measurableSet_le (C.φ_meas.comp measurable_fst) measurable_const)))
  have hex_pos : ∃ n₀ k : ℕ, 0 < C.σ_fin (A n₀ k) := by
    by_contra hno
    push Not at hno
    have hzero_all : ∀ n₀ k, C.σ_fin (A n₀ k) = 0 := fun n₀ k => le_antisymm (hno n₀ k) bot_le
    have hcov : univ ⊆ N_bad ∪ ⋃ n₀ : ℕ, ⋃ k : ℕ, A n₀ k := by
      intro x _
      by_cases hxN : x ∈ N_bad
      · exact Or.inl hxN
      · right
        have hgx : x ∈ (⋃ n : ℕ, D.G n) ∧
            0 < D.α x ∧ 0 < C.φ x.1 ∧ C.φ x.1 < ⊤ ∧
            (∀ n : ℕ, x ∈ D.G n → HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) ((D.P n).z₁ x)) ∧
            (D.L_mat x).det = L₁.multiplier / L₂.multiplier ∧
            (∀ᵐ t ∂(volume : Measure ℝ),
              IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
              IsRegCode γ (stableShiftRaw γ t x.2) ∧
              stableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
              D.α (stableArcStep γ L₁ t x) = D.α x) ∧
            (∀ᵐ t ∂(volume : Measure ℝ),
              IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
              IsRegCode γ (unstableShiftRaw γ t x.2) ∧
              unstableArcStep γ L₁ t x ∈ (⋃ n : ℕ, D.G n) ∧
              D.α (unstableArcStep γ L₁ t x) = D.α x) := by
          by_contra hnot; exact hxN (hNbad_sub hnot)
        obtain ⟨hU, hα_pos, hφ_pos, hφ_lt, _⟩ := hgx
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hU
        rw [D.α_eq_w_on_G hn₀] at hα_pos
        have hw_pos : 0 < (D.w n₀ x.1).toReal ∨ D.w n₀ x.1 = ⊤ := by
          by_cases ht : D.w n₀ x.1 = ⊤
          · exact Or.inr ht
          · exact Or.inl (ENNReal.toReal_pos hα_pos.ne' ht)
        have hφ_r_pos : 0 < (C.φ x.1).toReal := ENNReal.toReal_pos hφ_pos.ne' hφ_lt.ne
        obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((C.φ x.1).toReal⁻¹ + (C.φ x.1).toReal)
        obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, ENNReal.ofReal (((k₂ : ℝ) + 1)⁻¹) ≤ D.w n₀ x.1 := by
          rcases hw_pos with hr | ht
          · obtain ⟨k₂, hk₂⟩ := exists_nat_gt (D.w n₀ x.1).toReal⁻¹
            refine ⟨k₂, ?_⟩
            have hle : ((k₂ : ℝ) + 1)⁻¹ ≤ (D.w n₀ x.1).toReal := by
              rw [inv_le_comm₀ (by positivity) hr]; linarith
            calc ENNReal.ofReal (((k₂ : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal (D.w n₀ x.1).toReal :=
                  ENNReal.ofReal_le_ofReal hle
              _ ≤ D.w n₀ x.1 := ENNReal.ofReal_toReal_le
          · exact ⟨0, ht ▸ le_top⟩
        let k := max k₁ k₂
        refine mem_iUnion.mpr ⟨n₀, mem_iUnion.mpr ⟨k, ⟨⟨hn₀, hxN⟩, ?_, ?_, ?_⟩⟩⟩
        · exact (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by
            have : (k₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _); linarith))).trans hk₂
        · have hle : ((k : ℝ) + 1)⁻¹ ≤ (C.φ x.1).toReal := by
            have : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
            rw [inv_le_comm₀ (by positivity) hφ_r_pos]; linarith [hφ_r_pos]
          rw [← ENNReal.ofReal_toReal hφ_lt.ne]
          exact ENNReal.ofReal_le_ofReal hle
        · have hle : (C.φ x.1).toReal ≤ (k : ℝ) + 1 := by
            have : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
            have hinv_nn : 0 ≤ (C.φ x.1).toReal⁻¹ := inv_nonneg.mpr hφ_r_pos.le
            linarith
          rw [← ENNReal.ofReal_toReal hφ_lt.ne]
          exact ENNReal.ofReal_le_ofReal hle
    have huniv0 : C.σ_fin univ = 0 :=
      measure_mono_null hcov (measure_union_null hNbad_0
        (measure_iUnion_null fun n₀ => measure_iUnion_null fun k => hzero_all n₀ k))
    exact C.σ_fin_ne_zero (Measure.measure_univ_eq_zero.mp huniv0)
  obtain ⟨n₀, k, hA_pos⟩ := hex_pos
  let b : ℝ := ((k : ℝ) + 1)⁻¹
  let M_φ : ℝ := (k : ℝ) + 1
  have hb_pos : 0 < b := inv_pos.mpr (by positivity)
  have hb_le_M : b ≤ M_φ := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (inv_le_one_of_one_le₀ h1).trans h1
  let E_core : Set (Fin L₁.schedule.period × RadianTorus) :=
    { z | ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∈ A n₀ k }
  have hE_m : MeasurableSet E_core :=
    ((measurable_id.prodMk measurable_const).prodMk
      ((D.Θ_meas n₀).comp (measurable_id.prodMk measurable_const))) (hA_m n₀ k)
  have hA_sub : A n₀ k ⊆ D.baseLift n₀ E_core := by
    rintro x hx
    have hxG : x ∈ D.G n₀ := hx.1.1
    have hxK : x ∈ (D.P n₀).K := by rw [D.G_eq_diff n₀] at hxG; exact hxG.1
    have hσ : x.1.2 = (D.P n₀).o₁ := ((D.P n₀).mem_spec x hxK).2.1
    have hq : (x.1.1, (D.P n₀).o₁) = x.1 := Prod.ext rfl hσ.symm
    have hx_eq : ((x.1.1, (D.P n₀).o₁), D.Θ n₀ (x.1.1, (D.P n₀).o₁)) = x :=
      Prod.ext hq (by rw [hq, D.Θ_eq n₀ x hxK])
    exact ⟨hxG, by simpa [E_core, hx_eq] using hx⟩
  have hE_pos : 0 < scheduleArea L₁.schedule E_core :=
    lt_of_lt_of_le (lt_of_lt_of_le hA_pos (measure_mono hA_sub))
      (D.σ_fin_baseLift_le_scheduleArea n₀ hE_m)
  refine ⟨n₀, b, b, M_φ, E_core, hb_pos, hb_pos, hb_le_M, hE_m, hE_pos, fun z hz => ?_⟩
  have hxG : ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∈ D.G n₀ := hz.1.1
  have hgx : ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∈ (⋃ n : ℕ, D.G n) ∧
      0 < D.α ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∧
      0 < C.φ (z, (D.P n₀).o₁) ∧ C.φ (z, (D.P n₀).o₁) < ⊤ ∧
      (∀ n : ℕ, ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∈ D.G n →
        HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁))))
          ((D.P n).z₁ ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)))) ∧
      (D.L_mat ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁))).det = L₁.multiplier / L₂.multiplier ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ (z, (D.P n₀).o₁))) ∧
        IsRegCode γ (stableShiftRaw γ t (D.Θ n₀ (z, (D.P n₀).o₁))) ∧
        stableArcStep γ L₁ t ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∈ (⋃ n : ℕ, D.G n) ∧
        D.α (stableArcStep γ L₁ t ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁))) =
          D.α ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁))) ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ (z, (D.P n₀).o₁))) ∧
        IsRegCode γ (unstableShiftRaw γ t (D.Θ n₀ (z, (D.P n₀).o₁))) ∧
        unstableArcStep γ L₁ t ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁)) ∈ (⋃ n : ℕ, D.G n) ∧
        D.α (unstableArcStep γ L₁ t ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁))) =
          D.α ((z, (D.P n₀).o₁), D.Θ n₀ (z, (D.P n₀).o₁))) := by
    by_contra hnot; exact hz.1.2 (hNbad_sub hnot)
  exact ⟨hxG, hz.2.1, hz.2.2.1, hz.2.2.2, hgx.2.2.2.2.1 n₀ hxG,
    hgx.2.2.2.2.2.1, hgx.2.2.2.2.2.2.1, hgx.2.2.2.2.2.2.2⟩

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
