module

public import SmallParameterStandardMap.Rigidity.R23.Step5_RecurrenceAssembly
public import SmallParameterStandardMap.Rigidity.R08.Step4b2a_LiftedSymmetries
public import SmallParameterStandardMap.Rigidity.R10.Step1a0_LiftHelpers

@[expose] public section

/-!
# Track 5 (`R09`, Stage 1a): Time-Reversal Conjugacy & Paired Short-Arc Families

Establishes:
1. Measure-preserving involution `scheduleRev d`, exact conjugacy with `scheduleMap A d` /
   `scheduleInvMap A d`, exact derivative cocycle conjugacy via `J_rev = !![0, 1; 1, 0]`, and
   `isScheduleRegular_scheduleRev` (`z ∈ scheduleRegSet A d ↔ scheduleRev d z ∈ scheduleRegSet A d`).
2. Second-order Lipschitz deviation bound `norm2 ((S_z u₂ - S_z u₁) - (u₂ - u₁) • Y_z) ≤ K₂ * δ * |u₂ - u₁|`
   on every `projPiece A d m` (`exists_projPiece_shortArc_c1`), obtained by applying
   `holo_lip_at_zero_of_ball_bound` + Cauchy derivative estimate to `D.Γ_C 0 (projParam b ζ)`.
3. Paired two-sided pieces `twoSidedPiece A d m m'` covering `scheduleRegSet A d`, carrying both
   short stable arcs `S_z(s)` (forward-exponentially asymptotic) and short unstable arcs `U_z(t)`
   (backward-exponentially asymptotic) with uniform `C¹`/Lipschitz bounds and transverse initial
   velocities.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 1. Time-reversal symmetry `scheduleRev` and cocycle / regularity preservation -/

def J_rev : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

lemma J_rev_mul_self : J_rev * J_rev = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J_rev, Matrix.mul_apply, Fin.sum_univ_two]

lemma matApp_J_rev (v : ℝ × ℝ) : matApp J_rev v = revLift v := by
  ext <;> simp [J_rev, matApp, revLift]

lemma norm2_revLift (v : ℝ × ℝ) : norm2 (revLift v) = norm2 v := by
  unfold norm2 normSq2 revLift; congr 1; ring

lemma det2_revLift (u v : ℝ × ℝ) : det2 (revLift u) (revLift v) = -det2 u v := by
  unfold det2 revLift; ring

lemma continuous_scheduleRev (d : SineSchedule) : Continuous (scheduleRev d) := by
  unfold scheduleRev
  let f₁ : Fin d.period → Fin d.period := fun i =>
    ⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩
  refine Continuous.prodMk ?_
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  exact (continuous_of_discreteTopology (f := f₁)).comp continuous_fst

lemma measurable_scheduleRev (d : SineSchedule) : Measurable (scheduleRev d) :=
  (continuous_scheduleRev d).measurable

lemma measurePreserving_scheduleRev (d : SineSchedule) :
    MeasurePreserving (scheduleRev d) (scheduleArea d) (scheduleArea d) := by
  let f₁ : Fin d.period → Fin d.period := fun i => ⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩
  have hf₁_inv : Function.Involutive f₁ := fun i => by
    apply Fin.ext; cases d <;> simp only [f₁, SineSchedule.period] <;> omega
  have hf₁_mp : MeasurePreserving f₁ (scheduleSheetMeasure d) (scheduleSheetMeasure d) := by
    refine ⟨measurable_of_finite _, ?_⟩
    ext s _
    rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
    unfold scheduleSheetMeasure
    simp only [Measure.smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
    congr 1
    refine Finset.card_bij (fun a _ => f₁ a) (fun a ha => by simpa using ha)
      (fun a₁ _ a₂ _ h => hf₁_inv.injective h) (fun b hb => ⟨f₁ b, by simpa [hf₁_inv b] using hb, hf₁_inv b⟩)
  have hf₂_mp : MeasurePreserving Prod.swap radianArea radianArea := by
    unfold radianArea; exact Measure.measurePreserving_swap
  exact hf₁_mp.prod hf₂_mp

lemma scheduleMap_iterate_scheduleRev (A : ℝ) (d : SineSchedule) (n : ℕ)
    (z : Fin d.period × RadianTorus) :
    (scheduleMap A d)^[n] (scheduleRev d z) = scheduleRev d ((scheduleInvMap A d)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hinv : scheduleInvMap A d ((scheduleInvMap A d)^[n] z) =
        scheduleRev d (scheduleMap A d (scheduleRev d ((scheduleInvMap A d)^[n] z))) := by
      rcases (scheduleInvMap A d)^[n] z with ⟨i, q, p⟩
      refine Prod.ext (Fin.ext ?_) (Prod.ext rfl ?_)
      · cases d <;> simp [scheduleInvMap, scheduleRev, scheduleMap, SineSchedule.period]
      · dsimp only [scheduleInvMap, scheduleRev, scheduleMap]
    rw [hinv, R08.scheduleRev_involutive]

lemma scheduleInvMap_iterate_scheduleRev (A : ℝ) (d : SineSchedule) (n : ℕ)
    (z : Fin d.period × RadianTorus) :
    (scheduleInvMap A d)^[n] (scheduleRev d z) = scheduleRev d ((scheduleMap A d)^[n] z) := by
  have h := scheduleMap_iterate_scheduleRev A d n (scheduleRev d z)
  rw [R08.scheduleRev_involutive] at h
  have h2 := congrArg (scheduleRev d) h
  simpa only [R08.scheduleRev_involutive] using h2.symm

lemma scheduleDerivMat_scheduleRev (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    scheduleDerivMat A d (scheduleRev d z) = J_rev * scheduleInvDerivMat A d z * J_rev := by
  have hdet : (scheduleDerivMat A d (scheduleInvMap A d z)).det = 1 := by
    simp [scheduleDerivMat, Matrix.det_fin_two]
  have hu : IsUnit (scheduleDerivMat A d (scheduleInvMap A d z)).det := by rw [hdet]; exact isUnit_one
  have hmul : (J_rev * scheduleDerivMat A d (scheduleRev d z) * J_rev) *
      scheduleDerivMat A d (scheduleInvMap A d z) = 1 := by
    rcases z with ⟨i, q, p⟩
    have hi : (scheduleInvMap A d (i, q, p)).1.val = (i.val + d.period - 1) % d.period := by
      cases d <;> simp only [scheduleInvMap, scheduleRev, scheduleMap, SineSchedule.period] <;> omega
    have hq : (scheduleInvMap A d (i, q, p)).2.1 = p := rfl
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [J_rev, scheduleDerivMat, scheduleRev, hi, hq, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv_eq : scheduleInvDerivMat A d z = J_rev * scheduleDerivMat A d (scheduleRev d z) * J_rev := by
    unfold scheduleInvDerivMat
    calc (scheduleDerivMat A d (scheduleInvMap A d z))⁻¹
        = 1 * (scheduleDerivMat A d (scheduleInvMap A d z))⁻¹ := (Matrix.one_mul _).symm
      _ = ((J_rev * scheduleDerivMat A d (scheduleRev d z) * J_rev) *
            scheduleDerivMat A d (scheduleInvMap A d z)) *
            (scheduleDerivMat A d (scheduleInvMap A d z))⁻¹ := by rw [hmul]
      _ = J_rev * scheduleDerivMat A d (scheduleRev d z) * J_rev := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [hinv_eq]
  simp only [Matrix.mul_assoc, J_rev_mul_self, Matrix.mul_one]
  rw [← Matrix.mul_assoc, J_rev_mul_self, Matrix.one_mul]

lemma scheduleInvDerivMat_scheduleRev (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    scheduleInvDerivMat A d (scheduleRev d z) = J_rev * scheduleDerivMat A d z * J_rev := by
  have h := scheduleDerivMat_scheduleRev A d (scheduleRev d z)
  rw [R08.scheduleRev_involutive] at h
  calc scheduleInvDerivMat A d (scheduleRev d z)
      = J_rev * (J_rev * scheduleInvDerivMat A d (scheduleRev d z) * J_rev) * J_rev := by
          simp only [Matrix.mul_assoc, J_rev_mul_self, Matrix.mul_one]
          rw [← Matrix.mul_assoc, J_rev_mul_self, Matrix.one_mul]
    _ = J_rev * scheduleDerivMat A d z * J_rev := by rw [← h]

lemma cocycleProdGen_scheduleRev_fwd (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    ∀ n : ℕ, cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleRev d z) n =
      J_rev * cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n * J_rev
  | 0 => by simp [cocycleProdGen, J_rev_mul_self]
  | n + 1 => by
    simp only [cocycleProdGen, cocycleProdGen_scheduleRev_fwd A d z n,
      scheduleMap_iterate_scheduleRev, scheduleDerivMat_scheduleRev]
    simp only [Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc J_rev J_rev, J_rev_mul_self, Matrix.one_mul]

lemma cocycleProdGen_scheduleRev_inv (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus)
    (n : ℕ) :
    cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleRev d z) n =
      J_rev * cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n * J_rev := by
  have h := cocycleProdGen_scheduleRev_fwd A d (scheduleRev d z) n
  rw [R08.scheduleRev_involutive] at h
  calc cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleRev d z) n
      = J_rev * (J_rev * cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleRev d z) n * J_rev) * J_rev := by
          simp only [Matrix.mul_assoc, J_rev_mul_self, Matrix.mul_one]
          rw [← Matrix.mul_assoc, J_rev_mul_self, Matrix.one_mul]
    _ = J_rev * cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n * J_rev := by rw [← h]

lemma isScheduleRegular_scheduleRev {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) :
    IsScheduleRegular A d (scheduleRev d z) (revLift Y) (revLift E) χ := by
  obtain ⟨hχ, hdet_ne, hEf, hYf, hEb, hYb⟩ := hreg
  have hnorm_fwd : ∀ (n : ℕ) (v : ℝ × ℝ),
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleRev d z) n) (revLift v)) =
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) v) := fun n v => by
    rw [cocycleProdGen_scheduleRev_fwd, matApp_mul_eq, matApp_mul_eq, matApp_J_rev, matApp_J_rev,
      show revLift (revLift v) = v by ext <;> simp [revLift], norm2_revLift]
  have hnorm_inv : ∀ (n : ℕ) (v : ℝ × ℝ),
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleRev d z) n) (revLift v)) =
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) v) := fun n v => by
    rw [cocycleProdGen_scheduleRev_inv, matApp_mul_eq, matApp_mul_eq, matApp_J_rev, matApp_J_rev,
      show revLift (revLift v) = v by ext <;> simp [revLift], norm2_revLift]
  refine ⟨hχ, by rw [det2_revLift]; exact neg_ne_zero.mpr (by rw [show det2 Y E = -det2 E Y by unfold det2; ring]; exact neg_ne_zero.mpr hdet_ne), ?_, ?_, ?_, ?_⟩
  · simpa only [hnorm_fwd] using hYb
  · simpa only [hnorm_fwd] using hEb
  · simpa only [hnorm_inv] using hYf
  · simpa only [hnorm_inv] using hEf

lemma mem_scheduleRegSet_scheduleRev_iff (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    scheduleRev d z ∈ scheduleRegSet A d ↔ z ∈ scheduleRegSet A d := by
  constructor
  · rintro ⟨E, Y, χ, hreg⟩
    refine ⟨revLift Y, revLift E, χ, ?_⟩
    simpa only [R08.scheduleRev_involutive] using isScheduleRegular_scheduleRev hreg
  · rintro ⟨E, Y, χ, hreg⟩
    exact ⟨revLift Y, revLift E, χ, isScheduleRegular_scheduleRev hreg⟩

lemma torusCanonLift_scheduleRev (d : SineSchedule) (z : Fin d.period × RadianTorus) :
    torusCanonLift (scheduleRev d z).2 = revLift (torusCanonLift z.2) := rfl

/-! ### 2. Uniform `C¹` deviation bound on `projPiece A d m` -/

private lemma holo_deriv_diff_bound {F : ℂ → ℂ × ℂ} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) r₀))
    (hF_bd : ∀ ζ ∈ ball (0 : ℂ) r₀, ‖F ζ‖ ≤ M) :
    ∀ u ∈ Icc (-(r₀ / 4)) (r₀ / 4),
      ‖deriv F (u : ℂ) - deriv F 0‖ ≤ (320 * M / r₀ ^ 2) * |u| := by
  -- Step 1: On `ball 0 (r₀ / 2)`, `‖deriv F ζ‖ ≤ 4 * M / r₀` via Cauchy estimate on `closedBall ζ (r₀ / 4)`
  have hd_bd : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 2), ‖deriv F ζ‖ ≤ 4 * M / r₀ := fun ζ hζ => by
    have hζ_lt : ‖ζ‖ < r₀ / 2 := by simpa [mem_ball, dist_zero_right] using hζ
    have hcb : closedBall ζ (r₀ / 4) ⊆ ball (0 : ℂ) r₀ := fun w hw => by
      rw [mem_ball, dist_zero_right]
      have htri : ‖w‖ ≤ ‖ζ‖ + ‖w - ζ‖ := norm_le_insert' w ζ
      have hw' : ‖w - ζ‖ ≤ r₀ / 4 := by simpa [mem_closedBall, dist_eq_norm] using hw
      linarith
    have hdiff_on : DiffContOnCl ℂ F (ball ζ (r₀ / 4)) :=
      ⟨hF_diff.mono (ball_subset_closedBall.trans hcb),
       (hF_diff.mono hcb).continuousOn.mono (by rw [closure_ball ζ (by positivity)])⟩
    have hsp : ∀ w ∈ sphere ζ (r₀ / 4), ‖F w‖ ≤ M := fun w hw =>
      hF_bd w (hcb (sphere_subset_closedBall hw))
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < r₀ / 4) hdiff_on hsp
    exact hcau.trans_eq (by field_simp [hr₀.ne'])
  -- Step 2: Apply `holo_lip_at_zero_of_ball_bound` to `G(ζ) = deriv F ζ - deriv F 0` on `ball 0 (r₀ / 2)`
  let G : ℂ → ℂ × ℂ := fun ζ => deriv F ζ - deriv F 0
  have hG0 : G 0 = 0 := sub_self _
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) (r₀ / 2)) := by
    have hF_an : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 2), AnalyticAt ℂ F ζ := fun ζ hζ =>
      (hF_diff.analyticOnNhd isOpen_ball) ζ (ball_subset_ball (by linarith) hζ)
    have hd_diff : DifferentiableOn ℂ (deriv F) (ball (0 : ℂ) (r₀ / 2)) := fun ζ hζ =>
      (hF_an ζ hζ).deriv.differentiableAt.differentiableWithinAt
    exact hd_diff.sub (differentiableOn_const _)
  have hG_bd : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 2), ‖G ζ‖ ≤ 8 * M / r₀ := fun ζ hζ => by
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (r₀ / 2) := mem_ball_self (by positivity)
    calc ‖deriv F ζ - deriv F 0‖ ≤ ‖deriv F ζ‖ + ‖deriv F 0‖ := norm_sub_le _ _
      _ ≤ 4 * M / r₀ + 4 * M / r₀ := add_le_add (hd_bd ζ hζ) (hd_bd 0 h0_mem)
      _ = 8 * M / r₀ := by ring
  intro u hu
  have hu_le : |u| ≤ (r₀ / 2) / 2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hGu := holo_lip_at_zero_of_ball_bound (by positivity : 0 < r₀ / 2) (by positivity : 0 ≤ 8 * M / r₀)
    hG0 hG_diff hG_bd hu_le
  exact hGu.trans_eq (by field_simp [hr₀.ne']; ring)

private lemma single_curve_reparam_Gamma0_c1 (D : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A A_hi d_max χ₀ r_0 b : ℝ} {i_ref : ℕ}
    (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hr0_pos : 0 < r_0) (hr0_le1 : r_0 ≤ 1) (hbr : |b| * r_0 ≤ 1 / 2)
    (hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ r_0 / 4) :
    let K₂ := 640 * pullbackLipConst (A_hi * d_max) i_ref / r_0 ^ 2
    ∀ u₁ ∈ Icc (-δ) δ, ∀ u₂ ∈ Icc (-δ) δ,
      norm2 ((D.Γ 0 (projParamR b u₂) - D.Γ 0 (projParamR b u₁)) - (u₂ - u₁) • D.Y) ≤
        K₂ * δ * |u₂ - u₁| := by
  intro K₂ u₁ hu₁ u₂ hu₂
  let F : ℂ → ℂ × ℂ := fun ζ => D.Γ_C 0 (projParam b ζ) - toC2 D.z₀
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) r_0) :=
    ((D.differentiable_Γ_C 0).comp_differentiableOn
      (differentiableOn_projParam hbr)).sub (differentiableOn_const _)
  have hMp_nn : 0 ≤ pullbackLipConst (A_hi * d_max) i_ref :=
    le_trans zero_le_one (pullbackLipConst_ge_one (by positivity) i_ref)
  have hF_bd : ∀ ζ ∈ ball (0 : ℂ) r_0, ‖F ζ‖ ≤ pullbackLipConst (A_hi * d_max) i_ref :=
    fun ζ hζ => by
      have hζ_lt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
      have hp := projParam_disk_bounds
        ((mul_le_mul_of_nonneg_left hζ_lt.le (abs_nonneg b)).trans hbr)
      exact single_curve_Gamma0_ball_bound D hAhi hd1 hc_bd hA0 hA_hi hK_eq
        (by linarith only [hR13]) hZ_ref
        (by rw [mem_ball, dist_zero_right]; linarith only [hp.2.2.1, hζ_lt, hr0_le1])
  have hd_diff := holo_deriv_diff_bound hr0_pos hMp_nn hF_diff hF_bd
  -- Compute `deriv F 0 = toC2 D.Y`
  have hdF0 : deriv F 0 = toC2 D.Y := by
    have hp0 : projParam b 0 = 0 := by simp [projParam]
    have hdp0 : HasDerivAt (projParam b) 1 0 := by
      have h1 : HasDerivAt (fun ζ : ℂ => ζ) 1 0 := hasDerivAt_id 0
      have h2 : HasDerivAt (fun ζ : ℂ => (1 : ℂ) - (b : ℂ) * ζ) (-(b : ℂ)) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub
          ((hasDerivAt_id (0 : ℂ)).const_mul (b : ℂ))).congr_deriv (by ring)
      exact (h1.fun_div h2 (by simp)).congr_deriv (by simp)
    have hΓ0 : HasDerivAt (D.Γ_C 0) (toC2 D.Y) (projParam b 0) := by
      rw [hp0]
      have h := (D.differentiable_Γ_C 0 0).hasDerivAt
      have h2 : deriv (D.Γ_C ((0 : ℕ) : ℤ)) 0 = toC2 (D.Y_seq 0) := (D.Γ_C_zero_at_nat 0).2
      have hY0 : D.Y_seq 0 = D.Y := by simp [RegularOrbitData.Y_seq, sineDerivProd, matAppR]
      rw [Nat.cast_zero, hY0] at h2
      rwa [h2] at h
    have hF0' : HasDerivAt F (toC2 D.Y) 0 := by
      have hcomp := hΓ0.scomp 0 hdp0
      have hsub := hcomp.sub_const (toC2 D.z₀)
      simpa [F] using hsub
    exact hF0'.deriv
  -- Apply real Mean Value Theorem to `g(u) = F(u) - (u : ℂ) • toC2 D.Y` on `Icc (-δ) δ`
  let g : ℝ → ℂ × ℂ := fun u => F (u : ℂ) - (u : ℂ) • toC2 D.Y
  have hg_deriv : ∀ u ∈ Icc (-δ) δ, HasDerivAt g (deriv F (u : ℂ) - toC2 D.Y) u := fun u hu => by
    have hu_ball : (u : ℂ) ∈ ball (0 : ℂ) r_0 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have : |u| ≤ δ := abs_le.mpr hu
      linarith
    have hF_at : HasDerivAt F (deriv F (u : ℂ)) (u : ℂ) :=
      ((hF_diff.analyticOnNhd isOpen_ball) (u : ℂ) hu_ball).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => F (x : ℂ)) (deriv F (u : ℂ)) u := by
      have hc := (hF_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u Complex.ofRealCLM.hasDerivAt
      exact hc.congr_deriv (by change (1 : ℂ) • deriv F (u : ℂ) = deriv F (u : ℂ); exact one_smul ℂ _)
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) • toC2 D.Y) (toC2 D.Y) u := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
      simpa using hc.smul_const (toC2 D.Y)
    exact h1.fun_sub h2
  have hg_norm : ∀ u ∈ Icc (-δ) δ, ‖deriv F (u : ℂ) - toC2 D.Y‖ ≤ (320 * pullbackLipConst (A_hi * d_max) i_ref / r_0 ^ 2) * δ :=
    fun u hu => by
      rw [← hdF0]
      have hu_in : u ∈ Icc (-(r_0 / 4)) (r_0 / 4) := ⟨by linarith [hu.1, hδ_le], by linarith [hu.2, hδ_le]⟩
      have h1 := hd_diff u hu_in
      have h2 : |u| ≤ δ := abs_le.mpr hu
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hmvt : ‖g u₂ - g u₁‖ ≤ (320 * pullbackLipConst (A_hi * d_max) i_ref / r_0 ^ 2 * δ) * ‖u₂ - u₁‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun u => deriv F (u : ℂ) - toC2 D.Y)
      (fun u hu => (hg_deriv u hu).hasDerivWithinAt) hg_norm (convex_Icc (-δ) δ) hu₁ hu₂
  have hto : toC2 ((D.Γ 0 (projParamR b u₂) - D.Γ 0 (projParamR b u₁)) - (u₂ - u₁) • D.Y) = g u₂ - g u₁ := by
    dsimp only [g, F]
    rw [projParam_ofReal, projParam_ofReal, ← D.toC2_Γ 0, ← D.toC2_Γ 0]
    ext <;> simp [toC2] <;> ring
  have heuc := eucNorm2_le_two_mul_norm_toC2 ((D.Γ 0 (projParamR b u₂) - D.Γ 0 (projParamR b u₁)) - (u₂ - u₁) • D.Y)
  rw [hto] at heuc
  calc norm2 ((D.Γ 0 (projParamR b u₂) - D.Γ 0 (projParamR b u₁)) - (u₂ - u₁) • D.Y)
      ≤ 2 * ‖g u₂ - g u₁‖ := heuc
    _ ≤ 2 * ((320 * pullbackLipConst (A_hi * d_max) i_ref / r_0 ^ 2 * δ) * ‖u₂ - u₁‖) :=
        mul_le_mul_of_nonneg_left hmvt zero_le_two
    _ = K₂ * δ * |u₂ - u₁| := by rw [Real.norm_eq_abs]; dsimp only [K₂]; ring

/-- Uniform short-arc Lipschitz AND `C¹` deviation bounds on `projPiece A d m`. -/
lemma exists_projPiece_shortArc_c1 {A : ℝ} (hA : 0 < A) (d : SineSchedule) (m : ℕ) :
    ∃ (δ_m L_m K_m : ℝ),
      0 < δ_m ∧ δ_m ≤ 1 ∧ 0 ≤ L_m ∧ 0 ≤ K_m ∧
      (∀ z ∈ projPiece A d m, z.1.val = (decodePiece m).2.1) ∧
      (∀ z ∈ projPiece A d m, borelProjGamma A d m z 0 = torusCanonLift z.2) ∧
      (∀ z ∈ projPiece A d m, ∀ u ∈ Icc (-δ_m) δ_m,
        ∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
          dist ((scheduleMap A d)^[n] (z.1, radianLiftProj (borelProjGamma A d m z u))).2
            ((scheduleMap A d)^[n] z).2 ≤ C * Real.exp (-β * (n : ℝ))) ∧
      (∀ z ∈ projPiece A d m, ∀ z' ∈ projPiece A d m, ∀ u ∈ Icc (-δ_m) δ_m,
        norm2 ((borelProjGamma A d m z' u - torusCanonLift z'.2) -
          (borelProjGamma A d m z u - torusCanonLift z.2)) ≤
        L_m * |u| * norm2 (torusCanonLift z'.2 - torusCanonLift z.2)) ∧
      (∀ z ∈ projPiece A d m, ∀ δ : ℝ, 0 < δ → δ ≤ δ_m →
        ∀ u₁ ∈ Icc (-δ) δ, ∀ u₂ ∈ Icc (-δ) δ,
          norm2 ((borelProjGamma A d m z u₂ - borelProjGamma A d m z u₁) -
            (u₂ - u₁) • normY (decodeIdx m) A d z) ≤ K_m * δ * |u₂ - u₁|) := by
  obtain ⟨δ₀, B_m, L_m, hδ₀_pos, hδ₀_le1, hBm_nn, hLm_nn, h4Bδ, hsh, hb_bd, hΓ_bor, hΓ0, hlip⟩ :=
    exists_projPiece_shortArc_lip hA d m
  let idx : Bool := decodeIdx m
  have hidx : decodeIdx m = idx := rfl
  obtain ⟨k_bin, i_sh, idx_n, a_box, b_box, hdec⟩ :
      ∃ k_bin i_sh idx_n a_box b_box, decodePiece m = (k_bin, i_sh, idx_n, a_box, b_box) :=
    ⟨_, _, _, _, _, rfl⟩
  obtain ⟨a, q_χ, m_f, m_Q, hcode⟩ :
      ∃ a q_χ m_f m_Q, (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm k_bin = (a, q_χ, m_f, m_Q) :=
    ⟨_, _, _, _, rfl⟩
  by_cases hne : (projPiece A d m).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨hχ₀_pos, _, _, _, _, _, _, _⟩ :=
      unpack_projPiece_code hA hidx hdec hcode hz₀
    set χ₀ : ℝ := (q_χ : ℝ)
    set K_f : ℝ := (m_f : ℝ) + 1
    have hKf : 1 ≤ K_f := by dsimp [K_f]; linarith [Nat.cast_nonneg (α := ℝ) m_f]
    set A_hi : ℝ := max 1 A
    set d_max : ℝ := max 1 (max |d.entry 0| |d.entry 1|)
    have hAhi : 1 ≤ A_hi := le_max_left _ _
    have hd1 : 1 ≤ d_max := le_max_left _ _
    have hd_bd : ∀ k : ℕ, |d.entry k| ≤ d_max := fun k => by
      cases d with
      | constant => simp [SineSchedule.entry, d_max]
      | alternating γ =>
        have : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases this with h0 | h1'
        · simp only [SineSchedule.entry, h0, ↓reduceIte, d_max]
          exact le_max_of_le_right (le_max_left _ _)
        · simp only [SineSchedule.entry, h1', one_ne_zero, ↓reduceIte, d_max]
          exact le_max_of_le_right (le_max_right _ _)
    let i_cut : ℕ := binCutoff 1 K_f A_hi d_max χ₀ 10
    let i_ref : ℕ := max (Nat.ceil (Real.log 13 / ((800 / 1000) * χ₀)) + 1) i_cut
    let r_0 : ℝ := min 1 ((2 * (B_m + 1))⁻¹)
    have hr0_pos : 0 < r_0 :=
      lt_min zero_lt_one (inv_pos.mpr (mul_pos two_pos (by linarith only [hBm_nn])))
    have hr0_le1 : r_0 ≤ 1 := min_le_left _ _
    let δ_m : ℝ := min δ₀ (r_0 / 4)
    have hδm_pos : 0 < δ_m := lt_min hδ₀_pos (div_pos hr0_pos (by norm_num))
    have hδm_le0 : δ_m ≤ δ₀ := min_le_left _ _
    have hδm_le1 : δ_m ≤ 1 := hδm_le0.trans hδ₀_le1
    let K_m : ℝ := 640 * pullbackLipConst (A_hi * d_max) i_ref / r_0 ^ 2
    have hKm_nn : 0 ≤ K_m :=
      div_nonneg (mul_nonneg (by norm_num)
        (le_trans zero_le_one (pullbackLipConst_ge_one (mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1])) i_ref)))
        (sq_nonneg r_0)
    refine ⟨δ_m, L_m, K_m, hδm_pos, hδm_le1, hLm_nn, hKm_nn, hsh, hΓ0, ?_, ?_, ?_⟩
    · intro z hz u hu
      have hu0 : u ∈ Icc (-δ₀) δ₀ := ⟨by linarith only [hu.1, hδm_le0], by linarith only [hu.2, hδm_le0]⟩
      obtain ⟨_, _, _, _, hbr, _, hreg_l, _⟩ := unpack_projPiece_code hA hidx hdec hcode hz
      have hz_eq : radianLiftProj (torusCanonLift z.2) = z.2 := radianLiftProj_torusCanonLift z.2
      have hreg : IsScheduleRegular A d z (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z) := by
        simpa only [hz_eq] using hreg_l
      obtain ⟨C⟩ : Nonempty (CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
          (normE idx A d z) (normY idx A d z) 1) :=
        ⟨mkCanonicalCurve hA (d₀ := 1) one_ne_zero hz_eq hreg hbr⟩
      have hC_eq : borelProjGamma A d m z u =
          C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u) :=
        hΓ_bor z hz u hu0 C
      obtain ⟨c, hc, K, hK⟩ := C.decay (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)
      refine ⟨K, c, hc, fun n => ?_⟩
      have hiter_C : ((scheduleMap A d)^[n] (z.1, radianLiftProj (borelProjGamma A d m z u))).2 =
          radianLiftProj (C.Γ n (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)) := by
        rw [hC_eq]
        have hp := scheduleMap_iter_lift A d z.1 (C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)) n
        have htr : scheduleLiftIter A d z.1.val n (C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)) =
            C.Γ n (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u) := by
          clear hp; induction n with
          | zero => rfl
          | succ n ih => simp only [scheduleLiftIter, ih]; exact (C.transport n _).symm
        rw [htr] at hp
        exact congrArg Prod.snd hp
      have hiter_z : ((scheduleMap A d)^[n] z).2 =
          radianLiftProj (scheduleLiftIter A d z.1.val n (torusCanonLift z.2)) := by
        have hp := scheduleMap_iter_lift A d z.1 (torusCanonLift z.2) n
        rw [hz_eq] at hp; exact congrArg Prod.snd hp
      rw [hiter_C, hiter_z]
      exact (dist_radianLiftProj_le_norm2 _ _).trans (hK n)
    · intro z hz z' hz' u hu
      exact hlip z hz z' hz' u ⟨by linarith only [hu.1, hδm_le0], by linarith only [hu.2, hδm_le0]⟩
    · intro z hz δ hδ_pos hδ_le u₁ hu₁ u₂ hu₂
      have hu₁0 : u₁ ∈ Icc (-δ₀) δ₀ := ⟨by linarith only [hu₁.1, hδ_le, hδm_le0], by linarith only [hu₁.2, hδ_le, hδm_le0]⟩
      have hu₂0 : u₂ ∈ Icc (-δ₀) δ₀ := ⟨by linarith only [hu₂.1, hδ_le, hδm_le0], by linarith only [hu₂.2, hδ_le, hδm_le0]⟩
      obtain ⟨_, _, hz_sh, _, hbr, _, hreg_l, hEY_s⟩ := unpack_projPiece_code hA hidx hdec hcode hz
      have hb_eq0 : ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
          (normE idx A d z) (normY idx A d z) 1),
          borelProjB idx A d k_bin z = -(1 / 2 : ℝ) * coordProj idx
            (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
        have h1 : (decodePiece m).1 = k_bin := by rw [hdec]
        rw [← hidx, ← h1]; exact fun C => borelProjB_eq_of_mem_projPiece hA hz C
      have hpack := single_point_code_pack hA hχ₀_pos hKf hAhi hd1 (le_max_right _ _) hd_bd rfl
        hz_sh hb_eq0 hbr hreg_l hEY_s
      let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
        rfl hreg_l hbr
      have hDK : D.K_seq = fun k : ℤ => A * d.entry (i_sh + k).natAbs := hpack.1
      have hD_Zref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
          ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1 := fun w hw => by
        have h1 := (hpack.2.2.2.2.2.2 i_ref (le_max_right _ _) i_ref le_rfl w hw).1
        rwa [hDK]
      clear hpack
      let C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2) (normE idx A d z) (normY idx A d z) 1 :=
        mkCanonicalCurve hA (d₀ := 1) one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
          rfl hreg_l hbr
      have hC_eq_D : ∀ t, C.Γ 0 t = D.Γ 0 t := fun _ => rfl
      have h1 : borelProjGamma A d m z u₁ = D.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u₁) := by
        rw [← hC_eq_D]; exact hΓ_bor z hz u₁ hu₁0 C
      have h2 : borelProjGamma A d m z u₂ = D.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u₂) := by
        rw [← hC_eq_D]; exact hΓ_bor z hz u₂ hu₂0 C
      rw [h1, h2]
      have hDY : D.Y = normY (decodeIdx m) A d z := rfl
      rw [← hDY]
      have hbr_b : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * r_0 ≤ 1 / 2 := by
        have hb1 := hb_bd z hz
        have hle : r_0 ≤ (2 * (B_m + 1))⁻¹ := min_le_right _ _
        have hposB : 0 < B_m + 1 := by linarith only [hBm_nn]
        calc |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * r_0
            ≤ (B_m + 1) * (2 * (B_m + 1))⁻¹ := mul_le_mul (by linarith only [hb1]) hle hr0_pos.le hposB.le
          _ = 1 / 2 := by field_simp [hposB.ne']
      have hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := by
        have h800 : (0 : ℝ) < (800 / 1000) * χ₀ := mul_pos (by norm_num) hχ₀_pos
        have hi_ge : Real.log 13 / ((800 / 1000) * χ₀) ≤ (i_ref : ℝ) := by
          have h1' : (Nat.ceil (Real.log 13 / ((800 / 1000) * χ₀)) : ℝ) ≤ (i_ref : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) (le_max_left _ _)
          exact (Nat.le_ceil _).trans h1'
        have hlog : Real.log 13 ≤ (800 / 1000) * χ₀ * (i_ref : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ h800).mp hi_ge
        exact (Real.exp_log (by norm_num : (0 : ℝ) < 13)).symm.le.trans (Real.exp_le_exp.mpr hlog)
      have hc_bd : ∀ k : ℕ, |d.entry ((i_sh : ℤ) + (k : ℤ)).natAbs| ≤ d_max := fun k => hd_bd _
      exact single_curve_reparam_Gamma0_c1 D (c_seq := fun k : ℤ => d.entry ((i_sh : ℤ) + k).natAbs)
        hAhi hd1 hc_bd hA.le (le_max_right _ _) hDK
        hr0_pos hr0_le1 hbr_b hR13 hD_Zref hδ_pos (hδ_le.trans (min_le_right _ _)) u₁ hu₁ u₂ hu₂
  · refine ⟨1, 0, 0, zero_lt_one, le_rfl, le_rfl, le_rfl,
      fun z hz => False.elim (hne ⟨z, hz⟩), fun z hz => False.elim (hne ⟨z, hz⟩),
      fun z hz => False.elim (hne ⟨z, hz⟩), fun z hz => False.elim (hne ⟨z, hz⟩),
      fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-! ### 3. Paired two-sided pieces `twoSidedPiece A d m m'` -/

/-- Paired regular piece where `z ∈ projPiece A d m` and `scheduleRev d z ∈ projPiece A d m'`. -/
def twoSidedPiece (A : ℝ) (d : SineSchedule) (m m' : ℕ) : Set (Fin d.period × RadianTorus) :=
  projPiece A d m ∩ (scheduleRev d) ⁻¹' (projPiece A d m')

lemma measurableSet_twoSidedPiece (A : ℝ) (d : SineSchedule) (m m' : ℕ) :
    MeasurableSet (twoSidedPiece A d m m') :=
  (measurableSet_projPiece A d m).inter ((measurableSet_projPiece A d m').preimage (measurable_scheduleRev d))

lemma iUnion_twoSidedPiece_eq_regSet {A : ℝ} (hA : 0 < A) (d : SineSchedule) :
    (⋃ m : ℕ, ⋃ m' : ℕ, twoSidedPiece A d m m') = scheduleRegSet A d := by
  ext z; simp only [mem_iUnion, twoSidedPiece, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨m, _, hzm, _⟩; exact hzm.1
  · intro hz
    have hcov := (scheduleRegSet_eq_iUnion_projPiece hA d).symm
    have hz1 : z ∈ ⋃ m, projPiece A d m := hcov.symm ▸ hz
    have hz2 : scheduleRev d z ∈ ⋃ m', projPiece A d m' :=
      hcov.symm ▸ (mem_scheduleRegSet_scheduleRev_iff A d z).mpr hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz1
    obtain ⟨m', hm'⟩ := mem_iUnion.mp hz2
    exact ⟨m, m', hm, hm'⟩

/-- Short unstable arc obtained by time-reversing the short stable arc at `scheduleRev d z`. -/
noncomputable def borelProjUnstable (A : ℝ) (d : SineSchedule) (m' : ℕ)
    (z : Fin d.period × RadianTorus) (t : ℝ) : ℝ × ℝ :=
  revLift (borelProjGamma A d m' (scheduleRev d z) t)

lemma measurable_borelProjUnstable (A : ℝ) (d : SineSchedule) (m' : ℕ) :
    Measurable (fun p : (Fin d.period × RadianTorus) × ℝ => borelProjUnstable A d m' p.1 p.2) := by
  have hrev : Measurable revLift := measurable_snd.prodMk measurable_fst
  exact hrev.comp ((measurable_borelProjGamma A d m').comp
    (((measurable_scheduleRev d).comp measurable_fst).prodMk measurable_snd))

/-- Initial velocity of `borelProjUnstable A d m' z` at `t = 0`: collinear with the unstable line. -/
noncomputable def unstableVelOf (A : ℝ) (d : SineSchedule) (m' : ℕ)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  revLift (normY (decodeIdx m') A d (scheduleRev d z))

lemma det2_stable_unstable_ne_zero {A : ℝ} {d : SineSchedule} {m m' : ℕ}
    {z : Fin d.period × RadianTorus} (hz : z ∈ twoSidedPiece A d m m') :
    det2 (normY (decodeIdx m) A d z) (unstableVelOf A d m' z) ≠ 0 := by
  have hz_reg : z ∈ scheduleRegSet A d := hz.1.1
  have hrev_reg : scheduleRev d z ∈ scheduleRegSet A d := hz.2.1
  obtain ⟨_, _, hreg_s⟩ := normYE_spec_of_regSet hz_reg hz.1.2.2.1
  obtain ⟨_, _, hreg_u⟩ := normYE_spec_of_regSet hrev_reg hz.2.2.2.1
  have hreg_z_u : IsScheduleRegular A d z (revLift (normY (decodeIdx m') A d (scheduleRev d z)))
      (revLift (normE (decodeIdx m') A d (scheduleRev d z))) (scheduleChiSel A d (scheduleRev d z)) := by
    simpa only [R08.scheduleRev_involutive] using isScheduleRegular_scheduleRev hreg_u
  -- `normY` decays forward at rate `-χ`, `unstableVelOf` expands forward at rate `+χ'`, so they cannot be collinear!
  intro hdet0
  have hY_ne : normY (decodeIdx m) A d z ≠ 0 := fun h0 => by
    have := hreg_s.2.1; rw [h0] at this; simp [det2] at this
  have hU_ne : unstableVelOf A d m' z ≠ 0 := fun h0 => by
    have hdet' : det2 (unstableVelOf A d m' z) (revLift (normE (decodeIdx m') A d (scheduleRev d z))) ≠ 0 :=
      hreg_z_u.2.1
    rw [h0] at hdet'; simp [det2] at hdet'
  -- Collinear nonzero vectors are scalar multiples: `U = c • Y` with `c ≠ 0`
  have hcol : ∃ c : ℝ, c ≠ 0 ∧ unstableVelOf A d m' z = c • normY (decodeIdx m) A d z := by
    by_cases h1 : (normY (decodeIdx m) A d z).1 ≠ 0
    · refine ⟨(unstableVelOf A d m' z).1 / (normY (decodeIdx m) A d z).1, ?_, ?_⟩
      · intro h0
        have hu1 : (unstableVelOf A d m' z).1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h1
        have hu2 : (unstableVelOf A d m' z).2 = 0 := by
          unfold det2 at hdet0; rw [hu1, mul_zero, sub_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_left h1
        exact hU_ne (Prod.ext hu1 hu2)
      · ext
        · simp [div_mul_cancel₀ _ h1]
        · unfold det2 at hdet0
          simp only [Prod.smul_snd, smul_eq_mul]
          field_simp [h1]; linarith
    · push Not at h1
      have h2 : (normY (decodeIdx m) A d z).2 ≠ 0 := fun h2' => hY_ne (Prod.ext h1 h2')
      refine ⟨(unstableVelOf A d m' z).2 / (normY (decodeIdx m) A d z).2, ?_, ?_⟩
      · intro h0
        have hu2 : (unstableVelOf A d m' z).2 = 0 := (div_eq_zero_iff.mp h0).resolve_right h2
        have hu1 : (unstableVelOf A d m' z).1 = 0 := by
          unfold det2 at hdet0; rw [h1, hu2, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_left h2
        exact hU_ne (Prod.ext hu1 hu2)
      · ext
        · unfold det2 at hdet0; rw [h1, zero_mul, zero_sub, neg_eq_zero] at hdet0
          have hu1 : (unstableVelOf A d m' z).1 = 0 := (mul_eq_zero.mp hdet0).resolve_left h2
          simp [h1, hu1]
        · simp [div_mul_cancel₀ _ h2]
  obtain ⟨c, hc_ne, hU_eq⟩ := hcol
  -- Compare forward log-norm/n limits: `+χ' > 0` vs `-χ < 0`, contradiction!
  have hlim_pos := hreg_z_u.2.2.1
  have hlim_neg := hreg_s.2.2.2.1
  have hdiff : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
        (unstableVelOf A d m' z))) / (n : ℝ) -
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
        (normY (decodeIdx m) A d z))) / (n : ℝ)) atTop (𝓝 0) := by
    have hlogc : Tendsto (fun n : ℕ => Real.log |c| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine hlogc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hyn : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
        (normY (decodeIdx m) A d z)) ≠ 0 := by
      intro h0
      have hv0 : matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
          (normY (decodeIdx m) A d z) = 0 := (norm2_zero_iff _).mp h0
      have hdetM : (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det = 1 :=
        cocycleProdGen_scheduleMap_det A d z n
      have h0' : det2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
          (normE (decodeIdx m) A d z))
          (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
            (normY (decodeIdx m) A d z)) = 0 := by rw [hv0]; simp [det2]
      rw [det2_matApp_eq, hdetM, one_mul] at h0'
      exact hreg_s.2.1 h0'
    rw [hU_eq, show matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
        (c • normY (decodeIdx m) A d z) =
        c • matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n)
          (normY (decodeIdx m) A d z) by ext <;> simp [matApp] <;> ring,
      norm2_smul', Real.log_mul (abs_ne_zero.mpr hc_ne) hyn, add_div, add_sub_cancel_right]
  have hlim_sub := hlim_pos.sub hlim_neg
  have h0eq := tendsto_nhds_unique hdiff hlim_sub
  linarith [hreg_s.1, hreg_z_u.1]

end SmallParameterStandardMap.Rigidity.R09
