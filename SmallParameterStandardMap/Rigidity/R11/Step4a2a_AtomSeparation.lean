module

public import SmallParameterStandardMap.Rigidity.R11.Step4a1_PatchAndReturnMatching

@[expose] public section

/-!
# Separation of the target positions on the return patch

At a fixed source point the conditional probabilities sum to one. Among the atoms of
weight at least `b`, keep all dates at which either velocity has bounded absolute log
length. Regularity makes the resulting set of positions finite. Separating just the
*positions* suffices, even when several dates give the same position. This formulation
uses countably many measurable inequalities and does not need a continuous enumeration
of the other atoms.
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

/-- The phase coordinates of the target code. -/
def codePos (c : CrossingCode) : RadianTorus := c.2.2.2.2.1

/-- Select the canonical velocity in the indicated time direction.
The forward stable velocity corresponds to `true`. -/
def arcVel (s : Bool) (c : CrossingCode) : ℝ × ℝ :=
  if s then c.2.2.2.2.2.2 else c.2.2.2.2.2.1

def speedWindow (s : Bool) (c : CrossingCode) : ℝ :=
  |Real.log (norm2 (arcVel s c))|

lemma measurable_codePos : Measurable codePos :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_snd)))

lemma measurable_arcVel (s : Bool) : Measurable (arcVel s) := by
  have h : Measurable (fun c : CrossingCode => c.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_snd)))
  cases s
  · exact h.fst
  · exact h.snd

lemma measurable_speedWindow (s : Bool) : Measurable (speedWindow s) := by
  have h := measurable_arcVel s
  exact (Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
    ((h.fst.pow_const 2).add (h.snd.pow_const 2)))).abs

private lemma eventually_abs_large_of_ratio {f : ℕ → ℝ} {χ : ℝ}
    (hχ : χ ≠ 0) (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 χ)) (M : ℝ) :
    ∀ᶠ n in atTop, M < |f n| := by
  have hpos := half_pos (abs_pos.mpr hχ)
  filter_upwards [hf.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hχ))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (M / (|χ| / 2))),
    eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change |χ| / 2 < |f n / (n : ℝ)| at h1
  rw [abs_div, abs_of_pos hn'] at h1
  exact ((div_lt_iff₀ hpos).mp h2).trans (by rw [mul_comm]; exact (lt_div_iff₀ hn').mp h1)

lemma finite_speed_dates {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (s : Bool) (M : ℝ) :
    {j : ℤ | speedWindow s (codeShift γ j X.encode) < M}.Finite := by
  let v := arcVel s X.encode
  let f := fun n : ℕ => Real.log (norm2 (matApp
    (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
      (scheduleDerivMat X.label.scale X.label.schedule) X.point n) v))
  let g := fun n : ℕ => Real.log (norm2 (matApp
    (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
      (scheduleInvDerivMat X.label.scale X.label.schedule) X.point n) v))
  have hF : ∀ᶠ n in atTop, M < |f n| := by
    cases s
    · exact eventually_abs_large_of_ratio hreg.1.ne' hreg.2.2.1 M
    · exact eventually_abs_large_of_ratio (neg_ne_zero.mpr hreg.1.ne') hreg.2.2.2.1 M
  have hG : ∀ᶠ n in atTop, M < |g n| := by
    cases s
    · exact eventually_abs_large_of_ratio (neg_ne_zero.mpr hreg.1.ne') hreg.2.2.2.2.1 M
    · exact eventually_abs_large_of_ratio hreg.1.ne' hreg.2.2.2.2.2 M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hF.and hG)
  refine (Set.finite_Icc (-(N : ℤ)) N).subset fun j hj => ?_
  have hfield : arcVel s (codeShift γ j X.encode) =
      matApp (cocycleZMat X.label.scale X.label.schedule X.point j) v := by
    rw [codeShift_encode]
    cases s
    · exact (shiftDate_encode_fields X j).2.2.2.1
    · exact (shiftDate_encode_fields X j).2.2.2.2
  change |Real.log (norm2 (arcVel s (codeShift γ j X.encode)))| < M at hj
  rw [hfield] at hj
  rw [mem_Icc]
  cases j with
  | ofNat n =>
    have h : n < N := lt_of_not_ge fun hn => (hN n hn).1.not_ge hj.le
    change -(N : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ N
    omega
  | negSucc n =>
    have h : n + 1 < N := lt_of_not_ge fun hn => (hN (n + 1) hn).2.not_ge hj.le
    omega

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- All atoms on the selected piece have regular target representatives. -/
lemma target_regular_on_G {j : ℕ}
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ D.G j) :
    ∃ (X : LabeledCrossing γ) (χ : ℝ), X.encode = x.2 ∧
      IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ := by
  rw [D.G_eq_diff] at hx
  obtain ⟨_, _, hlabel, hi, _, _, _, _, _, hbr, _, ⟨χ, hreg⟩, _⟩ :=
    (D.P j).mem_spec x hx.1
  rw [det_B_orth] at hbr
  refine ⟨⟨L₂, ((D.P j).i₂, x.2.2.2.2.2.1), x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, hbr⟩,
    χ, ?_, hreg⟩
  have h₁ := congrArg Prod.fst hlabel.symm
  have h₂ := congrArg (fun l => l.2.1) hlabel.symm
  have h₃ := congrArg (fun l => l.2.2) hlabel.symm
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ (Prod.ext hi.symm rfl)))

def heavyIndices (b : ℝ) (q : (Fin L₁.schedule.period × RadianTorus) × Bool) : Set ℕ :=
  { j | q ∈ D.S j ∧ ENNReal.ofReal b ≤ D.w j q }

lemma finite_heavyIndices_ae {b : ℝ} (hb : 0 < b) :
    ∀ᵐ q ∂C.σ_fin.fst, (D.heavyIndices b q).Finite := by
  filter_upwards [D.sum_w_eq_one_ae] with q hq
  have ht := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top (hq ▸ ENNReal.one_ne_top :
    (∑' n : ℕ, if q ∈ D.S n then D.w n q else 0) ≠ ⊤)
  refine (eventually_cofinite.mp
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hb)))).subset ?_
  rintro j ⟨h1,h2⟩
  simp [h1, h2]

def candidatePositions (b M : ℝ) (q : (Fin L₁.schedule.period × RadianTorus) × Bool) :
    Set RadianTorus :=
  ⋃ j ∈ D.heavyIndices b q, ⋃ s : Bool,
    (fun m => codePos (codeShift γ m (D.Θ j q))) ''
      {m : ℤ | speedWindow s (codeShift γ m (D.Θ j q)) < M}

lemma finite_candidatePositions {b : ℝ} (M : ℝ)
    {q : (Fin L₁.schedule.period × RadianTorus) × Bool} (hq : (D.heavyIndices b q).Finite) :
    (D.candidatePositions b M q).Finite := by
  refine hq.biUnion fun j hj => Set.finite_iUnion fun s => ?_
  obtain ⟨X, χ, heq, hreg⟩ := D.target_regular_on_G
    (show (q, D.Θ j q) ∈ D.G j from ⟨hj.1, rfl⟩)
  refine Set.Finite.image _ ?_
  change X.encode = D.Θ j q at heq
  rw [← heq]
  exact finite_speed_dates X hreg s M

/-- The two strict bounds ensure that a small change of speed stays in the window. -/
def isolated (n : ℕ) (b M δ : ℝ) (q : (Fin L₁.schedule.period × RadianTorus) × Bool) : Prop :=
  (∀ s : Bool, speedWindow s (D.Θ n q) < M) ∧
  ∀ j ∈ D.heavyIndices b q, ∀ (s : Bool) (m : ℤ),
    speedWindow s (codeShift γ m (D.Θ j q)) < M →
    dist (codePos (codeShift γ m (D.Θ j q))) (codePos (D.Θ n q)) < δ →
    codePos (codeShift γ m (D.Θ j q)) = codePos (D.Θ n q)

lemma isolated_ae {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∀ᵐ q ∂C.σ_fin.fst, ∃ k l : ℕ, D.isolated n b k (1 / (l + 1 : ℝ)) q := by
  filter_upwards [D.finite_heavyIndices_ae hb] with q hq
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max (speedWindow true (D.Θ n q)) (speedWindow false (D.Θ n q)))
  let p := codePos (D.Θ n q)
  have hcl : IsClosed (D.candidatePositions b k q \ {p}) :=
    (D.finite_candidatePositions (k : ℝ) hq).sdiff.isClosed
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p
    (by simp)
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
  refine ⟨k,l, ?_, fun j hj s m hm hd => ?_⟩
  · intro s
    cases s
    · exact lt_of_le_of_lt (le_max_right _ _) hk
    · exact lt_of_le_of_lt (le_max_left _ _) hk
  · by_contra hne
    exact hsub (Metric.mem_ball.mpr (hd.trans hl))
      ⟨mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨s,m,hm,rfl⟩⟩, hne⟩

lemma measurableSet_isolated (n : ℕ) (b M δ : ℝ) :
    MeasurableSet {q | D.isolated n b M δ q} := by
  have hpos := measurable_codePos.comp (D.Θ_meas n)
  unfold isolated
  rw [ofPred_and, ofPred_forall, ofPred_forall]
  refine (MeasurableSet.iInter fun s =>
    measurableSet_lt ((measurable_speedWindow s).comp (D.Θ_meas n)) measurable_const).inter
      (MeasurableSet.iInter fun j => ?_)
  refine ((D.measurableSet_S j).inter (measurableSet_le measurable_const
    (D.measurable_w j))).imp ?_
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun m => ?_
  have hdate := (measurable_codeShift γ m).comp (D.Θ_meas j)
  have hpos' := measurable_codePos.comp hdate
  exact (measurableSet_lt ((measurable_speedWindow s).comp hdate) measurable_const).imp
    ((measurableSet_lt (hpos'.dist hpos) measurable_const).imp (measurableSet_eq_fun hpos' hpos))

lemma isolated_on_patch_ae (n : ℕ) {b c M : ℝ} (hb : 0 < b) (hc : 0 < c) (hM : c ≤ M)
    {P : Set (Fin L₁.schedule.period × RadianTorus)} (hP : MeasurableSet P)
    (hbounds : ∀ z ∈ P,
      ENNReal.ofReal b ≤ D.w n (z, (D.P n).o₁) ∧
      ENNReal.ofReal c ≤ C.φ (z, (D.P n).o₁) ∧
      C.φ (z, (D.P n).o₁) ≤ ENNReal.ofReal M) :
    ∀ᵐ z ∂(scheduleArea L₁.schedule).restrict P,
      ∃ k l : ℕ, D.isolated n b k (1 / (l + 1 : ℝ)) (z, (D.P n).o₁) := by
  let Bad := {z : Fin L₁.schedule.period × RadianTorus |
    ¬∃ k l : ℕ, D.isolated n b k (1 / (l + 1 : ℝ)) (z, (D.P n).o₁)}
  have hBad : MeasurableSet Bad := by
    change MeasurableSet {z : Fin L₁.schedule.period × RadianTorus |
      ∃ k l : ℕ, D.isolated n b k (1 / (l + 1 : ℝ)) (z, (D.P n).o₁)}ᶜ
    apply MeasurableSet.compl
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
      (measurable_id.prodMk measurable_const) (D.measurableSet_isolated n b k _)
  rw [ae_iff]
  change ((scheduleArea L₁.schedule).restrict P) Bad = 0
  rw [Measure.restrict_apply hBad]
  refine D.scheduleArea_null_of_σ_fin_baseLift_null n hb hc hM (hBad.inter hP)
    (fun z hz => hbounds z hz.2) ?_
  have hiso := ae_of_ae_map (f := Prod.fst) (μ := C.σ_fin) measurable_fst.aemeasurable
    (D.isolated_ae hb n)
  apply measure_mono_null _ (ae_iff.mp hiso)
  intro x hx
  have hxK : x ∈ (D.P n).K := ((D.G_eq_diff n) ▸ hx.1 : x ∈
    (D.P n).K \ ⋃ j < n, (D.P j).K).1
  have heq : (x.1.1, (D.P n).o₁) = x.1 :=
    Prod.ext rfl ((D.P n).mem_spec x hxK).2.1.symm
  intro hi
  exact hx.2.1 (by rw [heq]; exact hi)

end GraphDecomp

/-- Extract a single set of positive measure from a countable a.e. cover. -/
lemma positive_patch_of_ae_cover {α β : Type*} [MeasurableSpace α] [Countable β]
    {μ : Measure α} {P : Set α} (hP : MeasurableSet P) (hpos : 0 < μ P)
    {p : β → α → Prop} (hm : ∀ i, MeasurableSet {x | p i x})
    (hcov : ∀ᵐ x ∂μ.restrict P, ∃ i, p i x) :
    ∃ (i : β) (U : Set α), MeasurableSet U ∧ 0 < μ U ∧ U ⊆ P ∧ ∀ x ∈ U, p i x := by
  have hex : ∃ i, 0 < (μ.restrict P) {x | p i x} := by
    by_contra! hno
    have hzero := measure_iUnion_null (μ := μ.restrict P)
      (s := fun i => {x | p i x}) fun i => le_bot_iff.mp (hno i)
    have hfalse : ∀ᵐ _ ∂μ.restrict P, False := by
      filter_upwards [hcov, ae_iff.mpr (show (μ.restrict P)
        {x | ¬ x ∉ ⋃ i, {x | p i x}} = 0 by simp only [not_not]; exact hzero)] with x hx h
      exact h (mem_iUnion.mpr hx)
    exact hpos.ne' (by simpa [ae_iff] using hfalse)
  obtain ⟨i, hi⟩ := hex
  rw [Measure.restrict_apply (hm i)] at hi
  exact ⟨i, _, (hm i).inter hP, hi, inter_subset_right, fun _ h => h.1⟩

/-!
## Identifying the position of a compensated hit

For either flow, the bracket with the opposite normalized source velocity reads off
the signed change in speed. Positivity chooses the right source orientation. Undoing
the change in speed on the target then determines a date in the finite window.
-/

/-- The ratio of a moving velocity to the normalized one on its line. -/
def signedSpeed (s : Bool) (a : ℝ) (E Y v : ℝ × ℝ) : ℝ :=
  if s then a * det2 E v else a * det2 v Y

lemma signedSpeed_self (s : Bool) {a : ℝ} {E Y : ℝ × ℝ} (hbr : a * det2 E Y = 1) :
    signedSpeed s a E Y (if s then Y else E) = 1 := by
  cases s <;> exact hbr

lemma signedSpeed_smul (s : Bool) (a : ℝ) (E Y v : ℝ × ℝ) (c : ℝ) :
    signedSpeed s a E Y (c • v) = c * signedSpeed s a E Y v := by
  cases s <;> simp [signedSpeed, det2] <;> ring

lemma tendsto_signedSpeed {α : Type*} {l : Filter α} (s : Bool) (a : ℝ)
    {E Y v : α → ℝ × ℝ} {e y w : ℝ × ℝ} (he : Tendsto E l (𝓝 e))
    (hy : Tendsto Y l (𝓝 y)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun t => signedSpeed s a (E t) (Y t) (v t)) l (𝓝 (signedSpeed s a e y w)) := by
  cases s
  · exact tendsto_const_nhds.mul ((hv.fst_nhds.mul hy.snd_nhds).sub (hv.snd_nhds.mul hy.fst_nhds))
  · exact tendsto_const_nhds.mul ((he.fst_nhds.mul hv.snd_nhds).sub (he.snd_nhds.mul hv.fst_nhds))

def directedExp (s : Bool) (r : ℝ) := if s then Real.exp r else Real.exp (-r)

lemma directedExp_pos (s : Bool) (r : ℝ) : 0 < directedExp s r := by
  cases s <;> exact Real.exp_pos _

lemma arcVel_height (s : Bool) (r : ℝ) (c : CrossingCode) :
    arcVel s (codeHeightShift (-r) c) = (directedExp s r)⁻¹ • arcVel s c := by
  cases s <;> simp [arcVel, codeHeightShift, directedExp, Real.exp_neg]

lemma arcVel_coord {γ : ℝ} (L : RigidityLabel γ) (s : Bool) (p : CrossingCoord L.schedule) :
    arcVel s (coordToCode L p) =
      (orientSign p.1.2 * directedExp s p.2) •
        (if s then scheduleYSel L.scale L.schedule p.1.1
         else scheduleESel L.scale L.schedule L.multiplier p.1.1) := by
  cases s
  · exact coordE_eq_smul_scheduleESel p
  · rfl

lemma arcVel_normalized {γ : ℝ} (L : RigidityLabel γ) (s : Bool)
    (q : (Fin L.schedule.period × RadianTorus) × Bool) :
    arcVel s (normCrossingCode L q) =
      if s then normStableVel L.scale L.schedule q
      else normExpandVel L.scale L.schedule L.multiplier q := by
  cases s <;> rfl

/-- When the raw velocity has the selected orientation, the bracket extracts
the precise factor divided out of the moving target velocity. -/
theorem signedSpeed_coord {γ : ℝ} (L : RigidityLabel γ) (s : Bool)
    {p : CrossingCoord L.schedule} {q : (Fin L.schedule.period × RadianTorus) × Bool}
    (hz : p.1.1 = q.1)
    (hbr : L.multiplier * det2 (normExpandVel L.scale L.schedule L.multiplier q)
      (normStableVel L.scale L.schedule q) = 1) :
    let c := signedSpeed s L.multiplier (normExpandVel L.scale L.schedule L.multiplier q)
      (normStableVel L.scale L.schedule q) (arcVel s (coordToCode L p))
    0 < c → p.1 = q ∧ c = directedExp s (p.2 - logNormStableVel L.scale L.schedule q) := by
  intro c
  let u := logNormStableVel L.scale L.schedule q
  let a := orientSign p.1.2 * orientSign q.2 * directedExp s (p.2 - u)
  have hprod : a * (orientSign q.2 * directedExp s u) =
      orientSign p.1.2 * directedExp s p.2 := by
    have hdir : directedExp s (p.2 - u) * directedExp s u = directedExp s p.2 := by
      cases s
      · change Real.exp (-(p.2 - u)) * Real.exp (-u) = Real.exp (-p.2)
        rw [← Real.exp_add, show -(p.2 - u) + -u = -p.2 by ring]
      · exact (Real.exp_add _ _).symm.trans (by rw [sub_add_cancel]; rfl)
    have hsg : orientSign q.2 * orientSign q.2 = 1 := by cases q.2 <;> simp [orientSign]
    calc
      _ = orientSign p.1.2 * (orientSign q.2 * orientSign q.2) *
          (directedExp s (p.2 - u) * directedExp s u) := by unfold a; ring
      _ = _ := by rw [hsg, mul_one, hdir]
  have hvel : arcVel s (coordToCode L p) = a • arcVel s (normCrossingCode L q) := by
    unfold normCrossingCode
    rw [arcVel_coord, arcVel_coord, smul_smul, hz]
    exact congrArg (fun b : ℝ => b • (if s then scheduleYSel L.scale L.schedule q.1
      else scheduleESel L.scale L.schedule L.multiplier q.1)) hprod.symm
  have heq : c = a := by
    unfold c
    rw [hvel, arcVel_normalized, signedSpeed_smul, signedSpeed_self s hbr, mul_one]
  rw [heq]
  have hpos := directedExp_pos s (p.2 - u)
  intro ha
  have ho : p.1.2 = q.2 := by
    dsimp only [a] at ha
    cases hp : p.1.2 <;> cases hq : q.2 <;> simp [orientSign, hp, hq] at ha ⊢ <;> linarith
  refine ⟨Prod.ext hz ho, ?_⟩
  dsimp only [a]
  rw [ho, show orientSign q.2 * orientSign q.2 = 1 by cases q.2 <;> simp [orientSign], one_mul]

lemma exists_date_of_compensated_code {γ : ℝ} (L : RigidityLabel γ)
    {W : CrossingCode} (hL : labelCodeOf W = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ W) (r : ℝ) :
    ∃ m : ℤ, codeShift γ m (codeToFund γ (codeHeightShift r W)) = codeHeightShift r W := by
  obtain ⟨X, _, _, heq, hreg⟩ := crossing_of_isRegCode_label_2b L hL hr
  rw [← heq, codeHeightShift_encode]
  obtain ⟨m, hm⟩ := exists_shiftDate_eq_codeToFund _ (isScheduleRegular_heightShift hreg r)
  refine ⟨-m, ?_⟩
  rw [hm, codeShift_encode, ← shiftDate_add_crossing, neg_add_cancel]
  rfl

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

lemma agree_of_compensated_hit {n : ℕ} {b M δ : ℝ} {s : Bool}
    {q : (Fin L₁.schedule.period × RadianTorus) × Bool}
    (hiso : D.isolated n b M δ q)
    (hbr : L₁.multiplier * det2 (normExpandVel L₁.scale L₁.schedule L₁.multiplier q)
      (normStableVel L₁.scale L₁.schedule q) = 1)
    {Z W : CrossingCode} (hL : labelCodeOf Z =
      (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier))
    (hL' : labelCodeOf W = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ Z) (hr' : IsRegCode γ W)
    (hz : (codeToCoord L₁ Z).1.1 = q.1)
    (hG : compCode γ L₁ (Z, W) ∈ ⋃ j, D.G j)
    (hw : ENNReal.ofReal b ≤ D.α (compCode γ L₁ (Z, W)))
    (hd : dist (codePos W) (codePos (D.Θ n q)) < δ) :
    let c := signedSpeed s L₁.multiplier (normExpandVel L₁.scale L₁.schedule L₁.multiplier q)
      (normStableVel L₁.scale L₁.schedule q) (arcVel s Z)
    0 < c → |Real.log (norm2 (c⁻¹ • arcVel s W))| < M →
      codePos W = codePos (D.Θ n q) := by
  intro c hc hspeed
  have henc := (regular_of_isRegCode_label (L := L₁) hL hr).2.2.1
  have hvel := signedSpeed_coord L₁ s hz hbr
  dsimp only at hvel
  rw [henc] at hvel
  obtain ⟨hor, heq⟩ := hvel hc
  let r := (codeToCoord L₁ Z).2 - logNormStableVel L₁.scale L₁.schedule q
  have hc' : c = directedExp s r := heq
  obtain ⟨j, hj⟩ := mem_iUnion.mp hG
  rw [D.α_eq_w_on_G hj] at hw
  have hq : (compCode γ L₁ (Z, W)).1 = q := hor
  rw [hq] at hw
  have hS := hj.1
  have hW := hj.2
  rw [hq] at hS hW
  have hdate : codeToFund γ (codeHeightShift (-r) W) = D.Θ j q := by
    change codeToFund γ (codeHeightShift
      (-((codeToCoord L₁ Z).2 - logNormStableVel L₁.scale L₁.schedule
        (codeToCoord L₁ Z).1)) W) = _ at hW
    rw [hor] at hW
    exact hW
  obtain ⟨m, hm⟩ := exists_date_of_compensated_code L₂ hL' hr' (-r)
  rw [hdate] at hm
  have h := hiso.2 j ⟨hS,hw⟩ s m
  rw [hm, speedWindow, arcVel_height, ← hc'] at h
  exact h hspeed hd

lemma mem_K_of_mem_K_base (n : ℕ)
    {q : (Fin L₁.schedule.period × RadianTorus) × Bool} (hq : q ∈ D.K_base n) :
    (q, D.Θ n q) ∈ (D.P n).K := by
  obtain ⟨x, hx, rfl⟩ := hq
  rw [D.Θ_eq n x hx]
  exact hx

lemma tendsto_norm_vel_on_K_base (n : ℕ)
    (hnorm : ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1)
    {α : Type*} {l : Filter α} {q : α → (Fin L₁.schedule.period × RadianTorus) × Bool}
    {q₀ : (Fin L₁.schedule.period × RadianTorus) × Bool} (hq₀ : q₀ ∈ D.K_base n)
    (hq : Tendsto q l (𝓝[D.K_base n] q₀)) :
    Tendsto (fun t => normExpandVel L₁.scale L₁.schedule L₁.multiplier (q t)) l
      (𝓝 (normExpandVel L₁.scale L₁.schedule L₁.multiplier q₀)) ∧
    Tendsto (fun t => normStableVel L₁.scale L₁.schedule (q t)) l
      (𝓝 (normStableVel L₁.scale L₁.schedule q₀)) := by
  have ht := (D.Θ_cont n q₀ hq₀).tendsto.comp hq
  have hpair : Tendsto (fun t => (q t, D.Θ n (q t))) l (𝓝[(D.P n).K] (q₀, D.Θ n q₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp hq).1.prodMk_nhds ht,
      (tendsto_nhdsWithin_iff.mp hq).2.mono fun _ h => D.mem_K_of_mem_K_base n h⟩
  have hK := D.mem_K_of_mem_K_base n hq₀
  have he := ((D.P n).E₁_cont _ hK).tendsto.comp hpair
  have hy := ((D.P n).Y₁_cont _ hK).tendsto.comp hpair
  rw [(hnorm _ hK).1] at he
  rw [(hnorm _ hK).2] at hy
  exact ⟨he.congr' ((tendsto_nhdsWithin_iff.mp hpair).2.mono fun _ h => (hnorm _ h).1),
    hy.congr' ((tendsto_nhdsWithin_iff.mp hpair).2.mono fun _ h => (hnorm _ h).2)⟩

lemma source_bracket_on_K_base (n : ℕ)
    (hnorm : ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1)
    {q : (Fin L₁.schedule.period × RadianTorus) × Bool} (hq : q ∈ D.K_base n) :
    L₁.multiplier * det2 (normExpandVel L₁.scale L₁.schedule L₁.multiplier q)
      (normStableVel L₁.scale L₁.schedule q) = 1 := by
  have hK := D.mem_K_of_mem_K_base n hq
  obtain ⟨_, _, _, _, _, _, _, _, hbr, _⟩ := (D.P n).mem_spec _ hK
  rw [det_B_orth, (hnorm _ hK).1, (hnorm _ hK).2] at hbr
  exact hbr

lemma norm2_arcVel_ne_zero (n : ℕ) (s : Bool)
    {q : (Fin L₁.schedule.period × RadianTorus) × Bool} (hq : q ∈ D.K_base n) :
    norm2 (arcVel s (D.Θ n q)) ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hbr, _⟩ :=
    (D.P n).mem_spec _ (D.mem_K_of_mem_K_base n hq)
  have hv : arcVel s (D.Θ n q) ≠ 0 := by
    dsimp only at hbr
    cases s
    · intro he
      change (D.Θ n q).2.2.2.2.2.1 = 0 at he
      simp [he,det2] at hbr
    · intro he
      change (D.Θ n q).2.2.2.2.2.2 = 0 at he
      simp [he,det2] at hbr
  exact (lt_of_lt_of_le (norm_pos_iff.mpr hv) (norm_le_norm2 _)).ne'

/-- Local agreement along any net of transported atoms with convergent positions
and moving velocities. No control of the opposite target velocity is necessary. -/
theorem agree_along_hits {n : ℕ} {b M δ : ℝ} (hδ : 0 < δ) (s : Bool)
    (hnorm : ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1)
    {α : Type*} {l : Filter α} {q : α → (Fin L₁.schedule.period × RadianTorus) × Bool}
    {q₀ : (Fin L₁.schedule.period × RadianTorus) × Bool} (hq₀ : q₀ ∈ D.K_base n)
    (hiso₀ : D.isolated n b M δ q₀)
    (hq : Tendsto q l (𝓝 q₀))
    {Z W : α → CrossingCode}
    (hZ : Tendsto (fun t => arcVel s (Z t)) l (𝓝 (arcVel s (normCrossingCode L₁ q₀))))
    (hW : Tendsto (fun t => arcVel s (W t)) l (𝓝 (arcVel s (D.Θ n q₀))))
    (hp : Tendsto (fun t => codePos (W t)) l (𝓝 (codePos (D.Θ n q₀))))
    (hhits : ∀ᶠ t in l, q t ∈ D.K_base n ∧ D.isolated n b M δ (q t) ∧
      labelCodeOf (Z t) = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf (W t) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ (Z t) ∧ IsRegCode γ (W t) ∧ (codeToCoord L₁ (Z t)).1.1 = (q t).1 ∧
      compCode γ L₁ (Z t, W t) ∈ ⋃ j, D.G j ∧
      ENNReal.ofReal b ≤ D.α (compCode γ L₁ (Z t, W t))) :
    ∀ᶠ t in l, codePos (W t) = codePos (D.Θ n (q t)) := by
  have hq' : Tendsto q l (𝓝[D.K_base n] q₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, hhits.mono fun _ h => h.1⟩
  obtain ⟨he,hy⟩ := D.tendsto_norm_vel_on_K_base n hnorm hq₀ hq'
  let c t := signedSpeed s L₁.multiplier
    (normExpandVel L₁.scale L₁.schedule L₁.multiplier (q t))
    (normStableVel L₁.scale L₁.schedule (q t)) (arcVel s (Z t))
  have hc : Tendsto c l (𝓝 1) := by
    have h := tendsto_signedSpeed s L₁.multiplier he hy hZ
    rw [arcVel_normalized, signedSpeed_self s (D.source_bracket_on_K_base n hnorm hq₀)] at h
    exact h
  have hV : Tendsto (fun t => (c t)⁻¹ • arcVel s (W t)) l (𝓝 (arcVel s (D.Θ n q₀))) := by
    simpa only [inv_one, one_smul] using (hc.inv₀ one_ne_zero).smul hW
  have hcont : Continuous norm2 :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hv := (((hcont.tendsto _).comp hV).log (D.norm2_arcVel_ne_zero n s hq₀)).abs
  have hp' : Continuous codePos := continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hd := hp.dist ((hp'.tendsto _).comp ((D.Θ_cont n _ hq₀).tendsto.comp hq'))
  rw [dist_self] at hd
  filter_upwards [hhits, hc.eventually (lt_mem_nhds zero_lt_one),
    hd.eventually (gt_mem_nhds hδ),
    hv.eventually (gt_mem_nhds (hiso₀.1 s))] with t ht hc' hd' hv'
  obtain ⟨hqK, hi, h1, h2, h3, h4, h5, h6, h7⟩ := ht
  exact D.agree_of_compensated_hit (s := s) hi (D.source_bracket_on_K_base n hnorm hqK)
    h1 h2 h3 h4 h5 h6 h7 hd' hc' hv'

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
