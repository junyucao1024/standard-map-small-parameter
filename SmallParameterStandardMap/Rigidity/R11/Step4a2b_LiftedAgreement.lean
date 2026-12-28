module

public import SmallParameterStandardMap.Rigidity.R11.Step4a2a_AtomSeparation
public import SmallParameterStandardMap.Rigidity.R10.Step2_AnalyticIdentity

@[expose] public section

/-!
# Measurable lifts of both canonical motions

Time reversal switches the velocity used for the two transverse arcs. The lifted
trajectories use the supplied lift as origin. Only regular times are needed for
the identities with the compensated motion.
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

def turn (s : Bool) (z : ℝ × ℝ) : ℝ × ℝ := if s then z else swap2 z

def turnC (s : Bool) (z : ℂ × ℂ) : ℂ × ℂ := if s then z else z.swap

def arcSheet (s : Bool) {d : SineSchedule} (i : Fin d.period) : Fin d.period :=
  if s then i else revSheet d i

lemma turn_turn (s : Bool) (z : ℝ × ℝ) : turn s (turn s z) = z := by cases s <;> rfl

lemma turnC_toC2 (s : Bool) (z : ℝ × ℝ) : turnC s (toC2 z) = toC2 (turn s z) := by
  cases s <;> rfl

lemma norm_turnC (s : Bool) (z : ℂ × ℂ) : ‖turnC s z‖ = ‖z‖ := by
  cases s
  · exact max_comm _ _
  · rfl

lemma continuous_turn (s : Bool) : Continuous (turn s) := by
  cases s
  · exact continuous_snd.prodMk continuous_fst
  · exact continuous_id

lemma continuous_phaseProj : Continuous radianLiftProj :=
  ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)

def rawMotion (s : Bool) (γ t : ℝ) (c : CrossingCode) : CrossingCode :=
  if s then stableShiftRaw γ t c else unstableShiftRaw γ t c

lemma labelCodeOf_rawMotion (s : Bool) (γ t : ℝ) (c : CrossingCode) :
    labelCodeOf (rawMotion s γ t c) = labelCodeOf c := by
  cases s
  · exact labelCodeOf_unstableShiftRaw γ t c
  · exact labelCodeOf_stableShiftRaw γ t c

variable {γ : ℝ}

/-- The regularity data at a particular lift of a crossing. -/
structure ValidLift (L : RigidityLabel γ) (i : Fin L.schedule.period) (z : ℝ × ℝ)
    (c : CrossingCode) : Prop where
  label : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier)
  sheet : c.2.2.2.1 = i.val
  proj : radianLiftProj z = codePos c
  bracket : L.multiplier * det2 (arcVel false c) (arcVel true c) = 1
  regular : ∃ χ : ℝ, IsScheduleRegular L.scale L.schedule (i, radianLiftProj z)
      (arcVel false c) (arcVel true c) χ

/-- The stable description, before switching the axes back in the unstable case. -/
def directedCurve (s : Bool) (L : RigidityLabel γ) (i : Fin L.schedule.period)
    (z : ℝ × ℝ) (c : CrossingCode) : ℝ → ℝ × ℝ :=
  curve0Raw (scheduleKickSeq L.scale L.schedule (arcSheet (d := L.schedule) s i).val)
    (turn s z) (turn s (arcVel s c))

def liftedMotion (s : Bool) (L : RigidityLabel γ) (i : Fin L.schedule.period)
    (z : ℝ × ℝ) (c : CrossingCode) (t : ℝ) : ℝ × ℝ :=
  turn s (directedCurve s L i z c t)

def liftedVelocity (s : Bool) (L : RigidityLabel γ) (i : Fin L.schedule.period)
    (z : ℝ × ℝ) (c : CrossingCode) (t : ℝ) : ℝ × ℝ :=
  turn s (deriv (directedCurve s L i z c) t)

lemma measurable_liftedMotion {α : Type*} [MeasurableSpace α] (s : Bool)
    (L : RigidityLabel γ) (i : Fin L.schedule.period)
    {z : α → ℝ × ℝ} {c : α → CrossingCode} {t : α → ℝ}
    (hz : Measurable z) (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun x => liftedMotion s L i (z x) (c x) (t x)) := by
  have hpack : Measurable (fun x => (L.scale, turn s (z x), turn s (arcVel s (c x)), t x)) :=
    measurable_const.prodMk (((continuous_turn s).measurable.comp hz).prodMk
      (((continuous_turn s).measurable.comp ((measurable_arcVel s).comp hc)).prodMk ht))
  have hcurve := (measurable_curve0Raw_1d2 L.schedule
    (arcSheet (d := L.schedule) s i)).comp hpack
  exact (continuous_turn s).measurable.comp hcurve

namespace ValidLift

variable {L : RigidityLabel γ} {i : Fin L.schedule.period} {z : ℝ × ℝ} {c : CrossingCode}
    (h : ValidLift L i z c)

include h

lemma reversed_bracket (s : Bool) :
    L.multiplier * det2 (turn s (arcVel (!s) c)) (turn s (arcVel s c)) = 1 := by
  cases s
  · have hdet : det2 (swap2 (arcVel true c)) (swap2 (arcVel false c)) =
        det2 (arcVel false c) (arcVel true c) := by unfold swap2 det2; dsimp only; ring
    exact (congrArg (L.multiplier * ·) hdet).trans h.bracket
  · exact h.bracket

lemma reversed_regular (s : Bool) :
    ∃ χ, IsScheduleRegular L.scale L.schedule
      (arcSheet (d := L.schedule) s i, radianLiftProj (turn s z))
      (turn s (arcVel (!s) c)) (turn s (arcVel s c)) χ := by
  obtain ⟨χ, hreg⟩ := h.regular
  refine ⟨χ, ?_⟩
  cases s
  · have hrev := isScheduleRegular_scheduleRev_iff.mpr hreg
    rw [scheduleRev_eq] at hrev
    simp only [turn, arcSheet, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact hrev
  · simp only [turn, arcSheet, Bool.not_true, ↓reduceIte]
    exact hreg

lemma exists_curve (s : Bool) :
    ∃ C : CanonicalStableCurve L.scale L.schedule (arcSheet (d := L.schedule) s i).val
      (turn s z) (turn s (arcVel (!s) c)) (turn s (arcVel s c)) L.multiplier,
      directedCurve s L i z c = C.Γ 0 := by
  obtain ⟨χ,hreg⟩ := h.reversed_regular s
  exact ⟨mkCanonicalCurve L.scale_pos L.multiplier_ne_zero rfl hreg (h.reversed_bracket s),
    funext (curve0Raw_eq_Γ
      (mkRegularOrbitData L.scale_pos L.multiplier_ne_zero rfl hreg (h.reversed_bracket s)))⟩

lemma directedCurve_analytic (s : Bool) : AnalyticOnNhd ℝ (directedCurve s L i z c) univ := by
  obtain ⟨C,hC⟩ := h.exists_curve s
  rw [hC]
  exact C.analytic 0

lemma liftedMotion_zero (s : Bool) : liftedMotion s L i z c 0 = z := by
  obtain ⟨C,hC⟩ := h.exists_curve s
  rw [liftedMotion, hC, C.base, turn_turn]

lemma liftedVelocity_zero (s : Bool) : liftedVelocity s L i z c 0 = arcVel s c := by
  obtain ⟨C,hC⟩ := h.exists_curve s
  rw [liftedVelocity, hC, C.vel0, turn_turn]

lemma continuous_motion (s : Bool) : Continuous (liftedMotion s L i z c) :=
  (continuous_turn s).comp (continuous_iff_continuousAt.mpr fun t =>
    (h.directedCurve_analytic s t (mem_univ t)).continuousAt)

lemma continuous_velocity (s : Bool) : Continuous (liftedVelocity s L i z c) :=
  (continuous_turn s).comp (continuous_iff_continuousAt.mpr fun t =>
    (h.directedCurve_analytic s t (mem_univ t)).deriv.continuousAt)

lemma tendsto_motion (s : Bool) : Tendsto (liftedMotion s L i z c) (𝓝 0) (𝓝 z) := by
  simpa only [h.liftedMotion_zero] using (h.continuous_motion s).tendsto 0

lemma tendsto_velocity (s : Bool) :
    Tendsto (liftedVelocity s L i z c) (𝓝 0) (𝓝 (arcVel s c)) := by
  simpa only [h.liftedVelocity_zero] using (h.continuous_velocity s).tendsto 0

lemma encode :
    (LabeledCrossing.mk L (i, radianLiftProj z) (arcVel false c) (arcVel true c) h.bracket).encode = c := by
  have h₁ := congrArg Prod.fst h.label.symm
  have h₂ := congrArg (fun l => l.2.1) h.label.symm
  have h₃ := congrArg (fun l => l.2.2) h.label.symm
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ (Prod.ext h.sheet.symm (Prod.ext h.proj rfl))))

end ValidLift

/-- At equal original velocity, the canonical parameter does not change under
switching the lift of the base point. -/
lemma canonical_motion_compare {X : LabeledCrossing γ} {χ : ℝ}
    (hr : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {z : ℝ × ℝ} (hz : radianLiftProj z = X.point.2) (t : ℝ) :
    let f := curve0Raw (scheduleKickSeq X.label.scale X.label.schedule X.point.1.val) z X.Y
    radianLiftProj ((mkCurveB X hr).Γ 0 t) = radianLiftProj (f t) ∧
      deriv ((mkCurveB X hr).Γ 0) t = deriv f t := by
  intro f
  let C := mkCanonicalCurve X.label.scale_pos X.label.multiplier_ne_zero
    (radianLiftProj_torusCanonLift X.point.2) hr X.bracket_one
  let D := mkCanonicalCurve X.label.scale_pos X.label.multiplier_ne_zero hz hr X.bracket_one
  have hf : f = D.Γ 0 := funext (curve0Raw_eq_Γ
    (mkRegularOrbitData X.label.scale_pos X.label.multiplier_ne_zero hz hr X.bracket_one))
  obtain ⟨b, _, hb, he, hp⟩ := radianLiftProj_canonicalCurve_eq_scale X.label.scale_pos
    X.label.multiplier_ne_zero (radianLiftProj_torusCanonLift X.point.2) hr X.bracket_one C
    X.label.multiplier_ne_zero hz hr X.bracket_one D
  have hb1 : b = 1 := by
    have hne : X.Y ≠ 0 := fun h0 => by
      have := X.bracket_one
      simp [h0,det2] at this
    have hzero : (b - 1) • X.Y = 0 := by rw [sub_smul, one_smul, ← hb, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hne)
  subst b
  rw [hf]
  refine ⟨?_, ?_⟩
  · change radianLiftProj (C.Γ 0 t) = _
    simpa only [one_mul] using (hp t).symm
  change deriv (C.Γ 0) t = deriv (D.Γ 0) t
  have hfn : D.Γ 0 = fun x => z + (C.Γ 0 x - torusCanonLift X.point.2) :=
    funext fun x => by simpa only [one_mul] using he x
  rw [hfn, deriv_const_add, deriv_sub_const]

namespace ValidLift

variable {L : RigidityLabel γ} {i : Fin L.schedule.period} {z : ℝ × ℝ} {c : CrossingCode}
    (h : ValidLift L i z c)

include h

lemma rawMotion_fields (s : Bool) (t : ℝ) (ht : IsRegCode γ (rawMotion s γ t c)) :
    (rawMotion s γ t c).2.2.2.1 = i.val ∧
    codePos (rawMotion s γ t c) = radianLiftProj (liftedMotion s L i z c t) ∧
    arcVel s (rawMotion s γ t c) = liftedVelocity s L i z c t := by
  let X : LabeledCrossing γ := ⟨L, (i, radianLiftProj z), arcVel false c, arcVel true c, h.bracket⟩
  have he : X.encode = c := h.encode
  obtain ⟨χ, hr⟩ := h.regular
  have hx : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ := hr
  cases s
  · have hrev : IsScheduleRegular (revCrossing X).label.scale (revCrossing X).label.schedule
        (revCrossing X).point (revCrossing X).E (revCrossing X).Y χ :=
      isScheduleRegular_scheduleRev_iff.mpr hx
    have hspec := canonical_motion_compare hrev (z := swap2 z) rfl t
    obtain ⟨_,_,_,hu⟩ := unstableShiftRaw_eq_of_regular (t := t) hx
      (by rw [he]; exact ht)
    change (unstableShiftRaw γ t c).2.2.2.1 = _ ∧ codePos (unstableShiftRaw γ t c) = _ ∧
      arcVel false (unstableShiftRaw γ t c) = _
    rw [he] at hu
    rw [hu]
    exact ⟨rfl, congrArg Prod.swap hspec.1, congrArg swap2 hspec.2⟩
  · have hspec := canonical_motion_compare hx (z := z) rfl t
    obtain ⟨_,_,_,hs⟩ := stableShiftRaw_eq_of_regular (t := t) hx (by rw [he]; exact ht)
    change (stableShiftRaw γ t c).2.2.2.1 = _ ∧ codePos (stableShiftRaw γ t c) = _ ∧
      arcVel true (stableShiftRaw γ t c) = _
    rw [(congrArg (stableShiftRaw γ t) he.symm).trans hs]
    exact ⟨rfl, hspec.1, hspec.2⟩

lemma rawMotion_point (s : Bool) (t : ℝ) (ht : IsRegCode γ (rawMotion s γ t c)) :
    (codeToCoord L (rawMotion s γ t c)).1.1 =
      (i, radianLiftProj (liftedMotion s L i z c t)) := by
  obtain ⟨hi,hproj,_⟩ := h.rawMotion_fields s t ht
  exact Prod.ext (Fin.ext (hi ▸ Nat.mod_eq_of_lt (by rw [hi]; exact i.isLt))) hproj

end ValidLift

/-!
## A positive-area lifted return patch

Lift the separated patch on one sheet to the source chart. Record the differential,
the position of each representative, and the two transport properties on this chart.
The compact set may subsequently be restricted without repeating the recurrence proof.
-/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Projection from the lift of the selected graph piece. -/
def sheetProj (n : ℕ) (z : ℝ × ℝ) : Fin L₁.schedule.period × RadianTorus :=
  ((D.P n).i₁, radianLiftProj z)

def sheetBase (n : ℕ) (z : ℝ × ℝ) : (Fin L₁.schedule.period × RadianTorus) × Bool :=
  (D.sheetProj n z, (D.P n).o₁)

def sourceCode (n : ℕ) (z : ℝ × ℝ) : CrossingCode :=
  normCrossingCode L₁ (D.sheetBase n z)

def targetCode (n : ℕ) (z : ℝ × ℝ) : CrossingCode :=
  D.Θ n (D.sheetBase n z)

lemma continuous_sheetProj (n : ℕ) : Continuous (D.sheetProj n) :=
  continuous_const.prodMk continuous_phaseProj

lemma continuous_sheetBase (n : ℕ) : Continuous (D.sheetBase n) :=
  (D.continuous_sheetProj n).prodMk continuous_const

lemma measurable_sourceCode (n : ℕ) : Measurable (D.sourceCode n) :=
  (measurable_coordToCode L₁).comp ((D.continuous_sheetBase n).measurable.prodMk
    ((measurable_logNormStableVel L₁.scale L₁.schedule).comp (D.continuous_sheetBase n).measurable))

lemma measurable_targetCode (n : ℕ) : Measurable (D.targetCode n) :=
  (D.Θ_meas n).comp (D.continuous_sheetBase n).measurable

lemma sheetBase_eq (n : ℕ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) : D.sheetBase n ((D.P n).z₁ x) = x.1 := by
  obtain ⟨hi, ho, _, _, hz, _⟩ := (D.P n).mem_spec _ hx
  exact Prod.ext (Prod.ext hi.symm hz) ho.symm

lemma sheet_target_mem (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    (D.sheetBase n z, D.targetCode n z) ∈ (D.P n).K ∧
    (D.P n).z₁ (D.sheetBase n z, D.targetCode n z) = z ∧
    (D.P n).z₂ (D.sheetBase n z, D.targetCode n z) = D.liftPosExt n z := by
  obtain ⟨x, hx, rfl⟩ := hz
  unfold targetCode
  rw [D.sheetBase_eq n hx, D.Θ_eq n x hx, D.liftPosExt_eq n hx]
  exact ⟨hx,rfl,rfl⟩

lemma sheetProj_preimage_point (n : ℕ)
    {y : Fin L₁.schedule.period × RadianTorus} (hy : (y, (D.P n).o₁) ∈ D.S n) :
    ∃ z ∈ D.E_base n, D.sheetProj n z = y := by
  have hK := D.mem_K_of_mem_K_base n hy.1
  exact ⟨_, ⟨_, hK, rfl⟩, congrArg Prod.fst (D.sheetBase_eq n hK)⟩

lemma targetCode_valid (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    ValidLift L₂ (D.P n).i₂ (D.liftPosExt n z) (D.targetCode n z) := by
  obtain ⟨hk,_,h2⟩ := D.sheet_target_mem n hz
  obtain ⟨_, _, hlabel, hi, _, hp, _, _, _, hbr, _, ⟨χ, hreg⟩, _⟩ :=
    (D.P n).mem_spec _ hk
  rw [det_B_orth] at hbr
  rw [← h2]
  refine ⟨hlabel, hi, hp, hbr, χ, ?_⟩
  rw [hp]
  exact hreg

lemma sourceCode_valid (n : ℕ)
    (hnorm : ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1)
    {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    ValidLift L₁ (D.P n).i₁ z (D.sourceCode n z) := by
  obtain ⟨hk,_,_⟩ := D.sheet_target_mem n hz
  obtain ⟨_, _, _, _, _, _, _, _, hbr, _, ⟨χ, hreg⟩, _⟩ := (D.P n).mem_spec _ hk
  have hv := hnorm _ hk
  rw [det_B_orth, hv.1, hv.2] at hbr
  rw [hv.1, hv.2] at hreg
  exact ⟨rfl,rfl,rfl,hbr,χ,hreg⟩

lemma Θ_sheetProj (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ D.E_base n) :
    D.Θ_piece n (D.sheetProj n z) =
      ((D.P n).i₂, radianLiftProj (D.liftPosExt n z)) :=
  Prod.ext rfl (D.targetCode_valid n hz).proj.symm

/-- A raw transport event in one of the two time directions. -/
def Transported (n : ℕ) (b : ℝ) (s : Bool) (z : ℝ × ℝ) (t : ℝ) : Prop :=
  let Z := rawMotion s γ t (D.sourceCode n z)
  let W := rawMotion s γ t (D.targetCode n z)
  IsRegCode γ Z ∧ IsRegCode γ W ∧ compCode γ L₁ (Z,W) ∈ ⋃ j, D.G j ∧
    ENNReal.ofReal b ≤ D.α (compCode γ L₁ (Z,W))

structure LiftPatch (n : ℕ) where
  E : Set (ℝ × ℝ)
  compact : IsCompact E
  volume_pos : 0 < volume E
  sub : E ⊆ D.E_base n
  normalized : ∀ x ∈ (D.P n).K,
    (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1
  b : ℝ
  c : ℝ
  Mφ : ℝ
  M : ℝ
  δ : ℝ
  b_pos : 0 < b
  c_pos : 0 < c
  c_le : c ≤ Mφ
  δ_pos : 0 < δ
  isolated : ∀ z ∈ E, D.isolated n b M δ (D.sheetBase n z)
  bounds : ∀ z ∈ E, D.sheetBase n z ∈ D.S n ∧
    ENNReal.ofReal b ≤ D.w n (D.sheetBase n z) ∧
    ENNReal.ofReal c ≤ C.φ (D.sheetBase n z) ∧ C.φ (D.sheetBase n z) ≤ ENNReal.ofReal Mφ
  differential : ∀ z ∈ E, ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
    HasFDerivAt (D.liftPosExt n) (matToCLM A) z ∧ A.det = L₁.multiplier / L₂.multiplier
  transported : ∀ s : Bool, ∀ z ∈ E, ∀ᵐ t ∂(volume : Measure ℝ), D.Transported n b s z t

theorem exists_liftPatch (hγ : 1 < γ)
    (hnorm : ∀ n : ℕ, ∀ x ∈ (D.P n).K,
      (D.P n).E₁ x = normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1 ∧
      (D.P n).Y₁ x = normStableVel L₁.scale L₁.schedule x.1) :
    ∃ n : ℕ, Nonempty (D.LiftPatch n) := by
  obtain ⟨n,b,c,M,P,hb,hc,hM,hP,hpos,hdata⟩ := D.exists_good_base_patch hγ hnorm
  have hbounds : ∀ y ∈ P, ENNReal.ofReal b ≤ D.w n (y, (D.P n).o₁) ∧
      ENNReal.ofReal c ≤ C.φ (y, (D.P n).o₁) ∧ C.φ (y, (D.P n).o₁) ≤ ENNReal.ofReal M :=
    fun y hy => ⟨(hdata y hy).2.1, (hdata y hy).2.2.1, (hdata y hy).2.2.2.1⟩
  let p := fun k : ℕ × ℕ => fun y => D.isolated n b k.1 (1 / (k.2 + 1 : ℝ)) (y, (D.P n).o₁)
  have hi := D.isolated_on_patch_ae n hb hc hM hP hbounds
  obtain ⟨k,U,hU,hUpos,hUP,hUiso⟩ := positive_patch_of_ae_cover (p := p) hP hpos
    (fun k => (measurable_id.prodMk measurable_const) (D.measurableSet_isolated n b _ _))
    (hi.mono fun y hy => by obtain ⟨a,b,h⟩ := hy; exact ⟨(a,b),h⟩)
  obtain ⟨V, hVU, hV, hVpos⟩ := hU.exists_lt_isCompact hUpos
  let E := D.E_base n ∩ D.sheetProj n ⁻¹' V
  have hE : IsCompact E :=
    (D.isCompact_E_base n).inter_right (hV.isClosed.preimage (D.continuous_sheetProj n))
  have hEsub : E ⊆ D.E_base n := inter_subset_left
  have hPmem : ∀ z ∈ E, D.sheetProj n z ∈ P := fun z hz => hUP (hVU hz.2)
  have hEpos : 0 < volume E := by
    have hsub : V ⊆ D.sheetProj n '' E := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := D.sheetProj_preimage_point n (hdata y (hUP (hVU hy))).1.1
      exact ⟨z,⟨hz,show D.sheetProj n z ∈ V by rwa [hzy]⟩,hzy⟩
    by_contra! h
    exact hVpos.ne' (measure_mono_null hsub
      (scheduleArea_image_lift_zero_of_compact_volume_zero (D.P n).i₁ hE (le_bot_iff.mp h)))
  refine ⟨n, ⟨⟨E, hE, hEpos, hEsub, hnorm n, b, c, M, k.1, 1 / (k.2 + 1 : ℝ),
    hb, hc, hM, by positivity, fun z hz => hUiso _ (hVU hz.2), ?_, ?_, ?_⟩⟩⟩
  · exact fun z hz => ⟨(hdata _ (hPmem z hz)).1.1, hbounds _ (hPmem z hz)⟩
  · intro z hz
    obtain ⟨_,_,_,_,hder,hdet,_⟩ := hdata _ (hPmem z hz)
    have he := (D.sheet_target_mem n (hEsub hz)).2.1
    refine ⟨_, ?_, hdet⟩
    change HasFDerivAt (D.liftPosExt n) _
      ((D.P n).z₁ (D.sheetBase n z, D.targetCode n z)) at hder
    rw [he] at hder
    exact hder
  · intro s z hz
    obtain ⟨hxG,hw,_,_,_,_,hs,hu⟩ := hdata _ (hPmem z hz)
    have hα := D.α_eq_w_on_G hxG
    cases s
    · filter_upwards [hu] with t ht
      exact ⟨ht.1,ht.2.1,ht.2.2.1, hw.trans_eq (ht.2.2.2.trans hα).symm⟩
    · filter_upwards [hs] with t ht
      exact ⟨ht.1,ht.2.1,ht.2.2.1, hw.trans_eq (ht.2.2.2.trans hα).symm⟩

namespace LiftPatch

variable {D} {n : ℕ} (P : D.LiftPatch n)

lemma source_valid {z : ℝ × ℝ} (hz : z ∈ P.E) :
    ValidLift L₁ (D.P n).i₁ z (D.sourceCode n z) :=
  D.sourceCode_valid n P.normalized (P.sub hz)

lemma target_valid {z : ℝ × ℝ} (hz : z ∈ P.E) :
    ValidLift L₂ (D.P n).i₂ (D.liftPosExt n z) (D.targetCode n z) :=
  D.targetCode_valid n (P.sub hz)

lemma returns {T : Set (Fin L₁.schedule.period × RadianTorus)}
    (hT : IsCompact T) (hsub : T ⊆ D.sheetProj n '' P.E) :
    ∀ᵐ y ∂(scheduleArea L₁.schedule).restrict T,
      ∀ N : ℕ, ∃ k m : ℕ, N ≤ k ∧ 0 < k ∧ 0 < m ∧
        (scheduleMap L₁.scale L₁.schedule)^[k] y ∈ T ∧
        D.Θ_piece n ((scheduleMap L₁.scale L₁.schedule)^[k] y) =
          (scheduleMap L₂.scale L₂.schedule)^[m] (D.Θ_piece n y) := by
  refine D.return_matching_on_piece n P.b_pos P.c_pos P.c_le hT ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hsub hy
  exact P.bounds z hz

end LiftPatch

/-- Positive planar volume projects to positive area on the selected sheet.
Different lifts of the same phase are related by countably many translations. -/
lemma sheetProj_area_pos (n : ℕ) {E : Set (ℝ × ℝ)} (hE : IsCompact E) (hpos : 0 < volume E) :
    0 < scheduleArea L₁.schedule (D.sheetProj n '' E) := by
  have heq : D.sheetProj n '' E = {(D.P n).i₁} ×ˢ (radianLiftProj '' E) := by
    ext ⟨i,w⟩
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨(congrArg Prod.fst h).symm,u,hu,congrArg Prod.snd h⟩
    · rintro ⟨hi, u, hu, rfl⟩
      exact ⟨u,hu,Prod.ext (mem_singleton_iff.mp hi).symm rfl⟩
  rw [heq, scheduleArea, Measure.prod_prod, Measure.smul_apply, Measure.count_singleton,
    smul_eq_mul, mul_one]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
  intro hz
  have hcan := (radianArea_eq_zero_iff_volume_lift
    (hE.image continuous_phaseProj).measurableSet).mp hz
  let V := torusCanonLift '' (radianLiftProj '' E)
  let offset := fun k : ℤ × ℤ => (2 * Real.pi * k.1, 2 * Real.pi * k.2)
  have hsub : E ⊆ ⋃ k : ℤ × ℤ, (fun z => z + offset k) ⁻¹' V := by
    intro z hz'
    obtain ⟨a,b,h⟩ := (radianLiftProj_eq_iff _ _).mp
      (radianLiftProj_torusCanonLift (radianLiftProj z))
    refine mem_iUnion.mpr ⟨(a,b), radianLiftProj z, ⟨z,hz',rfl⟩, ?_⟩
    rw [h]
    ext <;> simp [offset] <;> ring
  refine hpos.ne' (measure_mono_null hsub (measure_iUnion_null fun k => ?_))
  rw [measure_preimage_add_right]
  exact hcan

end GraphDecomp

/-!
## Agreement with the graph along the two lifted motions

At a point of the lifted patch, take the filter of regular hits of this patch.
The positions and the moving velocities converge at its center, so the compensated
hit lemma applies. Continuity then gives equality of the chosen lifts. Fubini and
a countable exhaustion provide a common interval on a positive-area set of centers.
-/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

def srcMotion (n : ℕ) (s : Bool) (z : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  liftedMotion s L₁ (D.P n).i₁ z (D.sourceCode n z)

def tgtMotion (n : ℕ) (s : Bool) (z : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  liftedMotion s L₂ (D.P n).i₂ (D.liftPosExt n z) (D.targetCode n z)

lemma measurable_srcMotion (n : ℕ) (s : Bool) :
    Measurable (uncurry (D.srcMotion n s)) :=
  measurable_liftedMotion s L₁ (D.P n).i₁ measurable_fst
    ((D.measurable_sourceCode n).comp measurable_fst) measurable_snd

lemma measurable_tgtMotion (n : ℕ) (s : Bool) :
    Measurable (uncurry (D.tgtMotion n s)) :=
  measurable_liftedMotion s L₂ (D.P n).i₂
    ((D.lipschitzWith_liftPosExt n).continuous.measurable.comp measurable_fst)
    ((D.measurable_targetCode n).comp measurable_fst) measurable_snd

namespace LiftPatch

variable {D} {n : ℕ} (P : D.LiftPatch n)

/-- Regular transported arguments landing back on the patch. -/
def hits (s : Bool) (z : ℝ × ℝ) : Set ℝ :=
  {t | D.srcMotion n s z t ∈ P.E ∧ D.Transported n P.b s z t}

lemma tendsto_source_on_hits (s : Bool) {z : ℝ × ℝ} (hz : z ∈ P.E) :
    Tendsto (fun t => arcVel s (rawMotion s γ t (D.sourceCode n z))) (𝓝[P.hits s z] 0)
      (𝓝 (arcVel s (D.sourceCode n z))) := by
  have hs := P.source_valid hz
  refine (tendsto_nhdsWithin_of_tendsto_nhds (hs.tendsto_velocity s)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (hs.rawMotion_fields s t ht.2.1).2.2.symm

lemma tendsto_target_on_hits (s : Bool) {z : ℝ × ℝ} (hz : z ∈ P.E) :
    Tendsto (fun t => arcVel s (rawMotion s γ t (D.targetCode n z))) (𝓝[P.hits s z] 0)
      (𝓝 (arcVel s (D.targetCode n z))) ∧
    Tendsto (fun t => codePos (rawMotion s γ t (D.targetCode n z))) (𝓝[P.hits s z] 0)
      (𝓝 (codePos (D.targetCode n z))) := by
  have hw := P.target_valid hz
  constructor
  · refine (tendsto_nhdsWithin_of_tendsto_nhds (hw.tendsto_velocity s)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (hw.rawMotion_fields s t ht.2.2.1).2.2.symm
  · have h := (continuous_phaseProj.tendsto _).comp (hw.tendsto_motion s)
    rw [hw.proj] at h
    refine (tendsto_nhdsWithin_of_tendsto_nhds h).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (hw.rawMotion_fields s t ht.2.2.1).2.1.symm

lemma eventually_agree_torus (s : Bool) {z : ℝ × ℝ} (hz : z ∈ P.E) :
    ∀ᶠ t in 𝓝[P.hits s z] 0,
      radianLiftProj (D.tgtMotion n s z t) =
        radianLiftProj (D.liftPosExt n (D.srcMotion n s z t)) := by
  have hs := P.source_valid hz
  have hw := P.target_valid hz
  have hq : Tendsto (fun t => D.sheetBase n (D.srcMotion n s z t))
      (𝓝[P.hits s z] 0) (𝓝 (D.sheetBase n z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((D.continuous_sheetBase n).tendsto _).comp (hs.tendsto_motion s))
  obtain ⟨hW,hp⟩ := P.tendsto_target_on_hits s hz
  have h := D.agree_along_hits P.δ_pos s P.normalized (P.bounds z hz).1.1 (P.isolated z hz)
    hq (P.tendsto_source_on_hits s hz) hW hp
  have hh : ∀ᶠ t in 𝓝[P.hits s z] 0,
      codePos (rawMotion s γ t (D.targetCode n z)) =
        codePos (D.targetCode n (D.srcMotion n s z t)) := by
    apply h
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hit := ht.2
    obtain ⟨h1,h2,h3,h4⟩ := hit
    exact ⟨(P.bounds _ ht.1).1.1, P.isolated _ ht.1,
      (labelCodeOf_rawMotion s γ t _).trans hs.label,
      (labelCodeOf_rawMotion s γ t _).trans hw.label,
      h1, h2, hs.rawMotion_point s t h1, h3, h4⟩
  filter_upwards [hh,eventually_mem_nhdsWithin] with t hte ht
  exact (hw.rawMotion_fields s t ht.2.2.1).2.1.symm.trans
    (hte.trans (P.target_valid ht.1).proj.symm)

lemma eventually_agree_lift (s : Bool) {z : ℝ × ℝ} (hz : z ∈ P.E) :
    ∀ᶠ t in 𝓝[P.hits s z] 0,
      D.tgtMotion n s z t = D.liftPosExt n (D.srcMotion n s z t) := by
  have hs : Tendsto (D.srcMotion n s z) (𝓝 0) (𝓝 z) := (P.source_valid hz).tendsto_motion s
  have hw : Tendsto (D.tgtMotion n s z) (𝓝 0) (𝓝 (D.liftPosExt n z)) :=
    (P.target_valid hz).tendsto_motion s
  have hsub := hw.sub (((D.lipschitzWith_liftPosExt n).continuous.tendsto _).comp hs)
  rw [sub_self] at hsub
  have hn2 : Continuous norm2 :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hsmall := (hn2.tendsto _).comp (hsub.mono_left
    (nhdsWithin_le_nhds (s := P.hits s z)))
  rw [show norm2 (0 : ℝ × ℝ) = 0 by simp [norm2,normSq2]] at hsmall
  filter_upwards [P.eventually_agree_torus s hz,
    hsmall.eventually (gt_mem_nhds Real.two_pi_pos)] with t he hd
  exact radianLiftProj_inj_of_norm2_lt_two_pi he hd

/-- Measurable in the center, although no uniform control on the transported
null sets of arguments is assumed. -/
def Agrees (s : Bool) (r : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure ℝ), |t| < r → D.srcMotion n s z t ∈ P.E →
    D.tgtMotion n s z t = D.liftPosExt n (D.srcMotion n s z t)

lemma agrees_mono {s : Bool} {r R : ℝ} {z : ℝ × ℝ} (h : P.Agrees s R z) (hr : r ≤ R) :
    P.Agrees s r z :=
  h.mono fun _ ht hlt => ht (hlt.trans_le hr)

lemma measurableSet_agrees (s : Bool) (r : ℝ) : MeasurableSet {z | P.Agrees s r z} := by
  let Bad : Set ((ℝ × ℝ) × ℝ) := {p | ¬ (|p.2| < r → D.srcMotion n s p.1 p.2 ∈ P.E →
    D.tgtMotion n s p.1 p.2 = D.liftPosExt n (D.srcMotion n s p.1 p.2))}
  have hm : MeasurableSet Bad := by
    have hs := D.measurable_srcMotion n s
    have hw := D.measurable_tgtMotion n s
    exact ((measurableSet_lt measurable_snd.abs measurable_const).imp
      ((hs P.compact.measurableSet).imp
        (measurableSet_eq_fun hw ((D.lipschitzWith_liftPosExt n).continuous.measurable.comp hs)))).compl
  have h := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hm
  simp only [Agrees, ae_iff]
  exact h (measurableSet_singleton 0)

lemma exists_agreement_radius (s : Bool) {z : ℝ × ℝ} (hz : z ∈ P.E) :
    ∃ r : ℝ, 0 < r ∧ P.Agrees s r z := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (P.eventually_agree_lift s hz))
  refine ⟨r,hr,?_⟩
  filter_upwards [P.transported s z hz] with t ht hlt hmem
  exact he (by simpa [Real.dist_eq] using hlt) ⟨hmem,ht⟩

theorem uniform_agreement :
    ∃ (E : Set (ℝ × ℝ)) (r : ℝ), IsCompact E ∧ 0 < volume E ∧ E ⊆ P.E ∧
      0 < r ∧ ∀ s : Bool, ∀ z ∈ E, P.Agrees s r z := by
  let rad := fun k : ℕ => 1 / ((k : ℝ) + 1)
  let p := fun k : ℕ => fun z => P.Agrees true (rad k) z ∧ P.Agrees false (rad k) z
  have hcov : ∀ᵐ z ∂volume.restrict P.E, ∃ k, p k z := by
    filter_upwards [ae_restrict_mem P.compact.measurableSet] with z hz
    obtain ⟨r,hr,hs⟩ := P.exists_agreement_radius true hz
    obtain ⟨r',hr',hu⟩ := P.exists_agreement_radius false hz
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min hr hr')
    exact ⟨k, P.agrees_mono hs (le_of_lt (lt_min_iff.mp hk).1),
      P.agrees_mono hu (le_of_lt (lt_min_iff.mp hk).2)⟩
  obtain ⟨k,U,hU,hpos,hsub,hagr⟩ := positive_patch_of_ae_cover P.compact.measurableSet P.volume_pos
    (p := p) (fun k => (P.measurableSet_agrees true _).inter (P.measurableSet_agrees false _)) hcov
  obtain ⟨E,hEU,hE,hEpos⟩ := hU.exists_lt_isCompact hpos
  refine ⟨E,rad k,hE,hEpos,hEU.trans hsub,by unfold rad; positivity, fun s z hz => ?_⟩
  cases s
  · exact (hagr z (hEU hz)).2
  · exact (hagr z (hEU hz)).1

end LiftPatch
end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
