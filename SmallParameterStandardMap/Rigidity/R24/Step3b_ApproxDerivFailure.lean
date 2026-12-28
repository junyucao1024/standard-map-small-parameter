module

public import SmallParameterStandardMap.Rigidity.R24.Step2b2_ResponseNotCoboundary
public import SmallParameterStandardMap.Rigidity.R24.Step3a_ApproxDerivMeas
public import SmallParameterStandardMap.Rigidity.R23.Step5_RecurrenceAssembly

@[expose] public section

/-!
# Track 5 (`R24`, Stage 3b): Approximate-Derivative Failure of `scaleVStar` (`R24` Part 3)

Combines:
- `Step2b2_ResponseNotCoboundary` (`scaleResp_not_coboundary`),
- `Step3a_ApproxDerivMeas` (dyadic lower-median measurability & calculus for `HasApproxDerivAt`),
- `R23.Step5_RecurrenceAssembly` (`radianLiftProj_canonicalCurve_eq_scale`, `full_set_transfer_part4`,
  `canonicalCurve_recenter`, `borelPosChart`),

to prove `scaleVStar_no_approxDeriv_ae`: for `scheduleArea`-a.e. `z`, along every canonical stable
curve at `z`, `scaleVStar A d` has no finite first approximate derivative at `0` or at Lebesgue-a.e.
argument `t ∈ ℝ`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R24

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R09

/-! ### 1. Local agreement for `HasApproxDerivAt` & Borel curve families on `projPiece` -/

private lemma hasApproxDerivAt_congr_on_Icc {f g : ℝ → ℝ} {d R : ℝ} (hR : 0 < R)
    (heq : ∀ s ∈ Icc (-R) R, f s = g s) (hf : HasApproxDerivAt f d 0) :
    HasApproxDerivAt g d 0 := fun ε hε => by
  refine (hf ε hε).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨_, hr_lt⟩
  have h0 : f 0 = g 0 := heq 0 ⟨by linarith, by linarith⟩
  congr 3; ext s; simp only [mem_ofPred_eq, sub_zero, zero_sub, zero_add, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hs : f s = g s := heq s ⟨by linarith, by linarith⟩
    exact ⟨⟨h1, h2⟩, by rwa [← hs, ← h0]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hs : f s = g s := heq s ⟨by linarith, by linarith⟩
    exact ⟨⟨h1, h2⟩, by rwa [hs, h0]⟩

private lemma measurable_radianLiftProj : Measurable radianLiftProj := by
  have hq : Continuous (QuotientAddGroup.mk : ℝ → RadianCircle) := continuous_quotient_mk'
  exact ((hq.comp continuous_fst).prodMk (hq.comp continuous_snd)).measurable

/-- Borel-measurable curve family matching canonical curves on `projPiece A d m` over `[-10, 10]`. -/
def pieceCurve (A : ℝ) (d : SineSchedule) (m : ℕ)
    (z : Fin d.period × RadianTorus) (s : ℝ) : Fin d.period × RadianTorus :=
  (z.1, radianLiftProj (borelPosChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
    (projChartState (decodeIdx m) A d z, s)))

private lemma measurable_pieceCurve (A : ℝ) (d : SineSchedule) (m : ℕ) :
    Measurable (Function.uncurry (pieceCurve A d m)) := by
  have hpos := (measurable_borelPosVelChart d 10 constOneBFam_ana constOneBFam_det
    ((decodePiece m).1 + 1)).1
  have harg : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
      (projChartState (decodeIdx m) A d p.1, p.2)) :=
    ((measurable_projChartState (decodeIdx m) A d).comp measurable_fst).prodMk measurable_snd
  exact (measurable_fst.comp measurable_fst).prodMk (measurable_radianLiftProj.comp (hpos.comp harg))

private lemma pieceCurve_eq_of_mem_projPiece {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m)
    (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1)
    {s : ℝ} (hs : s ∈ Icc (-10 : ℝ) 10) :
    pieceCurve A d m z s = (z.1, radianLiftProj (C.Γ 0 s)) := by
  rcases hz with ⟨hz_reg, _, hcoord, _, hchart⟩
  obtain ⟨_, hbr, _⟩ := normYE_spec_of_regSet hz_reg hcoord
  have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
    Prod.ext rfl (radianLiftProj_torusCanonLift z.2)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (scheduleChiSel A d z) := by
    rwa [hz_eq]
  have hdet1 : (constOneBFam A).det = 1 := Matrix.det_one
  have hbr_B : (constOneBFam A).det *
      det2 (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) = 1 := by rwa [hdet1]
  let C_B : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (constOneBFam A).det :=
    { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
      transport := C.transport, decay := C.decay,
      normalization := fun t => by rw [hdet1]; exact C.normalization t }
  have hpos_eq := (borelPosVelChart_eq_of_regular ten_pos_4d constOneBFam_ana constOneBFam_det
    hA hreg_l hbr_B C_B hchart hs).1
  unfold pieceCurve projChartState; rw [hpos_eq]

/-! ### 2. Measurable approximate-differentiability locus `approxDiffSet` & potential `approxDerivPot` -/

/-- Set of regular points where `scaleVStar A d` has a finite first approximate derivative at `0`
along canonical stable curves. -/
def approxDiffSet (A : ℝ) (d : SineSchedule) : Set (Fin d.period × RadianTorus) :=
  ⋃ m : ℕ, projPiece A d m ∩
    ({ z | ∃ d₁ : ℝ, HasApproxDerivAt (fun s => (scaleVStar A d (pieceCurve A d m z s)).1) d₁ 0 } ∩
     { z | ∃ d₂ : ℝ, HasApproxDerivAt (fun s => (scaleVStar A d (pieceCurve A d m z s)).2) d₂ 0 })

lemma measurableSet_approxDiffSet (A : ℝ) (d : SineSchedule) :
    MeasurableSet (approxDiffSet A d) := by
  refine MeasurableSet.iUnion fun m => (measurableSet_projPiece A d m).inter ?_
  have hcomp : Measurable (Function.uncurry fun z s => scaleVStar A d (pieceCurve A d m z s)) :=
    (measurable_scaleVStar A d).comp (measurable_pieceCurve A d m)
  have hcomp1 : Measurable (Function.uncurry fun z s => (scaleVStar A d (pieceCurve A d m z s)).1) :=
    measurable_fst.comp hcomp
  have hcomp2 : Measurable (Function.uncurry fun z s => (scaleVStar A d (pieceCurve A d m z s)).2) :=
    measurable_snd.comp hcomp
  exact (measurableSet_exists_hasApproxDerivAt hcomp1 0).inter
    (measurableSet_exists_hasApproxDerivAt hcomp2 0)

lemma approxDiffSet_subset_regSet (A : ℝ) (d : SineSchedule) :
    approxDiffSet A d ⊆ scheduleRegSet A d := fun _ hz => by
  rcases mem_iUnion.mp hz with ⟨_, hz_m, _⟩; exact hz_m.1

lemma mem_approxDiffSet_iff {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y 1) :
    z ∈ approxDiffSet A d ↔
      ∃ w : ℝ × ℝ,
        HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 0 ∧
        HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 0 := by
  have hbr1 : (1 : ℝ) * det2 E Y = 1 := by rw [one_mul]; exact hbr
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  constructor
  · intro hz_in
    rcases mem_iUnion.mp hz_in with ⟨m, hzm, ⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    obtain ⟨_, hbr_m, hreg_m⟩ := normYE_spec_of_regSet hzm.1 hzm.2.2.1
    let C_m := mkCanonicalCurve hA one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m
    have hCm1 : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_m.Γ 0 s))).1) d₁ 0 :=
      hasApproxDerivAt_congr_on_Icc ten_pos_4d
        (fun s hs => by rw [pieceCurve_eq_of_mem_projPiece hA hzm C_m hs]) hd₁
    have hCm2 : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_m.Γ 0 s))).2) d₂ 0 :=
      hasApproxDerivAt_congr_on_Icc ten_pos_4d
        (fun s hs => by rw [pieceCurve_eq_of_mem_projPiece hA hzm C_m hs]) hd₂
    obtain ⟨b, hb_ne, _, _, hproj_b⟩ := radianLiftProj_canonicalCurve_eq_scale hA
      one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m C_m
      one_ne_zero hz hreg hbr1 C
    refine ⟨(b * d₁, b * d₂), ?_, ?_⟩
    · have hsc := HasApproxDerivAt.comp_scale b hb_ne hCm1
      exact HasApproxDerivAt.congr_ae_at (by simp [hproj_b 0]) (Eventually.of_forall fun s => by simp [hproj_b s]) hsc
    · have hsc := HasApproxDerivAt.comp_scale b hb_ne hCm2
      exact HasApproxDerivAt.congr_ae_at (by simp [hproj_b 0]) (Eventually.of_forall fun s => by simp [hproj_b s]) hsc
  · rintro ⟨w, hw1, hw2⟩
    have hcov := hz_reg
    rw [scheduleRegSet_eq_iUnion_projPiece hA d, mem_iUnion] at hcov
    obtain ⟨m, hzm⟩ := hcov
    obtain ⟨_, hbr_m, hreg_m⟩ := normYE_spec_of_regSet hzm.1 hzm.2.2.1
    let C_m := mkCanonicalCurve hA one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m
    obtain ⟨b, hb_ne, _, _, hproj_b⟩ := radianLiftProj_canonicalCurve_eq_scale hA
      one_ne_zero hz hreg hbr1 C
      one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m C_m
    have hCm1 : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_m.Γ 0 s))).1) (b * w.1) 0 := by
      have hsc := HasApproxDerivAt.comp_scale b hb_ne hw1
      exact HasApproxDerivAt.congr_ae_at (by simp [hproj_b 0]) (Eventually.of_forall fun s => by simp [hproj_b s]) hsc
    have hCm2 : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_m.Γ 0 s))).2) (b * w.2) 0 := by
      have hsc := HasApproxDerivAt.comp_scale b hb_ne hw2
      exact HasApproxDerivAt.congr_ae_at (by simp [hproj_b 0]) (Eventually.of_forall fun s => by simp [hproj_b s]) hsc
    refine mem_iUnion.mpr ⟨m, hzm, ⟨b * w.1, ?_⟩, ⟨b * w.2, ?_⟩⟩
    · exact hasApproxDerivAt_congr_on_Icc ten_pos_4d
        (fun s hs => by rw [pieceCurve_eq_of_mem_projPiece hA hzm C_m hs]) hCm1
    · exact hasApproxDerivAt_congr_on_Icc ten_pos_4d
        (fun s hs => by rw [pieceCurve_eq_of_mem_projPiece hA hzm C_m hs]) hCm2

def disjProjPiece (A : ℝ) (d : SineSchedule) (m : ℕ) : Set (Fin d.period × RadianTorus) :=
  projPiece A d m \ ⋃ k ∈ Finset.range m, projPiece A d k

private lemma measurableSet_disjProjPiece (A : ℝ) (d : SineSchedule) (m : ℕ) :
    MeasurableSet (disjProjPiece A d m) :=
  (measurableSet_projPiece A d m).diff
    (MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_projPiece A d k)

def piecePot (A : ℝ) (d : SineSchedule) (m : ℕ) (z : Fin d.period × RadianTorus) : ℝ :=
  let w : ℝ × ℝ :=
    (approxDerivCand (fun s => (scaleVStar A d (pieceCurve A d m z s)).1) 0,
     approxDerivCand (fun s => (scaleVStar A d (pieceCurve A d m z s)).2) 0)
  det2 (scheduleERaw A d z) w / det2 (scheduleERaw A d z) (normY (decodeIdx m) A d z)

private lemma measurable_piecePot (A : ℝ) (d : SineSchedule) (m : ℕ) :
    Measurable (piecePot A d m) := by
  have hcomp : Measurable (Function.uncurry fun z s => scaleVStar A d (pieceCurve A d m z s)) :=
    (measurable_scaleVStar A d).comp (measurable_pieceCurve A d m)
  have hcomp1 : Measurable (Function.uncurry fun z s => (scaleVStar A d (pieceCurve A d m z s)).1) :=
    measurable_fst.comp hcomp
  have hcomp2 : Measurable (Function.uncurry fun z s => (scaleVStar A d (pieceCurve A d m z s)).2) :=
    measurable_snd.comp hcomp
  have hw1 : Measurable (fun z => approxDerivCand (fun s => (scaleVStar A d (pieceCurve A d m z s)).1) 0) :=
    measurable_approxDerivCand hcomp1 0
  have hw2 : Measurable (fun z => approxDerivCand (fun s => (scaleVStar A d (pieceCurve A d m z s)).2) 0) :=
    measurable_approxDerivCand hcomp2 0
  have hE := measurable_scheduleERaw A d
  have hY := measurable_normY (decodeIdx m) A d
  unfold piecePot det2
  exact ((hE.fst.mul hw2).sub (hE.snd.mul hw1)).div ((hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst))

/-- Borel-measurable coboundary potential `h(z) = det2 E w / det2 E Y` extracted on `approxDiffSet`. -/
def approxDerivPot (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ :=
  if hz : ∃ m : ℕ, z ∈ disjProjPiece A d m then piecePot A d (Nat.find hz) z else 0

lemma measurable_approxDerivPot (A : ℝ) (d : SineSchedule) :
    Measurable (approxDerivPot A d) := by
  intro U hU
  have hdisj : ∀ {m₁ m₂ : ℕ} {z}, z ∈ disjProjPiece A d m₁ → z ∈ disjProjPiece A d m₂ → m₁ = m₂ := by
    intro m₁ m₂ z h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (mem_iUnion₂.mpr ⟨m₁, Finset.mem_range.mpr hlt, h1.1⟩)
    · exact h1.2 (mem_iUnion₂.mpr ⟨m₂, Finset.mem_range.mpr hgt, h2.1⟩)
  have heq : approxDerivPot A d ⁻¹' U =
      (⋃ m : ℕ, disjProjPiece A d m ∩ piecePot A d m ⁻¹' U) ∪
      ((⋃ m : ℕ, disjProjPiece A d m)ᶜ ∩ (fun _ : Fin d.period × RadianTorus => (0 : ℝ)) ⁻¹' U) := by
    ext z; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases hz : ∃ m : ℕ, z ∈ disjProjPiece A d m
    · simp only [approxDerivPot, hz, ↓reduceDIte]
      have hfind := Nat.find_spec hz
      constructor
      · intro hu; exact Or.inl ⟨Nat.find hz, hfind, hu⟩
      · rintro (⟨m, hm, hu⟩ | ⟨hno, _⟩)
        · rwa [hdisj hfind hm]
        · exact False.elim (hno trivial)
    · simp only [approxDerivPot, hz, ↓reduceDIte]
      constructor
      · intro hu; exact Or.inr ⟨not_false, hu⟩
      · rintro (⟨m, hm, _⟩ | ⟨_, hu⟩)
        · exact False.elim (hz ⟨m, hm⟩)
        · exact hu
  rw [heq]
  exact (MeasurableSet.iUnion fun m => (measurableSet_disjProjPiece A d m).inter (measurable_piecePot A d m hU)).union
    ((MeasurableSet.iUnion (measurableSet_disjProjPiece A d)).compl.inter (measurable_const hU))

lemma approxDerivPot_eq_of_hasApproxDerivAt {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y w : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y 1)
    (hw1 : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 0)
    (hw2 : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 0) :
    approxDerivPot A d z = det2 E w / det2 E Y := by
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  have hex_p : ∃ m : ℕ, z ∈ projPiece A d m := by
    rwa [scheduleRegSet_eq_iUnion_projPiece hA d, mem_iUnion] at hz_reg
  let m₀ := Nat.find hex_p
  have hm₀ : z ∈ disjProjPiece A d m₀ := by
    refine ⟨Nat.find_spec hex_p, ?_⟩
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨k, hk, hzk⟩
    exact Nat.find_min hex_p (Finset.mem_range.mp hk) hzk
  have hex_d : ∃ m : ℕ, z ∈ disjProjPiece A d m := ⟨m₀, hm₀⟩
  have hfind_eq : Nat.find hex_d = m₀ := by
    have hsp := Nat.find_spec hex_d
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm₀.2 (mem_iUnion₂.mpr ⟨Nat.find hex_d, Finset.mem_range.mpr hlt, hsp.1⟩)
    · exact hsp.2 (mem_iUnion₂.mpr ⟨m₀, Finset.mem_range.mpr hgt, hm₀.1⟩)
  have hpot : approxDerivPot A d z = piecePot A d m₀ z := by
    simp only [approxDerivPot, hex_d, ↓reduceDIte, hfind_eq]
  rw [hpot]
  have hzm : z ∈ projPiece A d m₀ := hm₀.1
  obtain ⟨_, hbr_m, hreg_m⟩ := normYE_spec_of_regSet hzm.1 hzm.2.2.1
  let C_m := mkCanonicalCurve hA one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m
  have hbr1 : (1 : ℝ) * det2 E Y = 1 := by rw [one_mul]; exact hbr
  obtain ⟨b, hb_ne, hYm_eq, _, hproj_b⟩ := radianLiftProj_canonicalCurve_eq_scale hA
    one_ne_zero hz hreg hbr1 C
    one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m C_m
  have hpiece1 : HasApproxDerivAt (fun s => (scaleVStar A d (pieceCurve A d m₀ z s)).1) (b * w.1) 0 := by
    have hsc : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_m.Γ 0 s))).1) (b * w.1) 0 :=
      HasApproxDerivAt.congr_ae_at
        (by simp [hproj_b 0]) (Eventually.of_forall fun s => by simp [hproj_b s])
        (HasApproxDerivAt.comp_scale b hb_ne hw1)
    exact hasApproxDerivAt_congr_on_Icc ten_pos_4d
      (fun s hs => by rw [pieceCurve_eq_of_mem_projPiece hA hzm C_m hs]) hsc
  have hpiece2 : HasApproxDerivAt (fun s => (scaleVStar A d (pieceCurve A d m₀ z s)).2) (b * w.2) 0 := by
    have hsc : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_m.Γ 0 s))).2) (b * w.2) 0 :=
      HasApproxDerivAt.congr_ae_at
        (by simp [hproj_b 0]) (Eventually.of_forall fun s => by simp [hproj_b s])
        (HasApproxDerivAt.comp_scale b hb_ne hw2)
    exact hasApproxDerivAt_congr_on_Icc ten_pos_4d
      (fun s hs => by rw [pieceCurve_eq_of_mem_projPiece hA hzm C_m hs]) hsc
  have hmeas_s : Measurable (fun s : ℝ => scaleVStar A d (pieceCurve A d m₀ z s)) :=
    (measurable_scaleVStar A d).comp ((measurable_pieceCurve A d m₀).comp (measurable_const.prodMk measurable_id))
  have hc1 := approxDerivCand_eq_of_hasApproxDerivAt
    (show Measurable (fun s => (scaleVStar A d (pieceCurve A d m₀ z s)).1) from measurable_fst.comp hmeas_s) hpiece1
  have hc2 := approxDerivCand_eq_of_hasApproxDerivAt
    (show Measurable (fun s => (scaleVStar A d (pieceCurve A d m₀ z s)).2) from measurable_snd.comp hmeas_s) hpiece2
  unfold piecePot; dsimp only; rw [hc1, hc2, hYm_eq]
  have hsel := scheduleSel_spec_of_regular hreg
  have hE_ne : E ≠ 0 := fun h0 => by rw [h0] at hbr; simp [det2] at hbr
  obtain ⟨a, ha⟩ := exists_smul_of_det2_zero hE_ne hsel.2.2.1
  have ha_ne : a ≠ 0 := fun h0 => by
    have := hsel.2.2.2.1; rw [ha, h0, zero_smul] at this; simp [det2] at this
  rw [ha]
  have hnum : det2 (a • E) (b * w.1, b * w.2) = a * b * det2 E w := by unfold det2; simp; ring
  have hden : det2 (a • E) (b • Y) = a * b * det2 E Y := by unfold det2; simp; ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero ha_ne hb_ne)]

/-! ### 3. One-step curve shift, recurrence differentiation, and coboundary identity -/

private lemma canonicalCurve_shift_one {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y 1) :
    let z₁ := scheduleMap A d z
    let z₁_lift := scheduleLift A d z.1.val z_lift
    let M₀ := scheduleDerivMat A d z
    radianLiftProj z₁_lift = z₁.2 ∧
    IsScheduleRegular A d z₁ (matApp M₀ E) (matApp M₀ Y) χ ∧
    det2 (matApp M₀ E) (matApp M₀ Y) = 1 ∧
    (∃ C₁ : CanonicalStableCurve A d z₁.1.val z₁_lift (matApp M₀ E) (matApp M₀ Y) 1,
      (∀ t : ℝ, C₁.Γ 0 t = C.Γ 1 t) ∧
      (∀ t : ℝ, (z₁.1, radianLiftProj (C₁.Γ 0 t)) = scheduleMap A d (z.1, radianLiftProj (C.Γ 0 t)))) := by
  intro z₁ z₁_lift M₀
  have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
  have hz1_eq : z₁ = (⟨(z.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj z₁_lift) := by
    dsimp only [z₁, z₁_lift]
    have h1 := scheduleMap_iter_lift A d z.1 z_lift 1
    simpa [Function.iterate_one, scheduleLiftIter, ← hzeq] using h1
  have hproj1 : radianLiftProj z₁_lift = z₁.2 := (congrArg Prod.snd hz1_eq).symm
  have hreg1 : IsScheduleRegular A d z₁ (matApp M₀ E) (matApp M₀ Y) χ :=
    isScheduleRegular_scheduleMap hreg
  have hdetM : M₀.det = 1 := by simp [M₀, scheduleDerivMat, Matrix.det_fin_two]
  have hbr1 : det2 (matApp M₀ E) (matApp M₀ Y) = 1 := by rw [det2_matApp, hdetM, one_mul, hbr]
  have hsh_mod : ∀ j : ℤ, scheduleLift A d ((z₁.1.val : ℤ) + j) = scheduleLift A d ((z.1.val : ℤ) + (1 + j)) := by
    intro j; funext u; dsimp only [scheduleLift]
    have hent : d.entry ((z₁.1.val : ℤ) + j).natAbs = d.entry ((z.1.val : ℤ) + (1 + j)).natAbs := by
      rw [hz1_eq, entry_natAbs_emod, entry_natAbs_emod (d := d) (m := (z.1.val : ℤ) + (1 + j))]
      congr 2; cases d with
      | constant => simp [SineSchedule.period]
      | alternating γ => simp [SineSchedule.period]; omega
    rw [hent]
  have hiter_add : ∀ k : ℕ, scheduleLiftIter A d z₁.1.val k z₁_lift = scheduleLiftIter A d z.1.val (k + 1) z_lift := by
    intro k; induction k with
    | zero => simp [scheduleLiftIter, z₁_lift]
    | succ k ih =>
      change scheduleLift A d ((z₁.1.val : ℤ) + (k : ℤ)) (scheduleLiftIter A d z₁.1.val k z₁_lift) =
        scheduleLift A d ((z.1.val : ℤ) + ((k + 1 : ℕ) : ℤ)) (scheduleLiftIter A d z.1.val (k + 1) z_lift)
      rw [ih, hsh_mod (k : ℤ), show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]
  have hM0_eq : M₀ = scheduleLiftDeriv A d z.1.val z_lift := by
    dsimp only [M₀, scheduleDerivMat, scheduleLiftDeriv]
    have hq : cosRad z.2.1 = Real.cos z_lift.1 := by rw [← hz]; rfl
    simp [hq]
  have hder_mul : ∀ k : ℕ, scheduleLiftDerivIter A d z₁.1.val k z₁_lift * M₀ =
      scheduleLiftDerivIter A d z.1.val (k + 1) z_lift := by
    intro k; induction k with
    | zero =>
      simp only [scheduleLiftDerivIter, scheduleLiftIter, Matrix.one_mul, Nat.cast_zero, add_zero, Matrix.mul_one, hM0_eq]
    | succ k ih =>
      change (scheduleLiftDeriv A d ((z₁.1.val : ℤ) + (k : ℤ)) (scheduleLiftIter A d z₁.1.val k z₁_lift) *
          scheduleLiftDerivIter A d z₁.1.val k z₁_lift) * M₀ =
        scheduleLiftDeriv A d ((z.1.val : ℤ) + ((k + 1 : ℕ) : ℤ)) (scheduleLiftIter A d z.1.val (k + 1) z_lift) *
          scheduleLiftDerivIter A d z.1.val (k + 1) z_lift
      rw [Matrix.mul_assoc, ih, hiter_add k]; congr 1
      dsimp only [scheduleLiftDeriv]
      have hent : d.entry ((z₁.1.val : ℤ) + (k : ℤ)).natAbs = d.entry ((z.1.val : ℤ) + ((k + 1 : ℕ) : ℤ)).natAbs := by
        rw [hz1_eq, entry_natAbs_emod, entry_natAbs_emod (d := d) (m := (z.1.val : ℤ) + ((k + 1 : ℕ) : ℤ))]
        congr 2; cases d with
        | constant => simp [SineSchedule.period]
        | alternating γ => simp [SineSchedule.period]; omega
      rw [hent]
  have hvel1 : deriv (C.Γ 1) 0 = matApp M₀ Y := by
    have hd0 : HasDerivAt (C.Γ 0) Y 0 := by
      simpa only [C.vel0] using ((C.analytic 0 0 trivial).differentiableAt).hasDerivAt
    have hd1 : HasDerivAt (fun t => (C.Γ 0 t).1) Y.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
    have hd2 : HasDerivAt (fun t => (C.Γ 0 t).2) Y.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
    have hfun : C.Γ 1 = fun t => scheduleLift A d z.1.val (C.Γ 0 t) := funext fun t => by
      simpa using C.transport 0 t
    have hstep : HasDerivAt (fun t => scheduleLift A d z.1.val (C.Γ 0 t)) (matApp M₀ Y) 0 := by
      have hsin : HasDerivAt (fun t => Real.sin (C.Γ 0 t).1) (Real.cos (C.Γ 0 0).1 * Y.1) 0 :=
        hd1.sin
      have hfst : HasDerivAt (fun t => 2 * (C.Γ 0 t).1 + A * d.entry z.1.val * Real.sin (C.Γ 0 t).1 - (C.Γ 0 t).2)
          ((2 + A * d.entry z.1.val * Real.cos z_lift.1) * Y.1 - Y.2) 0 := by
        have hc := ((hd1.const_mul 2).add (hsin.const_mul (A * d.entry z.1.val))).sub hd2
        rw [C.base] at hc; convert hc using 1; ring
      have hmat : matApp M₀ Y = ((2 + A * d.entry z.1.val * Real.cos z_lift.1) * Y.1 - Y.2, Y.1) := by
        rw [hM0_eq]; simp [scheduleLiftDeriv, matApp]; ring
      rw [hmat]; exact hfst.prodMk hd1
    rw [hfun]; exact hstep.deriv
  refine ⟨hproj1, hreg1, hbr1, ⟨{
    Γ := fun i t => C.Γ (1 + i) t
    analytic := fun i => C.analytic (1 + i)
    base := by rw [add_zero, show (1 : ℤ) = 0 + 1 by omega, C.transport, C.base]; rfl
    vel0 := by rw [add_zero]; exact hvel1
    transport := fun i t => by
      rw [show (1 : ℤ) + (i + 1) = (1 + i) + 1 by omega, C.transport, hsh_mod i]
    decay := fun t => by
      obtain ⟨c, hc, K, hK⟩ := C.decay t
      refine ⟨c, hc, max K 0 * Real.exp (-c), fun k => ?_⟩
      rw [hiter_add k, show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]
      exact (hK (k + 1)).trans ((mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring))
    normalization := fun t => by
      have hcomp := (C.normalization t).comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [← hiter_add k, ← hder_mul k, matApp_mul, show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega]
  }, fun _ => rfl, fun t => ?_⟩⟩
  have h1 := scheduleMap_iter_lift A d z.1 (C.Γ 0 t) 1
  simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h1
  have htr : C.Γ 1 t = scheduleLift A d z.1.val (C.Γ 0 t) := by simpa using C.transport 0 t
  have hfst : z₁.1 = ⟨(z.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ := congrArg Prod.fst hz1_eq
  dsimp only; rw [add_zero, htr, hfst, h1]

private lemma approxDiffSet_inv_and_coboundary_ae {A : ℝ} (hA : 0 < A) (d : SineSchedule) :
    (∀ᵐ z ∂scheduleArea d, z ∈ approxDiffSet A d ↔ scheduleMap A d z ∈ approxDiffSet A d) ∧
    (∀ᵐ z ∂(scheduleArea d).restrict (approxDiffSet A d),
      scaleResp A d z = approxDerivPot A d (scheduleMap A d z) - approxDerivPot A d z) := by
  have hfull := full_set_transfer_part4 (d := d) (A := A) (B := 1) hA (by simp)
    ∅ univ MeasurableSet.empty measure_empty MeasurableSet.univ (Eventually.of_forall fun _ => Iff.rfl)
  have hmain : ∀ᵐ z ∂scheduleArea d,
      (z ∈ approxDiffSet A d ↔ scheduleMap A d z ∈ approxDiffSet A d) ∧
      (z ∈ approxDiffSet A d →
        scaleResp A d z = approxDerivPot A d (scheduleMap A d z) - approxDerivPot A d z) := by
    filter_upwards [hfull] with z hz_full
    by_cases hz_reg : z ∈ scheduleRegSet A d
    · obtain ⟨_, _, _, hreg_raw⟩ := hz_reg
      have hsel := scheduleSel_spec_of_regular hreg_raw
      obtain ⟨hbr1, hreg, _⟩ := hsel.2.2.2.2.2.2 1 one_ne_zero
      set E := scheduleESel A d 1 z
      set Y_raw := scheduleYSel A d z
      set χ := scheduleChiSel A d z
      have hbr : det2 E Y_raw = 1 := by simpa only [one_mul] using hbr1
      set z_lift := torusCanonLift z.2
      have hz_proj : radianLiftProj z_lift = z.2 := radianLiftProj_torusCanonLift z.2
      let C := mkCanonicalCurve hA one_ne_zero hz_proj hreg hbr1
      obtain ⟨hproj1, hreg1, hbr1', ⟨C₁, _, hC1_map⟩⟩ := canonicalCurve_shift_one hz_proj hreg hbr C
      have hae_reg : ∀ᵐ s ∂(volume : Measure ℝ), (z.1, radianLiftProj (C.Γ 0 s)) ∈ scheduleRegSet A d := by
        have htr := hz_full z_lift E Y_raw χ hz_proj hreg (by simpa using hbr1)
          { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
            transport := C.transport, decay := C.decay,
            normalization := fun t => by simpa using C.normalization t }
        refine htr.mono fun s hs => ?_
        obtain ⟨E_s, χ_s, _, hreg_s⟩ := hs.2.2
        exact ⟨E_s, deriv (C.Γ 0) s, χ_s, hreg_s⟩
      -- Coordinate recurrence along `C.Γ 0 s`
      let K : ℝ := A * d.entry z.1.val
      let V : ℝ → ℝ × ℝ := fun s => scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))
      let V₁ : ℝ → ℝ × ℝ := fun s => scaleVStar A d ((scheduleMap A d z).1, radianLiftProj (C₁.Γ 0 s))
      have hrec_at : ∀ s : ℝ, (z.1, radianLiftProj (C.Γ 0 s)) ∈ scheduleRegSet A d →
          V₁ s = ((2 + K * Real.cos (C.Γ 0 s).1) * (V s).1 - (V s).2 + K * Real.sin (C.Γ 0 s).1, (V s).1) := fun s hs => by
        have hV := scaleVStar_recurrence hs
        dsimp only [V₁, V]; rw [hC1_map s, hV]
        have hcos : cosRad (radianLiftProj (C.Γ 0 s)).1 = Real.cos (C.Γ 0 s).1 := rfl
        have hsin : sineRad (radianLiftProj (C.Γ 0 s)).1 = Real.sin (C.Γ 0 s).1 := rfl
        apply Prod.ext
        · simp [scheduleDerivMat, matApp, scaleForcing, hcos, hsin, K]; ring
        · simp [scheduleDerivMat, matApp, scaleForcing]
      have hrec0 := hrec_at 0 (by
        rw [C.base, show (z.1, radianLiftProj z_lift) = z from Prod.ext rfl hz_proj]
        exact ⟨E, Y_raw, χ, hreg⟩)
      have hrec_ae : ∀ᵐ s ∂(volume : Measure ℝ),
          V₁ s = ((2 + K * Real.cos (C.Γ 0 s).1) * (V s).1 - (V s).2 + K * Real.sin (C.Γ 0 s).1, (V s).1) :=
        hae_reg.mono fun s hs => hrec_at s hs
      -- Smooth derivatives of `m(s) = 2 + K cos q(s)` and `b(s) = K sin q(s)` at `0`
      have hd_q : HasDerivAt (fun s => (C.Γ 0 s).1) Y_raw.1 0 := by
        have hd0 : HasDerivAt (C.Γ 0) Y_raw 0 := by
          simpa only [C.vel0] using ((C.analytic 0 0 trivial).differentiableAt).hasDerivAt
        exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
      have hd_m : HasDerivAt (fun s => 2 + K * Real.cos (C.Γ 0 s).1) (-K * Real.sin z_lift.1 * Y_raw.1) 0 := by
        have h1 := (hd_q.cos.const_mul K).const_add 2
        rw [C.base] at h1; convert h1 using 1; ring
      have hd_b : HasDerivAt (fun s => K * Real.sin (C.Γ 0 s).1) (K * Real.cos z_lift.1 * Y_raw.1) 0 := by
        have h1 := hd_q.sin.const_mul K
        rw [C.base] at h1; convert h1 using 1; ring
      have hV0 : V 0 = scaleVStar A d z := by dsimp only [V]; rw [C.base, hz_proj]
      have hcos0 : Real.cos z_lift.1 = cosRad z.2.1 := by rw [← hz_proj]; rfl
      have hsin0 : Real.sin z_lift.1 = sineRad z.2.1 := by rw [← hz_proj]; rfl
      -- Forward differentiation: `z ∈ approxDiffSet → F z ∈ approxDiffSet` + explicit derivative formula
      have hfwd_deriv : ∀ w : ℝ × ℝ,
          HasApproxDerivAt (fun s => (V s).1) w.1 0 → HasApproxDerivAt (fun s => (V s).2) w.2 0 →
          let w₁ := matApp (scheduleDerivMat A d z) w + (scaleAlpha A d z (scaleVStar A d z) * Y_raw.1, 0)
          HasApproxDerivAt (fun s => (V₁ s).1) w₁.1 0 ∧ HasApproxDerivAt (fun s => (V₁ s).2) w₁.2 0 := by
        intro w hw1 hw2
        set w₁ := matApp (scheduleDerivMat A d z) w + (scaleAlpha A d z (scaleVStar A d z) * Y_raw.1, 0)
        have hprod := HasApproxDerivAt.mul_smooth_left hd_m hw1
        have hsub := HasApproxDerivAt.add hprod (HasApproxDerivAt.const_mul (-1) hw2)
        have hrhs1 := HasApproxDerivAt.add hsub (HasApproxDerivAt.of_hasDerivAt hd_b)
        have hval1 : (-K * Real.sin z_lift.1 * Y_raw.1) * (V 0).1 +
            (2 + K * Real.cos (C.Γ 0 0).1) * w.1 + (-1) * w.2 + K * Real.cos z_lift.1 * Y_raw.1 = w₁.1 := by
          rw [C.base, hV0, hcos0, hsin0]
          simp [w₁, scheduleDerivMat, matApp, scaleAlpha, K]; ring
        rw [hval1] at hrhs1
        refine ⟨HasApproxDerivAt.congr_ae_at (by rw [hrec0]; simp [sub_eq_add_neg])
          (hrec_ae.mono fun s hs => by dsimp only; rw [hs]; simp [sub_eq_add_neg]) hrhs1, ?_⟩
        have hval2 : w.1 = w₁.2 := by simp [w₁, scheduleDerivMat, matApp]
        rw [hval2] at hw1
        exact HasApproxDerivAt.congr_ae_at (by rw [hrec0]) (hrec_ae.mono fun s hs => by dsimp only; rw [hs]) hw1
      have hiff : z ∈ approxDiffSet A d ↔ scheduleMap A d z ∈ approxDiffSet A d := by
        rw [mem_approxDiffSet_iff hA hz_proj hreg hbr C, mem_approxDiffSet_iff hA hproj1 hreg1 hbr1' C₁]
        constructor
        · rintro ⟨w, hw1, hw2⟩
          exact ⟨_, (hfwd_deriv w hw1 hw2).1, (hfwd_deriv w hw1 hw2).2⟩
        · rintro ⟨w', hw'1, hw'2⟩
          have hV1_d : HasApproxDerivAt (fun s => (V s).1) w'.2 0 :=
            HasApproxDerivAt.congr_ae_at (by change (V₁ 0).2 = (V 0).1; rw [hrec0])
              (hrec_ae.mono fun s hs => by change (V₁ s).2 = (V s).1; rw [hs]) hw'2
          have hprod := HasApproxDerivAt.mul_smooth_left hd_m hV1_d
          have hsub := HasApproxDerivAt.add hprod (HasApproxDerivAt.const_mul (-1) hw'1)
          have hrhs2 := HasApproxDerivAt.add hsub (HasApproxDerivAt.of_hasDerivAt hd_b)
          refine ⟨(w'.2, _), hV1_d, HasApproxDerivAt.congr_ae_at ?_ ?_ hrhs2⟩
          · have h1 := congrArg Prod.fst hrec0; dsimp only at h1; linarith only [h1]
          · exact hrec_ae.mono fun s hs => by
              have h1 := congrArg Prod.fst hs; dsimp only at h1; linarith only [h1]
      refine ⟨hiff, fun hz_diff => ?_⟩
      obtain ⟨w, hw1, hw2⟩ := (mem_approxDiffSet_iff hA hz_proj hreg hbr C).mp hz_diff
      obtain ⟨hw1_1, hw1_2⟩ := hfwd_deriv w hw1 hw2
      have hpot_z := approxDerivPot_eq_of_hasApproxDerivAt hA hz_proj hreg hbr C hw1 hw2
      have hpot_Fz := approxDerivPot_eq_of_hasApproxDerivAt hA hproj1 hreg1 hbr1' C₁ hw1_1 hw1_2
      rw [hpot_Fz, hpot_z, hbr, hbr1', div_one, div_one]
      have hM0_det : (scheduleDerivMat A d z).det = 1 := by simp [scheduleDerivMat, Matrix.det_fin_two]
      have hlin : det2 (matApp (scheduleDerivMat A d z) E)
          (matApp (scheduleDerivMat A d z) w + (scaleAlpha A d z (scaleVStar A d z) * Y_raw.1, 0)) =
          det2 E w - scaleAlpha A d z (scaleVStar A d z) * (E.1 * Y_raw.1) := by
        have h1 : det2 (matApp (scheduleDerivMat A d z) E)
            (matApp (scheduleDerivMat A d z) w + (scaleAlpha A d z (scaleVStar A d z) * Y_raw.1, 0)) =
            det2 (matApp (scheduleDerivMat A d z) E) (matApp (scheduleDerivMat A d z) w) +
            det2 (matApp (scheduleDerivMat A d z) E) (scaleAlpha A d z (scaleVStar A d z) * Y_raw.1, 0) := by
          unfold det2; simp; ring
        rw [h1, det2_matApp, hM0_det, one_mul]
        have h2 : det2 (matApp (scheduleDerivMat A d z) E) (scaleAlpha A d z (scaleVStar A d z) * Y_raw.1, 0) =
            -(scaleAlpha A d z (scaleVStar A d z) * (E.1 * Y_raw.1)) := by
          unfold det2 matApp scheduleDerivMat; simp; ring
        rw [h2]; ring
      rw [hlin]
      have hz_reg' : z ∈ scheduleRegSet A d := ⟨E, Y_raw, χ, hreg⟩
      have hP_eq : projMatS A d z = projMatAlong E Y_raw := by
        rw [projMatS_eq_sel hz_reg']
        have hE_eq : E = (det2 (scheduleERaw A d z) Y_raw)⁻¹ • scheduleERaw A d z := by
          dsimp only [E, Y_raw, scheduleESel, scheduleUniqueE]; simp
        have h1 := projMatAlong_smul (E := scheduleERaw A d z) (Y := Y_raw)
          (inv_ne_zero hsel.2.2.2.1) one_ne_zero
        rw [one_smul, ← hE_eq] at h1
        exact h1.symm
      unfold scaleResp; simp only [hz_reg', ↓reduceIte, hP_eq]
      have hP01 : projMatAlong E Y_raw 0 1 = E.1 * Y_raw.1 := by
        unfold projMatAlong; rw [hbr, inv_one, one_smul]; rfl
      rw [hP01]; ring
    · have hFz_nreg : scheduleMap A d z ∉ scheduleRegSet A d := fun h => by
        have hback := scheduleRegSet_orbitAt h (-1)
        rw [show orbitAt A d (scheduleMap A d z) (-1) = z by
          simp [orbitAt, R08.scheduleInvMap_scheduleMap]] at hback
        exact hz_reg hback
      have hz_nd : z ∉ approxDiffSet A d := fun h => hz_reg (approxDiffSet_subset_regSet A d h)
      have hFz_nd : scheduleMap A d z ∉ approxDiffSet A d := fun h => hFz_nreg (approxDiffSet_subset_regSet A d h)
      exact ⟨iff_of_false hz_nd hFz_nd, fun h => False.elim (hz_nd h)⟩
  refine ⟨hmain.mono fun _ h => h.1, ?_⟩
  rw [ae_restrict_iff' (measurableSet_approxDiffSet A d)]
  exact hmain.mono fun _ h => h.2

/-! ### 4. Main theorem (`R24` Part 3): no finite approximate derivative at `0` or a.e. `t` -/

theorem scaleVStar_no_approxDeriv_ae {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ} (hA : 0 < A)
    (hnot : A ∉ D_exc_1_R08 γ hγ) :
    ∀ᵐ z ∂scheduleArea d,
      ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
        radianLiftProj z_lift = z.2 →
        IsScheduleRegular A d z E Y χ → det2 E Y = 1 →
        ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y 1,
          (¬ ∃ w : ℝ × ℝ,
            HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 0 ∧
            HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 0) ∧
          ∀ᵐ t ∂(volume : Measure ℝ),
            ¬ ∃ w : ℝ × ℝ,
              HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).1) w.1 t ∧
              HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C.Γ 0 s))).2) w.2 t := by
  obtain ⟨hinv, hcob⟩ := approxDiffSet_inv_and_coboundary_ae hA d
  have hnull : scheduleArea d (approxDiffSet A d) = 0 := by
    by_contra hne
    have hpos : 0 < scheduleArea d (approxDiffSet A d) := pos_iff_ne_zero.mpr hne
    exact scaleResp_not_coboundary hγ hd hA hnot (measurableSet_approxDiffSet A d) hpos
      (approxDiffSet_subset_regSet A d) hinv ⟨approxDerivPot A d, measurable_approxDerivPot A d, hcob⟩
  have hae_not : ∀ᵐ z ∂scheduleArea d, z ∉ approxDiffSet A d := ae_iff.mpr (by simpa using hnull)
  have htrans := full_set_transfer_part4 (d := d) (A := A) (B := 1) hA (by simp)
    (approxDiffSet A d) univ (measurableSet_approxDiffSet A d) hnull MeasurableSet.univ
    (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [hae_not, htrans] with z hz_not hz_tr z_lift E Y χ hz_proj hreg hbr C
  refine ⟨?_, ?_⟩
  · intro hex
    exact hz_not ((mem_approxDiffSet_iff hA hz_proj hreg hbr C).mpr hex)
  · have htr_t := hz_tr z_lift E Y χ hz_proj hreg (by simpa using hbr)
      { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
        transport := C.transport, decay := C.decay,
        normalization := fun t => by simpa using C.normalization t }
    refine htr_t.mono fun t ht => ?_
    rcases ht with ⟨hzt_not, _, E_t, χ_t, hbr_t, hreg_t⟩
    simp only [Matrix.det_one, one_mul] at hbr_t
    obtain ⟨C_t, hCt_eq⟩ := canonicalCurve_recenter hA one_ne_zero hz_proj hreg (by rw [one_mul]; exact hbr)
      C t E_t χ_t hreg_t (by rw [one_mul]; exact hbr_t)
    rintro ⟨w, hw1, hw2⟩
    have hw1' : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_t.Γ 0 s))).1) w.1 0 := by
      have hsh := HasApproxDerivAt.comp_shift hw1
      exact HasApproxDerivAt.congr_ae_at (by simp [hCt_eq 0 0]) (Eventually.of_forall fun s => by simp [hCt_eq 0 s]) hsh
    have hw2' : HasApproxDerivAt (fun s => (scaleVStar A d (z.1, radianLiftProj (C_t.Γ 0 s))).2) w.2 0 := by
      have hsh := HasApproxDerivAt.comp_shift hw2
      exact HasApproxDerivAt.congr_ae_at (by simp [hCt_eq 0 0]) (Eventually.of_forall fun s => by simp [hCt_eq 0 s]) hsh
    exact hzt_not ((mem_approxDiffSet_iff hA rfl hreg_t hbr_t C_t).mpr ⟨w, hw1', hw2'⟩)

end SmallParameterStandardMap.Rigidity.R24
