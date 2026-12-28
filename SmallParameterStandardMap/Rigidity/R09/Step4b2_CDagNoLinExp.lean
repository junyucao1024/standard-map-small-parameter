module

public import SmallParameterStandardMap.Rigidity.R09.Step4b1_CurveCAndApproxDeriv
public import SmallParameterStandardMap.Rigidity.R09.Step3b2_ShearNotCoboundary

@[expose] public section

/-!
# Track 5 (`R09`, Stage 4b2): Approximate Continuity of `curveC` & Non-Expandability of `curveCDag`

Combines `Step4b1_CurveCAndApproxDeriv` (`curveC`, `curveCDag`, `curveC_hasApproxDerivAt_ae`)
and `Step3b2_ShearNotCoboundary` (`shearObs_not_coboundary`) via the Borel curve families
`borelPosChart` / `borelVelChart` on `projPiece A d m` to prove:
1. `curveC_hasApproxContAt_zero_ae`: for `scheduleArea`-a.e. regular `z` and every canonical curve
   `C` at `z`, `curveC B C` has a finite approximate derivative (hence approximate continuity) at `0`.
2. `curveCDag_no_approxLinExp_ae`: outside `D_exc_2_R08`, for `scheduleArea`-a.e. `z` and every
   canonical curve `C` at `z`, `curveCDag B C` has no approximate first-order linear expansion at
   Lebesgue-a.e. `t ∈ ℝ`, alongside `HasApproxContAt (curveC B C) 0` and the `scheduleSignedSecant`
   identity.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. Local agreement, Borel `pieceC` / `pieceCDag`, and rescaling laws -/

private lemma hasApproxDerivAt_congr_on_Icc_4b {f g : ℝ → ℝ} {d R : ℝ} (hR : 0 < R)
    (heq : ∀ s ∈ Icc (-R) R, f s = g s) (hf : HasApproxDerivAt f d 0) :
    HasApproxDerivAt g d 0 := fun ε hε => by
  refine (hf ε hε).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨_, hr_lt⟩
  have h0 : f 0 = g 0 := heq 0 ⟨by linarith, by linarith⟩
  congr 3; ext s; simp only [mem_ofPred_eq, sub_zero, zero_sub, zero_add, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rwa [← heq s ⟨by linarith, by linarith⟩, ← h0]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rwa [heq s ⟨by linarith, by linarith⟩, h0]⟩

private lemma hasApproxLinExpAt_congr_ae_on_Icc {f g : ℝ → ℝ} {c₀ c₁ R : ℝ} (hR : 0 < R)
    (hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc (-R) R → f s = g s)
    (hf : HasApproxLinExpAt f c₀ c₁ 0) :
    HasApproxLinExpAt g c₀ c₁ 0 := by
  let g' : ℝ → ℝ := fun s => if s ∈ Icc (-R) R then g s else f s
  have h1 : HasApproxLinExpAt g' c₀ c₁ 0 :=
    HasApproxLinExpAt.congr_ae (g := g')
      (hae.mono fun s hs => by dsimp only [g']; split_ifs with hI; exact hs hI; rfl) hf
  exact HasApproxLinExpAt.congr_on_Icc hR (fun s hs => by dsimp only [g']; simp only [hs, ↓reduceIte]) h1

private lemma hasApproxDerivAt_comp_add_left {f : ℝ → ℝ} {d s : ℝ} (t₀ : ℝ)
    (hf : HasApproxDerivAt f d (t₀ + s)) :
    HasApproxDerivAt (fun u => f (t₀ + u)) d s := fun ε hε => by
  refine (hf ε hε).congr fun r => ?_
  congr 2
  have hpre : { u ∈ Icc (s - r) (s + r) | ε * |u - s| < |f (t₀ + u) - f (t₀ + s) - d * (u - s)| } =
      (fun u => t₀ + u) ⁻¹'
        { v ∈ Icc (t₀ + s - r) (t₀ + s + r) | ε * |v - (t₀ + s)| < |f v - f (t₀ + s) - d * (v - (t₀ + s))| } := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, mem_Icc]
    have hsub : t₀ + u - (t₀ + s) = u - s := by ring
    rw [hsub]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hpre, measure_preimage_add]

private lemma ae_preimage_mul_left {P : ℝ → Prop} {b : ℝ} (hb : b ≠ 0)
    (h : ∀ᵐ t ∂(volume : Measure ℝ), P t) :
    ∀ᵐ s ∂(volume : Measure ℝ), P (b * s) := by
  rw [ae_iff] at h ⊢
  have hpre : { s : ℝ | ¬ P (b * s) } = (fun s => b * s) ⁻¹' { t : ℝ | ¬ P t } := rfl
  rw [hpre, Real.volume_preimage_mul_left hb, h, mul_zero]

private lemma ae_preimage_add_left {P : ℝ → Prop} (t₀ : ℝ)
    (h : ∀ᵐ t ∂(volume : Measure ℝ), P t) :
    ∀ᵐ s ∂(volume : Measure ℝ), P (t₀ + s) := by
  rw [ae_iff] at h ⊢
  have hpre : { s : ℝ | ¬ P (t₀ + s) } = (fun s => t₀ + s) ⁻¹' { t : ℝ | ¬ P t } := rfl
  rw [hpre, measure_preimage_add, h]

private lemma measurable_radianLiftProj_4b2 : Measurable radianLiftProj := by
  have hq : Continuous (QuotientAddGroup.mk : ℝ → RadianCircle) := continuous_quotient_mk'
  exact ((hq.comp continuous_fst).prodMk (hq.comp continuous_snd)).measurable

/-- Borel-measurable expanding coordinate along the canonical curve family on `projPiece A d m`. -/
private def pieceC (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) (m : ℕ)
    (z : Fin d.period × RadianTorus) (s : ℝ) : ℝ :=
  let pos := borelPosChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
    (projChartState (decodeIdx m) A d z, s)
  let vel := borelVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
    (projChartState (decodeIdx m) A d z, s)
  B.det * det2 (frameComp B vel) (scheduleUniqueE A d B.det (z.1, radianLiftProj pos) vel)

private lemma measurable_pieceC (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) (m : ℕ) :
    Measurable (Function.uncurry (pieceC B A d m)) := by
  have hpv := measurable_borelPosVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
  have harg : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
      (projChartState (decodeIdx m) A d p.1, p.2)) :=
    ((measurable_projChartState (decodeIdx m) A d).comp measurable_fst).prodMk measurable_snd
  have hpos : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
      borelPosChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d p.1, p.2)) := hpv.1.comp harg
  have hvel : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
      borelVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d p.1, p.2)) := hpv.2.comp harg
  have hD : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
      frameComp B (borelVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d p.1, p.2))) :=
    (measurable_frameComp_fixed B).comp hvel
  have hz : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ =>
      (p.1.1, radianLiftProj (borelPosChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d p.1, p.2)))) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_radianLiftProj_4b2.comp hpos)
  have hE := measurable_scheduleUniqueE_comp A d B.det hz hvel
  show Measurable (fun p : (Fin d.period × RadianTorus) × ℝ => _)
  unfold pieceC det2
  exact measurable_const.mul ((hD.fst.mul hE.snd).sub (hD.snd.mul hE.fst))

/-- Jointly measurable approximate derivative candidate of `pieceC` along `s`. -/
private def pieceCDag (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) (m : ℕ)
    (z : Fin d.period × RadianTorus) (s : ℝ) : ℝ :=
  approxDerivCand (fun u => pieceC B A d m z (s + u)) 0

private lemma measurable_pieceCDag (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) (m : ℕ) :
    Measurable (Function.uncurry (pieceCDag B A d m)) := by
  let F : ((Fin d.period × RadianTorus) × ℝ) → ℝ → ℝ :=
    fun p u => pieceC B A d m p.1 (p.2 + u)
  have hF : Measurable (Function.uncurry F) := by
    let hmap : ((Fin d.period × RadianTorus) × ℝ) × ℝ → (Fin d.period × RadianTorus) × ℝ :=
      fun q => (q.1.1, q.1.2 + q.2)
    have hm : Measurable hmap :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd)
    have heq : Function.uncurry F = Function.uncurry (pieceC B A d m) ∘ hmap :=
      funext fun ⟨⟨_, _⟩, _⟩ => rfl
    rw [heq]; exact (measurable_pieceC B A d m).comp hm
  have heq2 : Function.uncurry (pieceCDag B A d m) = fun p => approxDerivCand (F p) 0 :=
    funext fun ⟨_, _⟩ => rfl
  rw [heq2]; exact measurable_approxDerivCand hF 0

/-- Exact rescaling relation between `curveC B C` and `pieceC B A d m z` on `projPiece A d m`. -/
private lemma curveC_eq_pieceC_scale {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) {m : ℕ}
    {z : Fin d.period × RadianTorus} (hz_m : z ∈ projPiece A d m)
    {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) :
    ∃ b : ℝ, b ≠ 0 ∧
      ∀ t : ℝ, b * t ∈ Icc (-10 : ℝ) 10 →
        curveC B C t = b⁻¹ ^ 2 * pieceC B A d m z (b * t) := by
  rcases hz_m with ⟨hz_reg, _, hcoord, _, hchart⟩
  obtain ⟨_, hbr_m, hreg_m⟩ := normYE_spec_of_regSet hz_reg hcoord
  have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
    Prod.ext rfl (radianLiftProj_torusCanonLift z.2)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (scheduleChiSel A d z) := by
    rwa [hz_eq]
  have hdet1 : (constOneBFam A).det = 1 := Matrix.det_one
  have hbr_B : (constOneBFam A).det *
      det2 (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) = 1 := by rwa [hdet1]
  obtain ⟨C_m, -⟩ : ∃ _ : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1, True :=
    ⟨mkCanonicalCurve hA one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m, trivial⟩
  let C_mB : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (constOneBFam A).det :=
    { Γ := C_m.Γ, analytic := C_m.analytic, base := C_m.base, vel0 := C_m.vel0,
      transport := C_m.transport, decay := C_m.decay,
      normalization := fun t => by rw [hdet1]; exact C_m.normalization t }
  obtain ⟨b, hb_ne, _, hΓ_eq, hproj_eq⟩ := radianLiftProj_canonicalCurve_eq_scale hA
    one_ne_zero (radianLiftProj_torusCanonLift z.2) hreg_m hbr_m C_m
    hB hz hreg hbr C
  refine ⟨b, hb_ne, fun t hbt => ?_⟩
  have hpv := borelPosVelChart_eq_of_regular ten_pos_4d constOneBFam_ana constOneBFam_det
    hA hreg_l hbr_B C_mB hchart hbt
  have hY : deriv (C.Γ 0) t = b • deriv (C_m.Γ 0) (b * t) := by
    have hfun : C.Γ 0 = fun s => (z_lift - torusCanonLift z.2) + C_m.Γ 0 (b * s) := funext fun s => by
      rw [hΓ_eq s]; abel
    rw [hfun]
    have hd := ((C_m.analytic 0 (b * t) trivial).differentiableAt.hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt (fun s => b * s) b t)).const_add
      (z_lift - torusCanonLift z.2)
    simpa only [Function.comp_def] using hd.deriv
  have hD : curveCompSeq B C 0 t = b⁻¹ • frameComp B (deriv (C_m.Γ 0) (b * t)) := by
    unfold curveCompSeq; rw [hY, frameComp_smul B hb_ne]
  have hE : scheduleUniqueE A d B.det (z.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) =
      b⁻¹ • scheduleUniqueE A d B.det (z.1, radianLiftProj (C_m.Γ 0 (b * t))) (deriv (C_m.Γ 0) (b * t)) := by
    rw [hproj_eq t, hY]; unfold scheduleUniqueE
    set er := scheduleERaw A d (z.1, radianLiftProj (C_m.Γ 0 (b * t)))
    set yv := deriv (C_m.Γ 0) (b * t)
    rw [smul_smul]; apply congrArg (· • er)
    have hdet : det2 er (b • yv) = b * det2 er yv := by unfold det2; simp; ring
    rw [hdet]; field_simp [hb_ne]
  unfold curveC pieceC projChartState
  dsimp only
  rw [hpv.1, hpv.2]
  change B.det * det2 (curveCompSeq B C 0 t)
      (scheduleUniqueE A d B.det (z.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t)) =
    b⁻¹ ^ 2 * (B.det * det2 (frameComp B (deriv (C_m.Γ 0) (b * t)))
      (scheduleUniqueE A d B.det (z.1, radianLiftProj (C_m.Γ 0 (b * t))) (deriv (C_m.Γ 0) (b * t))))
  rw [hD, hE]; unfold det2; simp; ring

private lemma curveCDag_eq_pieceCDag_scale_ae {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) {m : ℕ}
    {z : Fin d.period × RadianTorus} (hz_m : z ∈ projPiece A d m)
    {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    (hae_diff : ∀ᵐ t ∂(volume : Measure ℝ), HasApproxDerivAt (curveC B C) (curveCDag B C t) t) :
    ∃ b : ℝ, b ≠ 0 ∧
      (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (-(5 / |b|)) (5 / |b|) →
        curveCDag B C t = b⁻¹ * pieceCDag B A d m z (b * t)) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc (-5 : ℝ) 5 →
        pieceCDag B A d m z s = b * curveCDag B C (b⁻¹ * s)) := by
  obtain ⟨b, hb_ne, hsc⟩ := curveC_eq_pieceC_scale hA hB hz_m hz hreg hbr C
  have habs_pos : 0 < |b| := abs_pos.mpr hb_ne
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (-(5 / |b|)) (5 / |b|) →
      pieceCDag B A d m z (b * t) = b * curveCDag B C t := by
    refine hae_diff.mono fun t hdt htI => ?_
    have hbt_abs : |b * t| ≤ 5 := by
      rw [abs_mul]
      have ht_abs : |t| ≤ 5 / |b| := abs_le.mpr htI
      exact (mul_le_mul_of_nonneg_left ht_abs habs_pos.le).trans_eq (mul_div_cancel₀ 5 habs_pos.ne')
    have hsh : HasApproxDerivAt (fun v => curveC B C (t + v)) (curveCDag B C t) 0 :=
      HasApproxDerivAt.comp_shift hdt
    have hmul : HasApproxDerivAt (fun v => b ^ 2 * curveC B C (t + v)) (b ^ 2 * curveCDag B C t) 0 :=
      HasApproxDerivAt.const_mul (b ^ 2) hsh
    have hsc' := HasApproxDerivAt.comp_scale b⁻¹ (inv_ne_zero hb_ne) hmul
    have hval : b⁻¹ * (b ^ 2 * curveCDag B C t) = b * curveCDag B C t := by field_simp [hb_ne]
    rw [hval] at hsc'
    have hcongr : HasApproxDerivAt (fun u => pieceC B A d m z (b * t + u)) (b * curveCDag B C t) 0 := by
      refine hasApproxDerivAt_congr_on_Icc_4b (R := 1) zero_lt_one (fun u hu => ?_) hsc'
      have harg : b * (t + b⁻¹ * u) = b * t + u := by field_simp [hb_ne]
      have harg_Icc : b * (t + b⁻¹ * u) ∈ Icc (-10 : ℝ) 10 := by
        rw [harg]
        have hu_abs : |u| ≤ 1 := abs_le.mpr hu
        exact abs_le.mp ((abs_add_le (b * t) u).trans (by linarith))
      rw [hsc (t + b⁻¹ * u) harg_Icc, harg]
      field_simp [hb_ne]
    have hmeas_u : Measurable (fun u : ℝ => pieceC B A d m z (b * t + u)) := by
      have heq : (fun u : ℝ => pieceC B A d m z (b * t + u)) =
          Function.uncurry (pieceC B A d m) ∘ fun u => (z, b * t + u) := rfl
      rw [heq]
      exact (measurable_pieceC B A d m).comp
        (measurable_const.prodMk (measurable_const.add measurable_id))
    exact approxDerivCand_eq_of_hasApproxDerivAt hmeas_u hcongr
  refine ⟨b, hb_ne, h1.mono fun t ht htI => by rw [ht htI]; field_simp [hb_ne], ?_⟩
  have h2 := ae_preimage_mul_left (inv_ne_zero hb_ne) h1
  refine h2.mono fun s hs hsI => ?_
  have hs_in : b⁻¹ * s ∈ Icc (-(5 / |b|)) (5 / |b|) := by
    apply abs_le.mp
    rw [abs_mul, abs_inv]
    have h5 : |s| ≤ 5 := abs_le.mpr hsI
    exact (mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr habs_pos.le)).trans_eq (by rw [div_eq_inv_mul])
  have heq := hs hs_in
  rwa [mul_inv_cancel_left₀ hb_ne] at heq

/-! ### 2. Analyticity of `curveShearStep B C 0` at `0` -/

private lemma analyticAt_curveShearStep_zero {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.det ≠ 0) (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) :
    AnalyticAt ℝ (curveShearStep B C 0) 0 := by
  have hY0_ne : deriv (C.Γ 0) 0 ≠ 0 := by
    rw [C.vel0]; intro h0; rw [h0] at hbr; simp [det2] at hbr
  have hD0 := analyticAt_curveCompSeq hB C hY0_ne
  let C₁ := canonicalCurve_shift_nat (p := z) C 1
  have hM_det : (scheduleLiftDeriv A d z.1.val z_lift).det = 1 := by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hY1_ne : deriv (C₁.Γ 0) 0 ≠ 0 := by
    rw [C₁.vel0]
    have hM1 : scheduleLiftDerivIter A d z.1.val 1 z_lift = scheduleLiftDeriv A d z.1.val z_lift := by
      simp [scheduleLiftDerivIter, scheduleLiftIter]
    rw [hM1]; intro h0
    have hd := det2_matApp (scheduleLiftDeriv A d z.1.val z_lift) E Y
    rw [h0, hM_det, one_mul, show det2 _ 0 = 0 by simp [det2]] at hd
    rw [← hd, mul_zero] at hbr; norm_num at hbr
  have hD1_C1 := analyticAt_curveCompSeq hB C₁ hY1_ne
  have hD1_eq : curveCompSeq B C 1 = curveCompSeq B C₁ 0 := funext fun t => by
    unfold curveCompSeq; congr 2
  have hD1 : AnalyticAt ℝ (curveCompSeq B C 1) 0 := hD1_eq ▸ hD1_C1
  have hD0_1 : AnalyticAt ℝ (fun t => (curveCompSeq B C 0 t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hD0
  have hD0_2 : AnalyticAt ℝ (fun t => (curveCompSeq B C 0 t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hD0
  have hD1_1 : AnalyticAt ℝ (fun t => (curveCompSeq B C 1 t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hD1
  have hD1_2 : AnalyticAt ℝ (fun t => (curveCompSeq B C 1 t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hD1
  have hq : AnalyticAt ℝ (fun t => (C.Γ 0 t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (C.analytic 0 0 trivial)
  have hm : AnalyticAt ℝ (fun t => 2 + A * d.entry ((z.1.val : ℤ) + 0).natAbs * Real.cos (C.Γ 0 t).1) 0 :=
    analyticAt_const.add (analyticAt_const.mul (Real.analyticAt_cos.comp hq))
  have hMD1 : AnalyticAt ℝ (fun t => (matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + 0) (C.Γ 0 t)) (curveCompSeq B C 0 t)).1) 0 := by
    have heq : (fun t => (matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + 0) (C.Γ 0 t)) (curveCompSeq B C 0 t)).1) =
        fun t => (2 + A * d.entry ((z.1.val : ℤ) + 0).natAbs * Real.cos (C.Γ 0 t).1) * (curveCompSeq B C 0 t).1 +
          (-1) * (curveCompSeq B C 0 t).2 := funext fun t => by simp [matApp, scheduleLiftDeriv]
    rw [heq]; exact (hm.mul hD0_1).add (analyticAt_const.mul hD0_2)
  have hMD2 : AnalyticAt ℝ (fun t => (matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + 0) (C.Γ 0 t)) (curveCompSeq B C 0 t)).2) 0 := by
    have heq : (fun t => (matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + 0) (C.Γ 0 t)) (curveCompSeq B C 0 t)).2) =
        fun t => (curveCompSeq B C 0 t).1 := funext fun t => by simp [matApp, scheduleLiftDeriv]
    rw [heq]; exact hD0_1
  have hsh : curveShearStep B C 0 = fun t => B.det * ((curveCompSeq B C 1 t).1 *
      (matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + 0) (C.Γ 0 t)) (curveCompSeq B C 0 t)).2 -
      (curveCompSeq B C 1 t).2 *
      (matApp (scheduleLiftDeriv A d ((z.1.val : ℤ) + 0) (C.Γ 0 t)) (curveCompSeq B C 0 t)).1) :=
    funext fun t => by unfold curveShearStep det2; rfl
  rw [hsh]; exact analyticAt_const.mul ((hD1_1.mul hMD2).sub (hD1_2.mul hMD1))

/-! ### 3. Approximate differentiability / continuity of `curveC` at `0` for a.e. `z` -/

private def goodDiffSet (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    Set (Fin d.period × RadianTorus) :=
  ⋃ m : ℕ, projPiece A d m ∩ { z | ∃ d₀ : ℝ, HasApproxDerivAt (pieceC B A d m z) d₀ 0 }

private lemma measurableSet_goodDiffSet (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    MeasurableSet (goodDiffSet B A d) :=
  MeasurableSet.iUnion fun m => (measurableSet_projPiece A d m).inter
    (measurableSet_exists_hasApproxDerivAt (measurable_pieceC B A d m) 0)

private lemma mem_goodDiffSet_iff {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) :
    z ∈ goodDiffSet B A d ↔ ∃ d₀ : ℝ, HasApproxDerivAt (curveC B C) d₀ 0 := by
  constructor
  · intro hz_in
    rcases mem_iUnion.mp hz_in with ⟨m, hzm, d₀, hd₀⟩
    obtain ⟨b, hb_ne, hsc⟩ := curveC_eq_pieceC_scale hA hB hzm hz hreg hbr C
    have h1 := HasApproxDerivAt.const_mul (b⁻¹ ^ 2) (HasApproxDerivAt.comp_scale b hb_ne hd₀)
    refine ⟨b⁻¹ ^ 2 * (b * d₀), hasApproxDerivAt_congr_on_Icc_4b (R := 10 / |b|) (by positivity)
      (fun t ht => ?_) h1⟩
    have hbt : b * t ∈ Icc (-10 : ℝ) 10 := by
      apply abs_le.mp; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg b)).trans_eq
        (mul_div_cancel₀ 10 (abs_pos.mpr hb_ne).ne')
    exact (hsc t hbt).symm
  · rintro ⟨d₀, hd₀⟩
    have hcov : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
    rw [scheduleRegSet_eq_iUnion_projPiece hA d, mem_iUnion] at hcov
    obtain ⟨m, hzm⟩ := hcov
    obtain ⟨b, hb_ne, hsc⟩ := curveC_eq_pieceC_scale hA hB hzm hz hreg hbr C
    have h1 := HasApproxDerivAt.comp_scale b⁻¹ (inv_ne_zero hb_ne) (HasApproxDerivAt.const_mul (b ^ 2) hd₀)
    refine mem_iUnion.mpr ⟨m, hzm, b⁻¹ * (b ^ 2 * d₀), hasApproxDerivAt_congr_on_Icc_4b ten_pos_4d
      (fun s hs => ?_) h1⟩
    have hbt : b * (b⁻¹ * s) ∈ Icc (-10 : ℝ) 10 := by rwa [mul_inv_cancel_left₀ hb_ne]
    rw [hsc (b⁻¹ * s) hbt, mul_inv_cancel_left₀ hb_ne]; field_simp [hb_ne]

private lemma goodDiffSet_inv_ae {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    ∀ᵐ z ∂scheduleArea d, z ∈ goodDiffSet B A d ↔ scheduleMap A d z ∈ goodDiffSet B A d := by
  have hfull := full_set_transfer_part4 (d := d) (A := A) (B := B) hA hB
    ∅ univ MeasurableSet.empty measure_empty MeasurableSet.univ (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [hfull] with z hz_full
  by_cases hz_reg : z ∈ scheduleRegSet A d
  · obtain ⟨_, _, _, hreg_raw⟩ := hz_reg
    have hsel := scheduleSel_spec_of_regular hreg_raw
    obtain ⟨hbr, hreg, _⟩ := hsel.2.2.2.2.2.2 B.det hB
    set E := scheduleESel A d B.det z
    set Y := scheduleYSel A d z
    set χ := scheduleChiSel A d z
    set z_lift := torusCanonLift z.2
    have hz_proj : radianLiftProj z_lift = z.2 := radianLiftProj_torusCanonLift z.2
    obtain ⟨C, -⟩ : ∃ _ : CanonicalStableCurve A d z.1.val z_lift E Y B.det, True :=
      ⟨mkCanonicalCurve hA hB hz_proj hreg hbr, trivial⟩
    let C₁ : CanonicalStableCurve A d (scheduleMap A d z).1.val
        (scheduleLiftIter A d z.1.val 1 z_lift)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) B.det :=
      canonicalCurve_shift_nat (p := z) C 1
    have hC1_0 : ∀ t, C₁.Γ 0 t = C.Γ 1 t := fun t => by change C.Γ (0 + 1) t = C.Γ 1 t; simp
    have hz1_eq : scheduleMap A d z =
        (⟨(z.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩,
          radianLiftProj (scheduleLiftIter A d z.1.val 1 z_lift)) := by
      have h1 := scheduleMap_iter_lift A d z.1 z_lift 1
      have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz_proj.symm
      simpa [Function.iterate_one, ← hzeq] using h1
    have hproj1 : radianLiftProj (scheduleLiftIter A d z.1.val 1 z_lift) = (scheduleMap A d z).2 :=
      (congrArg Prod.snd hz1_eq).symm
    have hM1_eq : scheduleLiftDerivIter A d z.1.val 1 z_lift =
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z 1 :=
      scheduleLiftDerivIter_eq_cocycleProdGen hz_proj 1
    have hreg1 : IsScheduleRegular A d (scheduleMap A d z)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) χ := by
      rw [hM1_eq]; simpa [Function.iterate_one] using isScheduleRegular_push_nat hreg 1
    have hM1_det : (scheduleLiftDerivIter A d z.1.val 1 z_lift).det = 1 := by
      simp [scheduleLiftDerivIter, scheduleLiftIter, scheduleLiftDeriv, Matrix.det_fin_two]
    have hbr1 : B.det * det2 (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) = 1 := by
      rw [det2_matApp, hM1_det, one_mul, hbr]
    have hae_reg : ∀ᵐ t ∂(volume : Measure ℝ), ∃ E_t χ_t,
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t :=
      (hz_full z_lift E Y χ hz_proj hreg hbr C).mono fun _ h => h.2.2
    have hshift_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        curveC B C₁ t = curveC B C t + curveShearStep B C 0 t :=
      hae_reg.mono fun t ⟨E_t, χ_t, hbr_t, hreg_t⟩ =>
        curveC_shift_one hB C (congrArg Prod.fst hz1_eq) C₁ hC1_0 hbr_t hreg_t
    have hshift_0 : curveC B C₁ 0 = curveC B C 0 + curveShearStep B C 0 0 :=
      curveC_shift_one hB C (congrArg Prod.fst hz1_eq) C₁ hC1_0
        (by rw [C.vel0]; exact hbr) (by rw [C.base, C.vel0, hz_proj]; exact hreg)
    have hsh_ana : AnalyticAt ℝ (curveShearStep B C 0) 0 := analyticAt_curveShearStep_zero hB hbr C
    have hsh_d : HasApproxDerivAt (curveShearStep B C 0) (deriv (curveShearStep B C 0) 0) 0 :=
      HasApproxDerivAt.of_hasDerivAt hsh_ana.differentiableAt.hasDerivAt
    rw [mem_goodDiffSet_iff hA hB hz_proj hreg hbr C,
        mem_goodDiffSet_iff hA hB hproj1 hreg1 hbr1 C₁]
    constructor
    · rintro ⟨d₀, hd₀⟩
      exact ⟨d₀ + deriv (curveShearStep B C 0) 0,
        HasApproxDerivAt.congr_ae_at hshift_0.symm (hshift_ae.mono fun _ h => h.symm)
          (HasApproxDerivAt.add hd₀ hsh_d)⟩
    · rintro ⟨d₁, hd₁⟩
      have hsub := HasApproxDerivAt.add hd₁ (HasApproxDerivAt.const_mul (-1) hsh_d)
      rw [show d₁ + -1 * deriv (curveShearStep B C 0) 0 = d₁ - deriv (curveShearStep B C 0) 0 by ring] at hsub
      exact ⟨d₁ - deriv (curveShearStep B C 0) 0,
        HasApproxDerivAt.congr_ae_at (by linarith only [hshift_0])
          (hshift_ae.mono fun _ h => by linarith only [h]) hsub⟩
  · have hFz_nreg : scheduleMap A d z ∉ scheduleRegSet A d := fun h => by
      have hback := scheduleRegSet_orbitAt h (-1)
      rw [show orbitAt A d (scheduleMap A d z) (-1) = z by
        simp [orbitAt, R08.scheduleInvMap_scheduleMap]] at hback
      exact hz_reg hback
    have hz_nd : z ∉ goodDiffSet B A d := fun h => by
      rcases mem_iUnion.mp h with ⟨_, hzm, _⟩; exact hz_reg hzm.1
    have hFz_nd : scheduleMap A d z ∉ goodDiffSet B A d := fun h => by
      rcases mem_iUnion.mp h with ⟨_, hzm, _⟩; exact hFz_nreg hzm.1
    exact iff_of_false hz_nd hFz_nd

lemma curveC_hasApproxContAt_zero_ae {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    ∀ᵐ z ∂scheduleArea d,
      ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
        radianLiftProj z_lift = z.2 →
        IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
        ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
          HasApproxDerivAt (curveC B C) (curveCDag B C 0) 0 ∧
          HasApproxContAt (curveC B C) 0 := by
  have htr := full_set_transfer_part4 (d := d) (A := A) (B := B) hA hB
    ∅ (goodDiffSet B A d) MeasurableSet.empty measure_empty
    (measurableSet_goodDiffSet B A d) (goodDiffSet_inv_ae hA hB)
  filter_upwards [htr] with z hz_tr z_lift E Y χ hz_proj hreg hbr C
  have htr_C := hz_tr z_lift E Y χ hz_proj hreg hbr C
  have hae_reg := htr_C.mono fun _ h => h.2.2
  have hdiff_ae := curveC_hasApproxDerivAt_ae hA hB hz_proj hreg hbr C hae_reg
  obtain ⟨t, ⟨_, ht_iff, E_t, χ_t, hbr_t, hreg_t⟩, ht_diff, _⟩ := (htr_C.and hdiff_ae).exists
  obtain ⟨C_t, hCt_eq⟩ := canonicalCurve_recenter hA hB hz_proj hreg hbr C t E_t χ_t hreg_t hbr_t
  have hCt_diff : HasApproxDerivAt (curveC B C_t) (curveCDag B C t) 0 := by
    have hsh := HasApproxDerivAt.comp_shift ht_diff
    have heq : curveC B C_t = fun s => curveC B C (t + s) := funext fun s =>
      curveC_recenter C C_t (fun u => hCt_eq 0 u) s
    rwa [heq]
  have hzt_in : (z.1, radianLiftProj (C.Γ 0 t)) ∈ goodDiffSet B A d :=
    (mem_goodDiffSet_iff hA hB rfl hreg_t hbr_t C_t).mpr ⟨curveCDag B C t, hCt_diff⟩
  obtain ⟨d₀, hd₀⟩ := (mem_goodDiffSet_iff hA hB hz_proj hreg hbr C).mp (ht_iff.mp hzt_in)
  have hd_eq : curveCDag B C 0 = d₀ := curveCDag_eq_of_hasApproxDerivAt C hd₀
  rw [hd_eq]
  exact ⟨hd₀, HasApproxDerivAt.hasApproxContAt hd₀⟩

/-! ### 4. Measurable linear-expansion locus `approxLinExpSet` & slope potential `approxLinSlopePot` -/

private def approxLinExpSet (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    Set (Fin d.period × RadianTorus) :=
  ⋃ m : ℕ, projPiece A d m ∩ { z | HasApproxLinearExpAt (pieceCDag B A d m z) 0 }

private lemma measurableSet_approxLinExpSet (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    MeasurableSet (approxLinExpSet B A d) :=
  MeasurableSet.iUnion fun m => (measurableSet_projPiece A d m).inter
    (measurableSet_hasApproxLinearExpAt (measurable_pieceCDag B A d m) 0)

private lemma approxLinExpSet_subset_regSet (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    approxLinExpSet B A d ⊆ scheduleRegSet A d := fun _ hz => by
  rcases mem_iUnion.mp hz with ⟨_, hzm, _⟩; exact hzm.1

private lemma mem_approxLinExpSet_iff {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    (hae_diff : ∀ᵐ t ∂(volume : Measure ℝ), HasApproxDerivAt (curveC B C) (curveCDag B C t) t) :
    z ∈ approxLinExpSet B A d ↔ HasApproxLinearExpAt (curveCDag B C) 0 := by
  constructor
  · intro hz_in
    rcases mem_iUnion.mp hz_in with ⟨m, hzm, c₀, c₁, hc⟩
    obtain ⟨b, hb_ne, hsc_t, _⟩ := curveCDag_eq_pieceCDag_scale_ae hA hB hzm hz hreg hbr C hae_diff
    have h1 : HasApproxLinExpAt (fun t => b⁻¹ * pieceCDag B A d m z (b * t)) (b⁻¹ * c₀) c₁ 0 := by
      have h2 := HasApproxLinExpAt.const_mul b⁻¹ (HasApproxLinExpAt.comp_scale b hb_ne hc)
      rwa [show b⁻¹ * (b * c₁) = c₁ by field_simp [hb_ne]] at h2
    exact ⟨b⁻¹ * c₀, c₁, hasApproxLinExpAt_congr_ae_on_Icc (R := 5 / |b|) (by positivity)
      (hsc_t.mono fun t ht htI => (ht htI).symm) h1⟩
  · rintro ⟨c₀, c₁, hc⟩
    have hcov : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
    rw [scheduleRegSet_eq_iUnion_projPiece hA d, mem_iUnion] at hcov
    obtain ⟨m, hzm⟩ := hcov
    obtain ⟨b, hb_ne, _, hsc_s⟩ := curveCDag_eq_pieceCDag_scale_ae hA hB hzm hz hreg hbr C hae_diff
    have h1 : HasApproxLinExpAt (fun s => b * curveCDag B C (b⁻¹ * s)) (b * c₀) c₁ 0 := by
      have h2 := HasApproxLinExpAt.const_mul b (HasApproxLinExpAt.comp_scale b⁻¹ (inv_ne_zero hb_ne) hc)
      rwa [show b * (b⁻¹ * c₁) = c₁ by field_simp [hb_ne]] at h2
    exact mem_iUnion.mpr ⟨m, hzm, b * c₀, c₁, hasApproxLinExpAt_congr_ae_on_Icc (R := 5) (by norm_num)
      (hsc_s.mono fun s hs hsI => (hs hsI).symm) h1⟩

private def disjProjPiece_4b (A : ℝ) (d : SineSchedule) (m : ℕ) : Set (Fin d.period × RadianTorus) :=
  projPiece A d m \ ⋃ k ∈ Finset.range m, projPiece A d k

private lemma measurableSet_disjProjPiece_4b (A : ℝ) (d : SineSchedule) (m : ℕ) :
    MeasurableSet (disjProjPiece_4b A d m) :=
  (measurableSet_projPiece A d m).diff
    (MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_projPiece A d k)

private def approxLinSlopePot (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ :=
  if hz : ∃ m : ℕ, z ∈ disjProjPiece_4b A d m then
    (1 / 2 : ℝ) * approxLinSlopeCand (pieceCDag B A d (Nat.find hz) z) 0
  else 0

private lemma measurable_approxLinSlopePot (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    Measurable (approxLinSlopePot B A d) := by
  intro U hU
  have hdisj : ∀ {m₁ m₂ : ℕ} {z}, z ∈ disjProjPiece_4b A d m₁ → z ∈ disjProjPiece_4b A d m₂ → m₁ = m₂ := by
    intro m₁ m₂ z h1 h2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (mem_iUnion₂.mpr ⟨m₁, Finset.mem_range.mpr hlt, h1.1⟩)
    · exact h1.2 (mem_iUnion₂.mpr ⟨m₂, Finset.mem_range.mpr hgt, h2.1⟩)
  let piecePot : ℕ → (Fin d.period × RadianTorus) → ℝ := fun m z =>
    (1 / 2 : ℝ) * approxLinSlopeCand (pieceCDag B A d m z) 0
  have hpiece_m : ∀ m, Measurable (piecePot m) := fun m =>
    measurable_const.mul (measurable_approxLinSlopeCand (measurable_pieceCDag B A d m) 0)
  have heq : approxLinSlopePot B A d ⁻¹' U =
      (⋃ m : ℕ, disjProjPiece_4b A d m ∩ piecePot m ⁻¹' U) ∪
      ((⋃ m : ℕ, disjProjPiece_4b A d m)ᶜ ∩ (fun _ : Fin d.period × RadianTorus => (0 : ℝ)) ⁻¹' U) := by
    ext z; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases hz : ∃ m : ℕ, z ∈ disjProjPiece_4b A d m
    · simp only [approxLinSlopePot, hz, ↓reduceDIte]
      have hfind := Nat.find_spec hz
      constructor
      · intro hu; exact Or.inl ⟨Nat.find hz, hfind, hu⟩
      · rintro (⟨m, hm, hu⟩ | ⟨hno, _⟩)
        · rwa [hdisj hfind hm]
        · exact False.elim (hno trivial)
    · simp only [approxLinSlopePot, hz, ↓reduceDIte]
      constructor
      · intro hu; exact Or.inr ⟨not_false, hu⟩
      · rintro (⟨m, hm, _⟩ | ⟨_, hu⟩)
        · exact False.elim (hz ⟨m, hm⟩)
        · exact hu
  rw [heq]
  exact (MeasurableSet.iUnion fun m => (measurableSet_disjProjPiece_4b A d m).inter (hpiece_m m hU)).union
    ((MeasurableSet.iUnion (measurableSet_disjProjPiece_4b A d)).compl.inter (measurable_const hU))

private lemma approxLinSlopePot_eq_half_slope {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    (hae_diff : ∀ᵐ t ∂(volume : Measure ℝ), HasApproxDerivAt (curveC B C) (curveCDag B C t) t)
    {c₀ c₁ : ℝ} (hc : HasApproxLinExpAt (curveCDag B C) c₀ c₁ 0) :
    approxLinSlopePot B A d z = (1 / 2 : ℝ) * c₁ := by
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  have hex_p : ∃ m : ℕ, z ∈ projPiece A d m := by
    rwa [scheduleRegSet_eq_iUnion_projPiece hA d, mem_iUnion] at hz_reg
  let m₀ := Nat.find hex_p
  have hm₀ : z ∈ disjProjPiece_4b A d m₀ := by
    refine ⟨Nat.find_spec hex_p, fun hmem => ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨k, hk, hzk⟩
    exact Nat.find_min hex_p (Finset.mem_range.mp hk) hzk
  have hex_d : ∃ m : ℕ, z ∈ disjProjPiece_4b A d m := ⟨m₀, hm₀⟩
  have hfind_eq : Nat.find hex_d = m₀ := by
    have hsp := Nat.find_spec hex_d; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm₀.2 (mem_iUnion₂.mpr ⟨Nat.find hex_d, Finset.mem_range.mpr hlt, hsp.1⟩)
    · exact hsp.2 (mem_iUnion₂.mpr ⟨m₀, Finset.mem_range.mpr hgt, hm₀.1⟩)
  have hpot : approxLinSlopePot B A d z = (1 / 2 : ℝ) * approxLinSlopeCand (pieceCDag B A d m₀ z) 0 := by
    simp only [approxLinSlopePot, hex_d, ↓reduceDIte, hfind_eq]
  rw [hpot]
  obtain ⟨b, hb_ne, _, hsc_s⟩ := curveCDag_eq_pieceCDag_scale_ae hA hB hm₀.1 hz hreg hbr C hae_diff
  have hlin : HasApproxLinExpAt (pieceCDag B A d m₀ z) (b * c₀) c₁ 0 := by
    have h1 : HasApproxLinExpAt (fun s => b * curveCDag B C (b⁻¹ * s)) (b * c₀) c₁ 0 := by
      have h2 := HasApproxLinExpAt.const_mul b (HasApproxLinExpAt.comp_scale b⁻¹ (inv_ne_zero hb_ne) hc)
      rwa [show b * (b⁻¹ * c₁) = c₁ by field_simp [hb_ne]] at h2
    exact hasApproxLinExpAt_congr_ae_on_Icc (R := 5) (by norm_num)
      (hsc_s.mono fun s hs hsI => (hs hsI).symm) h1
  have hmeas : Measurable (pieceCDag B A d m₀ z) := by
    have heq : pieceCDag B A d m₀ z = Function.uncurry (pieceCDag B A d m₀) ∘ fun s => (z, s) := rfl
    rw [heq]
    exact (measurable_pieceCDag B A d m₀).comp (measurable_const.prodMk measurable_id)
  rw [approxLinSlopeCand_eq_of_hasApproxLinExpAt hmeas hlin]

/-! ### 5. Invariance of `approxLinExpSet` and coboundary identity for `shearObs` -/

private lemma approxLinExpSet_inv_and_coboundary_ae {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    (∀ᵐ z ∂scheduleArea d, z ∈ approxLinExpSet B A d ↔ scheduleMap A d z ∈ approxLinExpSet B A d) ∧
    (∀ᵐ z ∂(scheduleArea d).restrict (approxLinExpSet B A d),
      shearObs B A d z = approxLinSlopePot B A d (scheduleMap A d z) - approxLinSlopePot B A d z) := by
  have hfull := full_set_transfer_part4 (d := d) (A := A) (B := B) hA hB
    ∅ univ MeasurableSet.empty measure_empty MeasurableSet.univ (Eventually.of_forall fun _ => Iff.rfl)
  have hfull_F := (measurePreserving_scheduleMap A d).quasiMeasurePreserving.ae hfull
  have hmain : ∀ᵐ z ∂scheduleArea d,
      (z ∈ approxLinExpSet B A d ↔ scheduleMap A d z ∈ approxLinExpSet B A d) ∧
      (z ∈ approxLinExpSet B A d →
        shearObs B A d z = approxLinSlopePot B A d (scheduleMap A d z) - approxLinSlopePot B A d z) := by
    filter_upwards [hfull, hfull_F] with z hz_full hFz_full
    by_cases hz_reg : z ∈ scheduleRegSet A d
    · obtain ⟨_, _, _, hreg_raw⟩ := hz_reg
      have hsel := scheduleSel_spec_of_regular hreg_raw
      obtain ⟨hbr, hreg, _⟩ := hsel.2.2.2.2.2.2 B.det hB
      set E := scheduleESel A d B.det z
      set Y := scheduleYSel A d z
      set χ := scheduleChiSel A d z
      set z_lift := torusCanonLift z.2
      have hz_proj : radianLiftProj z_lift = z.2 := radianLiftProj_torusCanonLift z.2
      obtain ⟨C, -⟩ : ∃ _ : CanonicalStableCurve A d z.1.val z_lift E Y B.det, True :=
        ⟨mkCanonicalCurve hA hB hz_proj hreg hbr, trivial⟩
      let C₁ : CanonicalStableCurve A d (scheduleMap A d z).1.val
          (scheduleLiftIter A d z.1.val 1 z_lift)
          (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
          (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) B.det :=
        canonicalCurve_shift_nat (p := z) C 1
      have hC1_0 : ∀ t, C₁.Γ 0 t = C.Γ 1 t := fun t => by change C.Γ (0 + 1) t = C.Γ 1 t; simp
      have hz1_eq : scheduleMap A d z =
          (⟨(z.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩,
            radianLiftProj (scheduleLiftIter A d z.1.val 1 z_lift)) := by
        have h1 := scheduleMap_iter_lift A d z.1 z_lift 1
        have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz_proj.symm
        simpa [Function.iterate_one, ← hzeq] using h1
      have hproj1 : radianLiftProj (scheduleLiftIter A d z.1.val 1 z_lift) = (scheduleMap A d z).2 :=
        (congrArg Prod.snd hz1_eq).symm
      have hM1_eq : scheduleLiftDerivIter A d z.1.val 1 z_lift =
          cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z 1 :=
        scheduleLiftDerivIter_eq_cocycleProdGen hz_proj 1
      have hreg1 : IsScheduleRegular A d (scheduleMap A d z)
          (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
          (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) χ := by
        rw [hM1_eq]; simpa [Function.iterate_one] using isScheduleRegular_push_nat hreg 1
      have hM1_det : (scheduleLiftDerivIter A d z.1.val 1 z_lift).det = 1 := by
        simp [scheduleLiftDerivIter, scheduleLiftIter, scheduleLiftDeriv, Matrix.det_fin_two]
      have hbr1 : B.det * det2 (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
          (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) = 1 := by
        rw [det2_matApp, hM1_det, one_mul, hbr]
      have hae_reg := (hz_full z_lift E Y χ hz_proj hreg hbr C).mono fun _ h => h.2.2
      have hae_reg1 := (hFz_full (scheduleLiftIter A d z.1.val 1 z_lift)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) E)
        (matApp (scheduleLiftDerivIter A d z.1.val 1 z_lift) Y) χ hproj1 hreg1 hbr1 C₁).mono fun _ h => h.2.2
      have hdiff_ae := (curveC_hasApproxDerivAt_ae hA hB hz_proj hreg hbr C hae_reg).mono fun _ h => h.1
      have hdiff1_ae := (curveC_hasApproxDerivAt_ae hA hB hproj1 hreg1 hbr1 C₁ hae_reg1).mono fun _ h => h.1
      have hshift_ae : ∀ᵐ t ∂(volume : Measure ℝ),
          curveC B C₁ t = curveC B C t + curveShearStep B C 0 t :=
        hae_reg.mono fun t ⟨E_t, χ_t, hbr_t, hreg_t⟩ =>
          curveC_shift_one hB C (congrArg Prod.fst hz1_eq) C₁ hC1_0 hbr_t hreg_t
      have hsh_ana : AnalyticAt ℝ (curveShearStep B C 0) 0 := analyticAt_curveShearStep_zero hB hbr C
      obtain ⟨r₀, hr₀_pos, hr₀_ana⟩ := Metric.eventually_nhds_iff.mp hsh_ana.eventually_analyticAt
      have hsh_d2 : HasDerivAt (deriv (curveShearStep B C 0)) (iteratedDeriv 2 (curveShearStep B C 0) 0) 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact hsh_ana.deriv.differentiableAt.hasDerivAt
      have hsh_lin : HasApproxLinExpAt (deriv (curveShearStep B C 0))
          (deriv (curveShearStep B C 0) 0) (iteratedDeriv 2 (curveShearStep B C 0) 0) 0 :=
        HasApproxLinExpAt.of_hasDerivAt hsh_d2
      have hdag_shift_ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (-(r₀ / 2)) (r₀ / 2) →
          curveCDag B C₁ t = curveCDag B C t + deriv (curveShearStep B C 0) t := by
        filter_upwards [hdiff_ae, hshift_ae] with t ht_diff ht_sh htI
        have ht_lt : dist t 0 < r₀ := by
          rw [Real.dist_eq, sub_zero]
          exact (abs_le.mpr htI).trans_lt (half_lt_self hr₀_pos)
        have hsh_t : HasApproxDerivAt (curveShearStep B C 0) (deriv (curveShearStep B C 0) t) t :=
          HasApproxDerivAt.of_hasDerivAt (hr₀_ana ht_lt).differentiableAt.hasDerivAt
        have h1 : HasApproxDerivAt (curveC B C₁) (curveCDag B C t + deriv (curveShearStep B C 0) t) t :=
          HasApproxDerivAt.congr_ae_at ht_sh.symm (hshift_ae.mono fun _ h => h.symm)
            (HasApproxDerivAt.add ht_diff hsh_t)
        exact curveCDag_eq_of_hasApproxDerivAt C₁ h1
      have hiff_lin : ∀ c₀ c₁ : ℝ,
          HasApproxLinExpAt (curveCDag B C) c₀ c₁ 0 ↔
          HasApproxLinExpAt (curveCDag B C₁)
            (c₀ + deriv (curveShearStep B C 0) 0)
            (c₁ + iteratedDeriv 2 (curveShearStep B C 0) 0) 0 := fun c₀ c₁ => by
        constructor
        · intro hc
          exact hasApproxLinExpAt_congr_ae_on_Icc (R := r₀ / 2) (half_pos hr₀_pos)
            (hdag_shift_ae.mono fun t ht htI => (ht htI).symm) (HasApproxLinExpAt.add hc hsh_lin)
        · intro hc1
          have hsub := HasApproxLinExpAt.sub hc1 hsh_lin
          have heq0 : c₀ + deriv (curveShearStep B C 0) 0 - deriv (curveShearStep B C 0) 0 = c₀ := by ring
          have heq1 : c₁ + iteratedDeriv 2 (curveShearStep B C 0) 0 - iteratedDeriv 2 (curveShearStep B C 0) 0 = c₁ := by ring
          rw [heq0, heq1] at hsub
          exact hasApproxLinExpAt_congr_ae_on_Icc (R := r₀ / 2) (half_pos hr₀_pos)
            (hdag_shift_ae.mono fun t ht htI => by linarith only [ht htI]) hsub
      have hiff : z ∈ approxLinExpSet B A d ↔ scheduleMap A d z ∈ approxLinExpSet B A d := by
        rw [mem_approxLinExpSet_iff hA hB hz_proj hreg hbr C hdiff_ae,
            mem_approxLinExpSet_iff hA hB hproj1 hreg1 hbr1 C₁ hdiff1_ae]
        constructor
        · rintro ⟨c₀, c₁, hc⟩; exact ⟨_, _, (hiff_lin c₀ c₁).mp hc⟩
        · rintro ⟨d₀, d₁, hd⟩
          refine ⟨d₀ - deriv (curveShearStep B C 0) 0, d₁ - iteratedDeriv 2 (curveShearStep B C 0) 0,
            (hiff_lin _ _).mpr ?_⟩
          rw [sub_add_cancel, sub_add_cancel]; exact hd
      refine ⟨hiff, fun hz_in => ?_⟩
      obtain ⟨c₀, c₁, hc⟩ := (mem_approxLinExpSet_iff hA hB hz_proj hreg hbr C hdiff_ae).mp hz_in
      have hc1 := (hiff_lin c₀ c₁).mp hc
      have hpot0 := approxLinSlopePot_eq_half_slope hA hB hz_proj hreg hbr C hdiff_ae hc
      have hpot1 := approxLinSlopePot_eq_half_slope hA hB hproj1 hreg1 hbr1 C₁ hdiff1_ae hc1
      rw [hpot1, hpot0, shearObs_eq_half_secondDeriv hA hB hz_proj hreg hbr C]; ring
    · have hFz_nreg : scheduleMap A d z ∉ scheduleRegSet A d := fun h => by
        have hback := scheduleRegSet_orbitAt h (-1)
        rw [show orbitAt A d (scheduleMap A d z) (-1) = z by
          simp [orbitAt, R08.scheduleInvMap_scheduleMap]] at hback
        exact hz_reg hback
      have hz_nd : z ∉ approxLinExpSet B A d := fun h => hz_reg (approxLinExpSet_subset_regSet B A d h)
      have hFz_nd : scheduleMap A d z ∉ approxLinExpSet B A d := fun h =>
        hFz_nreg (approxLinExpSet_subset_regSet B A d h)
      exact ⟨iff_of_false hz_nd hFz_nd, fun h => False.elim (hz_nd h)⟩
  refine ⟨hmain.mono fun _ h => h.1, ?_⟩
  rw [ae_restrict_iff' (measurableSet_approxLinExpSet B A d)]
  exact hmain.mono fun _ h => h.2

/-! ### 6. Main Stage 4b2 theorem: `curveC` approx-continuous at `0` & `curveCDag` has no linear exp a.e. -/

theorem curveCDag_no_approxLinExp_ae {γ : ℝ} (hγ : 1 < γ) {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) {A : ℝ} (hA : 0 < A)
    (hnot : A ∉ D_exc_2_R08 γ hγ) {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    ∀ᵐ z ∂scheduleArea d,
      ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ),
        radianLiftProj z_lift = z.2 →
        IsScheduleRegular A d z E Y χ → B.det * det2 E Y = 1 →
        ∀ C : CanonicalStableCurve A d z.1.val z_lift E Y B.det,
          HasApproxContAt (curveC B C) 0 ∧
          ∀ᵐ t ∂(volume : Measure ℝ),
            HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
            ¬ HasApproxLinearExpAt (curveCDag B C) t ∧
            (∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
              B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
              IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
              scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
                det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
                  (B.det)⁻¹ * curveCDag B C t) := by
  obtain ⟨hinv, hcob⟩ := approxLinExpSet_inv_and_coboundary_ae hA hB
  have hnull : scheduleArea d (approxLinExpSet B A d) = 0 := by
    by_contra hne
    exact shearObs_not_coboundary hγ hd hA hnot hB (measurableSet_approxLinExpSet B A d)
      (pos_iff_ne_zero.mpr hne) (approxLinExpSet_subset_regSet B A d) hinv
      ⟨approxLinSlopePot B A d, measurable_approxLinSlopePot B A d, hcob⟩
  have hcont := curveC_hasApproxContAt_zero_ae (d := d) hA hB
  have htrans := full_set_transfer_part4 (d := d) (A := A) (B := B) hA hB
    (approxLinExpSet B A d) univ (measurableSet_approxLinExpSet B A d) hnull
    MeasurableSet.univ (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [hcont, htrans] with z hz_cont hz_tr z_lift E Y χ hz_proj hreg hbr C
  refine ⟨(hz_cont z_lift E Y χ hz_proj hreg hbr C).2, ?_⟩
  have htr_C := hz_tr z_lift E Y χ hz_proj hreg hbr C
  have hae_reg := htr_C.mono fun _ h => h.2.2
  have hdiff_ae := curveC_hasApproxDerivAt_ae hA hB hz_proj hreg hbr C hae_reg
  filter_upwards [htr_C, hdiff_ae] with t ⟨hzt_not, _, E_t, χ_t, hbr_t, hreg_t⟩ ⟨ht_diff, ht_sec⟩
  refine ⟨ht_diff, ?_, ht_sec⟩
  rintro ⟨c₀, c₁, hc⟩
  obtain ⟨C_t, hCt_eq⟩ := canonicalCurve_recenter hA hB hz_proj hreg hbr C t E_t χ_t hreg_t hbr_t
  have hCt_c : ∀ s, curveC B C_t s = curveC B C (t + s) := fun s =>
    curveC_recenter C C_t (fun u => hCt_eq 0 u) s
  have hCt_diff_ae : ∀ᵐ s ∂(volume : Measure ℝ),
      HasApproxDerivAt (curveC B C_t) (curveCDag B C_t s) s ∧
      curveCDag B C_t s = curveCDag B C (t + s) := by
    have hshift := ae_preimage_add_left t (hdiff_ae.mono fun _ h => h.1)
    refine hshift.mono fun s hs => ?_
    have hd_s : HasApproxDerivAt (curveC B C_t) (curveCDag B C (t + s)) s :=
      (funext hCt_c) ▸ hasApproxDerivAt_comp_add_left t hs
    have hdag_eq := curveCDag_eq_of_hasApproxDerivAt C_t hd_s
    exact ⟨hdag_eq ▸ hd_s, hdag_eq⟩
  have hCt_lin : HasApproxLinExpAt (curveCDag B C_t) c₀ c₁ 0 :=
    HasApproxLinExpAt.congr_ae (hCt_diff_ae.mono fun _ h => h.2.symm) (HasApproxLinExpAt.comp_shift hc)
  exact hzt_not ((mem_approxLinExpSet_iff hA hB rfl hreg_t hbr_t C_t
    (hCt_diff_ae.mono fun _ h => h.1)).mpr ⟨c₀, c₁, hCt_lin⟩)

end SmallParameterStandardMap.Rigidity.R09
