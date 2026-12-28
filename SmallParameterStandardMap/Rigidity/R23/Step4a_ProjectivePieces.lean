module

public import SmallParameterStandardMap.Rigidity.R23.Core
public import SmallParameterStandardMap.Rigidity.R23.Step3_AsymptoticFullSet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 4a, `≤ 600` lines): Projective pieces & jet/parameter comparison. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.TwoPeak.R18

/-! ### 4A. Projective reparametrization `ψ_b(w) = w / (1 - b w)` -/

noncomputable def projParam (b : ℝ) (w : ℂ) : ℂ := w / (1 - (b : ℂ) * w)
noncomputable def projParamR (b u : ℝ) : ℝ := u / (1 - b * u)

lemma projParam_ofReal (b u : ℝ) : projParam b (u : ℂ) = (projParamR b u : ℂ) := by
  dsimp [projParam, projParamR]; push_cast; rfl

lemma projParam_comp {b h : ℝ} {w : ℂ} (hbw : 1 - (b : ℂ) * w ≠ 0) :
    projParam h (projParam b w) = projParam (b + h) w := by
  dsimp [projParam]; push_cast
  rw [mul_div_assoc', one_sub_div hbw, div_div_div_cancel_right₀ hbw]
  congr 1; ring

lemma projParamR_left_inv {b u : ℝ} (hbu : 1 - b * u ≠ 0) :
    projParamR (-b) (projParamR b u) = u := by
  have hc := projParam_comp (b := b) (h := -b) (w := (u : ℂ)) (by exact_mod_cast hbu)
  rw [add_neg_cancel, projParam_ofReal, projParam_ofReal] at hc
  have h0 : projParam 0 (u : ℂ) = (u : ℂ) := by simp [projParam]
  rw [h0] at hc; exact Complex.ofReal_injective hc

lemma projParam_disk_bounds {b : ℝ} {w : ℂ} (hbw : |b| * ‖w‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 - (b : ℂ) * w‖ ∧ 1 - (b : ℂ) * w ≠ 0 ∧
    ‖projParam b w‖ ≤ 2 * ‖w‖ ∧
    ‖projParam b w - w‖ ≤ 2 * |b| * ‖w‖ ^ 2 ∧
    ‖(projParam b w) ^ 2 - w ^ 2‖ ≤ 6 * |b| * ‖w‖ ^ 3 ∧
    ‖projParam b w - w - (b : ℂ) * w ^ 2‖ ≤ 2 * |b| ^ 2 * ‖w‖ ^ 3 := by
  have hnorm_bw : ‖(b : ℂ) * w‖ = |b| * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden_lb : 1 / 2 ≤ ‖1 - (b : ℂ) * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((b : ℂ) * w)
    rw [norm_one, hnorm_bw] at htri; linarith
  have hden_ne : 1 - (b : ℂ) * w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hden_inv : ‖1 - (b : ℂ) * w‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : ‖projParam b w‖ ≤ 2 * ‖w‖ := by
    dsimp [projParam]; rw [norm_div, div_eq_mul_inv]
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left hden_inv (norm_nonneg w)]
  have h2 : ‖projParam b w - w‖ ≤ 2 * |b| * ‖w‖ ^ 2 := by
    have hid : projParam b w - w = ((b : ℂ) * w ^ 2) / (1 - (b : ℂ) * w) := by
      dsimp [projParam]; rw [div_sub' hden_ne]; congr 1; ring
    rw [hid, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left hden_inv (mul_nonneg (abs_nonneg b) (pow_nonneg (norm_nonneg w) 2))
    linarith
  have h3 : ‖(projParam b w) ^ 2 - w ^ 2‖ ≤ 6 * |b| * ‖w‖ ^ 3 := by
    have hfac : (projParam b w) ^ 2 - w ^ 2 = (projParam b w - w) * (projParam b w + w) := by ring
    rw [hfac, norm_mul]
    have hsum : ‖projParam b w + w‖ ≤ 3 * ‖w‖ :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖projParam b w - w‖ * ‖projParam b w + w‖
        ≤ (2 * |b| * ‖w‖ ^ 2) * (3 * ‖w‖) :=
          mul_le_mul h2 hsum (norm_nonneg _) (by positivity)
      _ = 6 * |b| * ‖w‖ ^ 3 := by ring
  have h4 : ‖projParam b w - w - (b : ℂ) * w ^ 2‖ ≤ 2 * |b| ^ 2 * ‖w‖ ^ 3 := by
    have hid : projParam b w - w - (b : ℂ) * w ^ 2 =
        ((b : ℂ) ^ 2 * w ^ 3) / (1 - (b : ℂ) * w) := by
      dsimp [projParam]; rw [sub_sub, div_sub' hden_ne]; congr 1; ring
    rw [hid, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left hden_inv
      (mul_nonneg (sq_nonneg |b|) (pow_nonneg (norm_nonneg w) 3))
    linarith
  exact ⟨hden_lb, hden_ne, h1, h2, h3, h4⟩

lemma lipschitzOnWith_projParamR {b η : ℝ} (_hη : 0 ≤ η) (hbη : |b| * η ≤ 1 / 2) :
    LipschitzOnWith 4 (projParamR b) (Icc (-η) η) := by
  refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_
  have hden : ∀ u ∈ Icc (-η) η, 1 / 2 ≤ |1 - b * u| ∧ 1 - b * u ≠ 0 := fun u hu => by
    have hu_abs : |u| ≤ η := abs_le.mpr hu
    have hbu : |b * u| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hu_abs (abs_nonneg b)).trans hbη
    have hlb : 1 / 2 ≤ |1 - b * u| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (b * u)
      rw [abs_one] at this; linarith
    exact ⟨hlb, fun h0 => by rw [h0, abs_zero] at hlb; norm_num at hlb⟩
  obtain ⟨hlb1, hne1⟩ := hden u₁ hu₁
  obtain ⟨hlb2, hne2⟩ := hden u₂ hu₂
  rw [Real.dist_eq, Real.dist_eq]
  have hid : projParamR b u₁ - projParamR b u₂ =
      (u₁ - u₂) / ((1 - b * u₁) * (1 - b * u₂)) := by
    dsimp [projParamR]; rw [div_sub_div _ _ hne1 hne2]; congr 1; ring
  rw [hid, abs_div, abs_mul, div_eq_mul_inv]
  have hprod : (1 / 4 : ℝ) ≤ |1 - b * u₁| * |1 - b * u₂| := by nlinarith
  have hinv : (|1 - b * u₁| * |1 - b * u₂|)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  simpa only [NNReal.coe_ofNat, mul_comm (4 : ℝ)] using
    mul_le_mul_of_nonneg_left hinv (abs_nonneg (u₁ - u₂))

/-! ### 4B. Canonical torus lift `torusCanonLift` & coordinate-normalized Borel frame -/

noncomputable def torusCanonLift (x : RadianTorus) : ℝ × ℝ :=
  ((AddCircle.measurableEquivIoc (2 * Real.pi) 0 x.1 : ℝ),
   (AddCircle.measurableEquivIoc (2 * Real.pi) 0 x.2 : ℝ))

lemma measurable_torusCanonLift : Measurable torusCanonLift :=
  (measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable.comp
    measurable_fst)).prodMk
  (measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc (2 * Real.pi) 0).measurable.comp
    measurable_snd))

lemma radianLiftProj_torusCanonLift (x : RadianTorus) :
    radianLiftProj (torusCanonLift x) = x :=
  Prod.ext (AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0))
    (AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0))

lemma torusCanonLift_mem (x : RadianTorus) :
    torusCanonLift x ∈ Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi) := by
  dsimp only [torusCanonLift]
  exact ⟨by simpa only [zero_add] using (AddCircle.measurableEquivIoc (2 * Real.pi) 0 x.1).2,
         by simpa only [zero_add] using (AddCircle.measurableEquivIoc (2 * Real.pi) 0 x.2).2⟩

lemma torusCanonLift_of_mem {u : ℝ × ℝ}
    (hu : u ∈ Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) :
    torusCanonLift (radianLiftProj u) = u := by
  have h1 : u.1 ∈ Ioc 0 (0 + 2 * Real.pi) := by simpa only [zero_add] using hu.1
  have h2 : u.2 ∈ Ioc 0 (0 + 2 * Real.pi) := by simpa only [zero_add] using hu.2
  exact Prod.ext (AddCircle.equivIoc_coe_of_mem h1) (AddCircle.equivIoc_coe_of_mem h2)

lemma radianArea_eq_zero_iff_volume_lift {V : Set RadianTorus} (hV : MeasurableSet V) :
    radianArea V = 0 ↔ volume (torusCanonLift '' V) = 0 := by
  let F₀ : Set (ℝ × ℝ) := Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)
  have himg : torusCanonLift '' V = radianLiftProj ⁻¹' V ∩ F₀ := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [mem_preimage, radianLiftProj_torusCanonLift] using hx,
        torusCanonLift_mem x⟩
    · rintro ⟨huV, huF⟩
      exact ⟨radianLiftProj u, huV, torusCanonLift_of_mem huF⟩
  have hrad_m : Measurable radianLiftProj :=
    (AddCircle.measurable_mk'.comp measurable_fst).prodMk
      (AddCircle.measurable_mk'.comp measurable_snd)
  have hmp1 := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [zero_add] at hmp1
  have hmp2 := hmp1.prod hmp1
  have hprod_res : (volume.restrict (Ioc 0 (2 * Real.pi))).prod
      (volume.restrict (Ioc 0 (2 * Real.pi))) = (volume : Measure (ℝ × ℝ)).restrict F₀ :=
    Measure.prod_restrict _ _
  have hvol_eq : ((volume : Measure RadianCircle).prod (volume : Measure RadianCircle)) V =
      volume (torusCanonLift '' V) := by
    have hm := hmp2.measure_preimage hV.nullMeasurableSet
    have hpre : Prod.map (QuotientAddGroup.mk : ℝ → RadianCircle) QuotientAddGroup.mk ⁻¹' V =
        radianLiftProj ⁻¹' V := rfl
    rw [hpre, hprod_res, Measure.restrict_apply (hrad_m hV), ← himg] at hm
    exact hm.symm
  have hrad_eq : radianArea V =
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹) *
        ((volume : Measure RadianCircle).prod (volume : Measure RadianCircle)) V := by
    unfold radianArea radianHaar
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have hc_ne : (ENNReal.ofReal (2 * Real.pi))⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  rw [hrad_eq, hvol_eq, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hc_ne, fun h => Or.inr h⟩

lemma volume_preimage_radianLiftProj_null {U : Set RadianTorus} (hU_meas : MeasurableSet U)
    (hU_null : radianArea U = 0) :
    (volume : Measure (ℝ × ℝ)) (radianLiftProj ⁻¹' U) = 0 := by
  have hvol_U : ((volume : Measure RadianCircle).prod (volume : Measure RadianCircle)) U = 0 := by
    unfold radianArea radianHaar at hU_null
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul] at hU_null
    have hc : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    exact ((mul_eq_zero.mp hU_null).resolve_left hc |> mul_eq_zero.mp).resolve_left hc
  let box : ℤ × ℤ → Set (ℝ × ℝ) := fun p =>
    Ioc ((p.1 : ℝ) * (2 * Real.pi)) ((p.1 : ℝ) * (2 * Real.pi) + 2 * Real.pi) ×ˢ
    Ioc ((p.2 : ℝ) * (2 * Real.pi)) ((p.2 : ℝ) * (2 * Real.pi) + 2 * Real.pi)
  have hcov : radianLiftProj ⁻¹' U ⊆ ⋃ p : ℤ × ℤ, (radianLiftProj ⁻¹' U ∩ box p) := by
    intro u hu
    let a : ℤ := ⌈u.1 / (2 * Real.pi)⌉ - 1
    let b : ℤ := ⌈u.2 / (2 * Real.pi)⌉ - 1
    refine mem_iUnion.mpr ⟨(a, b), hu, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (lt_div_iff₀ Real.two_pi_pos).mp (Int.lt_ceil.mp (show a < ⌈u.1 / (2 * Real.pi)⌉ by omega))
    · have hle : u.1 / (2 * Real.pi) ≤ (a : ℝ) + 1 := by
        dsimp [a]; push_cast; linarith [Int.le_ceil (u.1 / (2 * Real.pi))]
      nlinarith [Real.two_pi_pos, (div_le_iff₀ Real.two_pi_pos).mp hle]
    · exact (lt_div_iff₀ Real.two_pi_pos).mp (Int.lt_ceil.mp (show b < ⌈u.2 / (2 * Real.pi)⌉ by omega))
    · have hle : u.2 / (2 * Real.pi) ≤ (b : ℝ) + 1 := by
        dsimp [b]; push_cast; linarith [Int.le_ceil (u.2 / (2 * Real.pi))]
      nlinarith [Real.two_pi_pos, (div_le_iff₀ Real.two_pi_pos).mp hle]
  have hrad_m : Measurable radianLiftProj :=
    (AddCircle.measurable_mk'.comp measurable_fst).prodMk
      (AddCircle.measurable_mk'.comp measurable_snd)
  refine measure_mono_null hcov (measure_iUnion_null fun p => ?_)
  have hmp := (AddCircle.measurePreserving_mk (2 * Real.pi) ((p.1 : ℝ) * (2 * Real.pi))).prod
    (AddCircle.measurePreserving_mk (2 * Real.pi) ((p.2 : ℝ) * (2 * Real.pi)))
  have hm := hmp.measure_preimage hU_meas.nullMeasurableSet
  have hres : (volume.restrict (Ioc ((p.1 : ℝ) * (2 * Real.pi))
      ((p.1 : ℝ) * (2 * Real.pi) + 2 * Real.pi))).prod
    (volume.restrict (Ioc ((p.2 : ℝ) * (2 * Real.pi))
      ((p.2 : ℝ) * (2 * Real.pi) + 2 * Real.pi))) = (volume : Measure (ℝ × ℝ)).restrict (box p) :=
    Measure.prod_restrict _ _
  have hpre : Prod.map (QuotientAddGroup.mk : ℝ → RadianCircle) QuotientAddGroup.mk ⁻¹' U =
      radianLiftProj ⁻¹' U := rfl
  rw [hpre, hres, Measure.restrict_apply (hrad_m hU_meas), hvol_U] at hm
  exact hm

def coordProj (idx : Bool) (v : ℝ × ℝ) : ℝ := if idx then v.1 else v.2

lemma norm2_eq_abs_det2_of_unit_zero {idx : Bool} {y w : ℝ × ℝ}
    (hy : coordProj idx y = 1) (hw : coordProj idx w = 0) :
    norm2 w = |det2 y w| := by
  cases idx <;> simp only [coordProj, ite_true, Bool.false_eq_true, ite_false] at hy hw <;>
    simp [norm2, normSq2, det2, hy, hw, Real.sqrt_sq_eq_abs]

noncomputable def normY (idx : Bool) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  (coordProj idx (scheduleYSel A d z))⁻¹ • scheduleYSel A d z

noncomputable def normE (idx : Bool) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ × ℝ :=
  scheduleUniqueE A d 1 z (normY idx A d z)

lemma measurable_normY (idx : Bool) (A : ℝ) (d : SineSchedule) :
    Measurable (normY idx A d) := by
  have hY := measurable_scheduleYSel A d
  have hc : Measurable (fun z => (coordProj idx (scheduleYSel A d z))⁻¹) := by
    cases idx
    · exact hY.snd.inv
    · exact hY.fst.inv
  exact (hc.mul hY.fst).prodMk (hc.mul hY.snd)

lemma measurable_normE (idx : Bool) (A : ℝ) (d : SineSchedule) :
    Measurable (normE idx A d) :=
  measurable_scheduleUniqueE_comp A d 1 measurable_id (measurable_normY idx A d)

lemma exists_coordProj_ge_half (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) :
    ∃ idx : Bool, (1 / 2 : ℝ) ≤ |coordProj idx (scheduleYSel A d z)| := by
  by_contra hnot
  have h1 : |(scheduleYSel A d z).1| < 1 / 2 :=
    not_le.mp fun h => hnot ⟨true, h⟩
  have h2 : |(scheduleYSel A d z).2| < 1 / 2 :=
    not_le.mp fun h => hnot ⟨false, h⟩
  have hsq := normSq2_scheduleYSel A d z
  dsimp [normSq2] at hsq
  nlinarith [sq_abs (scheduleYSel A d z).1, sq_abs (scheduleYSel A d z).2,
    abs_nonneg (scheduleYSel A d z).1, abs_nonneg (scheduleYSel A d z).2]

lemma normYE_spec_of_regSet {idx : Bool} {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d)
    (hcoord : (1 / 2 : ℝ) ≤ |coordProj idx (scheduleYSel A d z)|) :
    coordProj idx (normY idx A d z) = 1 ∧
    (1 : ℝ) * det2 (normE idx A d z) (normY idx A d z) = 1 ∧
    IsScheduleRegular A d z (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z) := by
  have hc_ne : coordProj idx (scheduleYSel A d z) ≠ 0 :=
    fun h0 => by rw [h0, abs_zero] at hcoord; norm_num at hcoord
  have hunit_coord : coordProj idx (normY idx A d z) = 1 := by
    cases idx <;>
      { dsimp [coordProj, normY] at hc_ne ⊢; exact inv_mul_cancel₀ hc_ne }
  have hreg_raw := (mem_scheduleRegSet_iff_sel A d z).mp hz
  obtain ⟨_, _, _, hEY_ne, _, _, _⟩ := scheduleSel_spec_of_regular hreg_raw
  rcases hreg_raw with ⟨hχ, _, hfE, hfY, hbE, hbY⟩
  have hdet_fwd : ∀ n, (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det ^ 2 = 1 :=
    fun n => by
      rw [cocycleProdGen_eq_cocycleFwd]
      exact det_sq_cocycleFwd _ (fun x => by rw [scheduleDerivMat_det]; norm_num) z n
  have hdet_bwd : ∀ n,
      (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det ^ 2 = 1 :=
    fun n => by
      rw [cocycleProdGen_eq_cocycleFwd]
      exact det_sq_cocycleFwd _ (fun x => by rw [scheduleInvDerivMat_det]; norm_num) z n
  have hYsel_ne : scheduleYSel A d z ≠ 0 := fun h0 => hEY_ne (by simp [h0, det2])
  have hEraw_ne : scheduleERaw A d z ≠ 0 := fun h0 => hEY_ne (by simp [h0, det2])
  have hEnY_ne : det2 (scheduleERaw A d z) (normY idx A d z) ≠ 0 := by
    have : det2 (scheduleERaw A d z) (normY idx A d z) =
        (coordProj idx (scheduleYSel A d z))⁻¹ * det2 (scheduleERaw A d z) (scheduleYSel A d z) := by
      dsimp [normY, det2]; ring
    rw [this]; exact mul_ne_zero (inv_ne_zero hc_ne) hEY_ne
  have hbr : (1 : ℝ) * det2 (normE idx A d z) (normY idx A d z) = 1 := by
    dsimp [normE, scheduleUniqueE]
    have : (1 : ℝ) * det2 (((1 * det2 (scheduleERaw A d z) (normY idx A d z))⁻¹) •
        scheduleERaw A d z) (normY idx A d z) =
        (det2 (scheduleERaw A d z) (normY idx A d z))⁻¹ *
          det2 (scheduleERaw A d z) (normY idx A d z) := by dsimp [det2]; ring
    rw [this]; exact inv_mul_cancel₀ hEnY_ne
  have hαE_ne : ((1 : ℝ) * det2 (scheduleERaw A d z) (normY idx A d z))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero one_ne_zero hEnY_ne)
  have hrate_smul : ∀ {T_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
      (hd : ∀ n, (T_seq n).det ^ 2 = 1) {v : ℝ × ℝ} (hv : v ≠ 0) {c L : ℝ} (hc : c ≠ 0),
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) v)) / (n : ℝ)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) (c • v))) / (n : ℝ)) atTop (𝓝 L) := by
    intro T_seq hd v hv c L hc hlim
    have hsum : Tendsto (fun n : ℕ =>
        Real.log |c| / (n : ℝ) + Real.log (norm2 (matApp (T_seq n) v)) / (n : ℝ)) atTop (𝓝 L) := by
      simpa only [zero_add] using
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlim
    refine hsum.congr fun n => ?_
    have hsm : norm2 (matApp (T_seq n) (c • v)) = |c| * norm2 (matApp (T_seq n) v) := by
      rw [show matApp (T_seq n) (c • v) = c • matApp (T_seq n) v by ext <;> simp [matApp] <;> ring,
        norm2_smul]
    have hw_ne : norm2 (matApp (T_seq n) v) ≠ 0 := by
      intro h0
      have hw0 := (norm2_zero_iff _).mp h0
      have hne_det : (T_seq n).det ≠ 0 := fun h => by have := hd n; rw [h] at this; norm_num at this
      have := matApp_inv_matApp hne_det v
      rw [hw0] at this; simp [matApp] at this; exact hv this.symm
    rw [hsm, Real.log_mul (abs_pos.mpr hc).ne' hw_ne, add_div]
  exact ⟨hunit_coord, hbr, hχ, fun h0 => by rw [h0, mul_zero] at hbr; exact zero_ne_one hbr,
    hrate_smul hdet_fwd hEraw_ne hαE_ne hfE,
    hrate_smul hdet_fwd hYsel_ne (inv_ne_zero hc_ne) hfY,
    hrate_smul hdet_bwd hEraw_ne hαE_ne hbE,
    hrate_smul hdet_bwd hYsel_ne (inv_ne_zero hc_ne) hbY⟩

/-! ### 4C. Countable projective pieces `projPiece` and two-point jet & `|b' - b|` bounds -/

def constOneBFam : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

lemma constOneBFam_ana (u v : Fin 2) :
    AnalyticOnNhd ℝ (fun A => constOneBFam A u v) (Ioi 0) :=
  analyticOnNhd_const

lemma constOneBFam_det (A : ℝ) (_hA : 0 < A) : (constOneBFam A).det ≠ 0 := by
  simp [constOneBFam]

noncomputable def projChartState (idx : Bool) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ChartState d :=
  (A, z.1, torusCanonLift z.2, normE idx A d z, normY idx A d z)

lemma measurable_projChartState (idx : Bool) (A : ℝ) (d : SineSchedule) :
    Measurable (projChartState idx A d) :=
  measurable_const.prodMk (measurable_fst.prodMk
    ((measurable_torusCanonLift.comp measurable_snd).prodMk
      ((measurable_normE idx A d).prodMk (measurable_normY idx A d))))

/-- Borel measurable projective quadratic parameter `b_z = -ℓ((1/2) (C_norm.Γ 0)''(0))`. -/
noncomputable def borelProjB (idx : Bool) (A : ℝ) (d : SineSchedule) (k : ℕ)
    (z : Fin d.period × RadianTorus) : ℝ :=
  -(1 / 2 : ℝ) * coordProj idx (borelLimPair (fun m z' =>
    ((m + 1 : ℝ)) • (borelVelChart d 10 constOneBFam_ana constOneBFam_det (k + 1)
      (projChartState idx A d z', ((m + 1 : ℝ))⁻¹) - normY idx A d z')) z)

lemma measurable_borelProjB (idx : Bool) (A : ℝ) (d : SineSchedule) (k : ℕ) :
    Measurable (borelProjB idx A d k) := by
  have hlim : Measurable (borelLimPair (fun m (z' : Fin d.period × RadianTorus) =>
      ((m + 1 : ℝ)) • (borelVelChart d 10 constOneBFam_ana constOneBFam_det (k + 1)
        (projChartState idx A d z', ((m + 1 : ℝ))⁻¹) - normY idx A d z'))) := by
    refine measurable_borelLimPair fun m => ?_
    have hv : Measurable (fun z' => borelVelChart d 10 constOneBFam_ana constOneBFam_det (k + 1)
        (projChartState idx A d z', ((m + 1 : ℝ))⁻¹)) :=
      (measurable_borelPosVelChart d 10 constOneBFam_ana constOneBFam_det (k + 1)).2.comp
        ((measurable_projChartState idx A d).prodMk measurable_const)
    have hdiff := hv.sub (measurable_normY idx A d)
    exact (measurable_const.mul hdiff.fst).prodMk (measurable_const.mul hdiff.snd)
  have hc : Measurable (fun z => coordProj idx (borelLimPair (fun m z' =>
      ((m + 1 : ℝ)) • (borelVelChart d 10 constOneBFam_ana constOneBFam_det (k + 1)
        (projChartState idx A d z', ((m + 1 : ℝ))⁻¹) - normY idx A d z')) z)) := by
    cases idx
    · exact hlim.snd
    · exact hlim.fst
  exact measurable_const.mul hc

abbrev PieceCode := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def decodePiece (m : ℕ) : PieceCode :=
  (Denumerable.eqv PieceCode).symm m

noncomputable def decodeIdx (m : ℕ) : Bool := (decodePiece m).2.2.1 % 2 == 1

/-- Countable Borel partition/cover pieces of `scheduleRegSet A d`. -/
noncomputable def projPiece (A : ℝ) (d : SineSchedule) (m : ℕ) : Set (Fin d.period × RadianTorus) :=
  let c := decodePiece m
  let k := c.1; let i_sh := c.2.1; let idx := decodeIdx m; let a := c.2.2.2.1; let b := c.2.2.2.2
  { z | z ∈ scheduleRegSet A d ∧
    z.1.val = i_sh ∧
    (1 / 2 : ℝ) ≤ |coordProj idx (scheduleYSel A d z)| ∧
    torusCanonLift z.2 ∈
      Icc ((a : ℝ) / 2) ((a : ℝ) / 2 + 1 / 2) ×ˢ Icc ((b : ℝ) / 2) ((b : ℝ) / 2 + 1 / 2) ∧
    chartIdxOf d 10 constOneBFam_ana constOneBFam_det (projChartState idx A d z) = k + 1 }

lemma measurableSet_projPiece (A : ℝ) (d : SineSchedule) (m : ℕ) :
    MeasurableSet (projPiece A d m) := by
  dsimp only [projPiece]
  have hm1 := measurableSet_scheduleRegSet A d
  have hm2 : MeasurableSet { z : Fin d.period × RadianTorus | z.1.val = (decodePiece m).2.1 } :=
    (measurable_of_finite (fun i : Fin d.period => i.val)).comp measurable_fst
      (MeasurableSet.singleton (decodePiece m).2.1)
  have hY := measurable_scheduleYSel A d
  have hcoord_m : Measurable (fun z => |coordProj (decodeIdx m) (scheduleYSel A d z)|) := by
    cases decodeIdx m
    · exact continuous_abs.measurable.comp hY.snd
    · exact continuous_abs.measurable.comp hY.fst
  have hm3 : MeasurableSet { z | (1 / 2 : ℝ) ≤ |coordProj (decodeIdx m) (scheduleYSel A d z)| } :=
    measurableSet_le measurable_const hcoord_m
  have hm4 : MeasurableSet { z : Fin d.period × RadianTorus |
      torusCanonLift z.2 ∈ Icc (((decodePiece m).2.2.2.1 : ℝ) / 2)
          (((decodePiece m).2.2.2.1 : ℝ) / 2 + 1 / 2) ×ˢ
        Icc (((decodePiece m).2.2.2.2 : ℝ) / 2) (((decodePiece m).2.2.2.2 : ℝ) / 2 + 1 / 2) } :=
    (measurable_torusCanonLift.comp measurable_snd) (measurableSet_Icc.prod measurableSet_Icc)
  have hm5 : MeasurableSet { z : Fin d.period × RadianTorus |
      chartIdxOf d 10 constOneBFam_ana constOneBFam_det
        (projChartState (decodeIdx m) A d z) = (decodePiece m).1 + 1 } :=
    ((measurable_chartIdxOf d 10 constOneBFam_ana constOneBFam_det).comp
      (measurable_projChartState (decodeIdx m) A d))
      (MeasurableSet.singleton ((decodePiece m).1 + 1))
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter hm5)))

lemma scheduleRegSet_eq_iUnion_projPiece {A : ℝ} (hA : 0 < A) (d : SineSchedule) :
    scheduleRegSet A d = ⋃ m : ℕ, projPiece A d m := by
  ext z; constructor
  · intro hz
    obtain ⟨idx, hcoord⟩ := exists_coordProj_ge_half A d z
    obtain ⟨_, hbr, hreg_n⟩ := normYE_spec_of_regSet hz hcoord
    have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
      Prod.ext rfl (radianLiftProj_torusCanonLift z.2)
    have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
        (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z) := by rwa [hz_eq]
    have hbr_B : (constOneBFam A).det * det2 (normE idx A d z) (normY idx A d z) = 1 := by
      simpa [constOneBFam] using hbr
    obtain ⟨k, hk_eq, _⟩ := mem_chartBin_of_chartIdx_eq (by norm_num : (0 : ℝ) < 10)
      constOneBFam_ana constOneBFam_det hA hreg_l hbr_B rfl
    have hmem := torusCanonLift_mem z.2
    let a : ℕ := ⌊2 * (torusCanonLift z.2).1⌋₊
    let b : ℕ := ⌊2 * (torusCanonLift z.2).2⌋₊
    have ha : (torusCanonLift z.2).1 ∈ Icc ((a : ℝ) / 2) ((a : ℝ) / 2 + 1 / 2) := by
      have h1 := Nat.floor_le (by linarith [hmem.1.1] : 0 ≤ 2 * (torusCanonLift z.2).1)
      have h2 := (Nat.lt_floor_add_one (2 * (torusCanonLift z.2).1)).le
      exact ⟨by linarith, by linarith⟩
    have hb : (torusCanonLift z.2).2 ∈ Icc ((b : ℝ) / 2) ((b : ℝ) / 2 + 1 / 2) := by
      have h1 := Nat.floor_le (by linarith [hmem.2.1] : 0 ≤ 2 * (torusCanonLift z.2).2)
      have h2 := (Nat.lt_floor_add_one (2 * (torusCanonLift z.2).2)).le
      exact ⟨by linarith, by linarith⟩
    let idx_nat : ℕ := if idx then 1 else 0
    let m₀ : ℕ := (Denumerable.eqv PieceCode) (k, z.1.val, idx_nat, a, b)
    have hdec_idx : decodeIdx m₀ = idx := by
      dsimp [decodeIdx, decodePiece, m₀, idx_nat]
      rw [Equiv.symm_apply_apply]
      cases idx <;> rfl
    refine mem_iUnion.mpr ⟨m₀, ?_⟩
    dsimp only [projPiece, decodePiece]
    rw [hdec_idx]
    have hdec_m₀ : (Denumerable.eqv PieceCode).symm m₀ = (k, z.1.val, idx_nat, a, b) :=
      Equiv.symm_apply_apply _ _
    rw [hdec_m₀]
    exact ⟨hz, rfl, hcoord, ⟨ha, hb⟩, hk_eq⟩
  · intro hm; obtain ⟨m, hm⟩ := mem_iUnion.mp hm; exact hm.1

private lemma inv_nat_succ_mem_Icc_ten (n : ℕ) : ((n : ℝ) + 1)⁻¹ ∈ Icc (-10 : ℝ) 10 := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by linarith, by linarith⟩

private lemma ten_pos_R23 : (0 : ℝ) < 10 := by norm_num

private lemma tendsto_second_deriv_from_vel {f : ℝ → ℝ × ℝ} (hcd : ContDiff ℝ 3 f)
    {v : ℕ → ℝ × ℝ} {y₀ : ℝ × ℝ} (hy₀ : deriv f 0 = y₀)
    (hv : ∀ n : ℕ, v n = deriv f (((n : ℝ) + 1)⁻¹)) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (v n - y₀)) atTop
      (𝓝 (iteratedDeriv 2 (fun s => (f s).1) 0, iteratedDeriv 2 (fun s => (f s).2) 0)) := by
  have h1 : HasDerivAt (fun s => (deriv f s).1) (iteratedDeriv 2 (fun s => (f s).1) 0) 0 := by
    have hfst : (fun s => (deriv f s).1) = iteratedDeriv 1 (fun s => (f s).1) := by
      rw [iteratedDeriv_one]
      exact funext fun s => congrArg Prod.fst
        (((hcd.fst.differentiable (by norm_num) s).hasDerivAt).prodMk
          ((hcd.snd.differentiable (by norm_num) s).hasDerivAt)).deriv
    rw [hfst, iteratedDeriv_succ (n := 1)]
    exact (hcd.fst.differentiable_iteratedDeriv 1 (by norm_num) 0).hasDerivAt
  have h2 : HasDerivAt (fun s => (deriv f s).2) (iteratedDeriv 2 (fun s => (f s).2) 0) 0 := by
    have hsnd : (fun s => (deriv f s).2) = iteratedDeriv 1 (fun s => (f s).2) := by
      rw [iteratedDeriv_one]
      exact funext fun s => congrArg Prod.snd
        (((hcd.fst.differentiable (by norm_num) s).hasDerivAt).prodMk
          ((hcd.snd.differentiable (by norm_num) s).hasDerivAt)).deriv
    rw [hsnd, iteratedDeriv_succ (n := 1)]
    exact (hcd.snd.differentiable_iteratedDeriv 1 (by norm_num) 0).hasDerivAt
  have hinv_zero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun n => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div])
      (Eventually.of_forall fun n => inv_ne_zero (by positivity))
  refine ((h1.tendsto_slope_zero.comp hinv_zero).prodMk_nhds
    (h2.tendsto_slope_zero.comp hinv_zero)).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, inv_inv, hv n, hy₀]
  ext <;> simp

lemma borelProjB_eq_of_mem_projPiece {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m)
    (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1) :
    borelProjB (decodeIdx m) A d (decodePiece m).1 z =
      -(1 / 2 : ℝ) * coordProj (decodeIdx m)
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
         iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
  rcases hz with ⟨hz_reg, _, hcoord, _, hchart⟩
  obtain ⟨_, hbr, hreg_n⟩ := normYE_spec_of_regSet hz_reg hcoord
  have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
    Prod.ext rfl (radianLiftProj_torusCanonLift z.2)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (scheduleChiSel A d z) := by
    rwa [hz_eq]
  have hdet1 : (constOneBFam A).det = 1 := Matrix.det_one
  have hbr_B : (constOneBFam A).det *
      det2 (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) = 1 := by
    rwa [hdet1]
  let C_B : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (constOneBFam A).det :=
    { Γ := C.Γ
      analytic := C.analytic
      base := C.base
      vel0 := C.vel0
      transport := C.transport
      decay := C.decay
      normalization := fun t => by rw [hdet1]; exact C.normalization t }
  have hvel_eq : ∀ n : ℕ,
      borelVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d z, ((n : ℝ) + 1)⁻¹) =
      deriv (C.Γ 0) (((n : ℝ) + 1)⁻¹) := fun n =>
    (borelPosVelChart_eq_of_regular ten_pos_R23
      constOneBFam_ana constOneBFam_det hA hreg_l hbr_B C_B hchart
      (inv_nat_succ_mem_Icc_ten n)).2
  have hcd : ContDiff ℝ 3 (C.Γ 0) :=
    contDiff_iff_contDiffAt.mpr fun x => (C.analytic 0 x (mem_univ x)).contDiffAt
  have htend_pair := tendsto_second_deriv_from_vel hcd C.vel0 hvel_eq
  dsimp only [borelProjB]
  have hcast : (fun m_1 : ℕ => ((m_1 + 1 : ℝ)) •
      (borelVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d z, ((m_1 + 1 : ℝ))⁻¹) - normY (decodeIdx m) A d z)) =
      (fun n : ℕ => ((n : ℝ) + 1) •
      (borelVelChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
        (projChartState (decodeIdx m) A d z, ((n : ℝ) + 1)⁻¹) - normY (decodeIdx m) A d z)) :=
    rfl
  rw [borelLimPair_eq_of_tendsto (hcast ▸ htend_pair)]

end SmallParameterStandardMap.Rigidity.R23
