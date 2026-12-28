module

public import SmallParameterStandardMap.Rigidity.R23.Step4d_ShortArcLip
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 4e, `≤ 600` lines): Short-arc Lipschitz & Tonelli null transfer. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 4E.1. Uniform short-arc projective Lipschitz displacement bound on `projPiece A d m` -/

private lemma exists_shortArc_lip_of_code {A : ℝ} (hA : 0 < A) (d : SineSchedule)
    (idx : Bool) (k_bin i_sh a_box b_box : ℕ)
    (P : Set (Fin d.period × RadianTorus))
    (Γ_bor : (Fin d.period × RadianTorus) → ℝ → ℝ × ℝ)
    (hΓ_eq : ∀ z ∈ P, ∀ u : ℝ, projParamR (borelProjB idx A d k_bin z) u ∈ Icc (-10 : ℝ) 10 →
      ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
        (normE idx A d z) (normY idx A d z) 1),
      Γ_bor z u = C.Γ 0 (projParamR (borelProjB idx A d k_bin z) u))
    (hb_eq0 : ∀ z ∈ P, ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
        (normE idx A d z) (normY idx A d z) 1),
      borelProjB idx A d k_bin z = -(1 / 2 : ℝ) * coordProj idx
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0))
    {a m_f : ℕ} {q_χ : ℚ}
    (hunp : ∀ z ∈ P,
      (0 : ℝ) < (q_χ : ℝ) ∧ A ≤ scaleHi a ∧ z.1.val = i_sh ∧
      coordProj idx (normY idx A d z) = 1 ∧
      (1 : ℝ) * det2 (normE idx A d z) (normY idx A d z) = 1 ∧
      torusCanonLift z.2 ∈ Icc ((a_box : ℝ) / 2) ((a_box : ℝ) / 2 + 1 / 2) ×ˢ
        Icc ((b_box : ℝ) / 2) ((b_box : ℝ) / 2 + 1 / 2) ∧
      IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
        (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z) ∧
      (∀ l : ℕ,
        norm2 (matApp (sineDerivProd (fun k => A * d.entry (i_sh + k).natAbs)
            (torusCanonLift z.2) l) (normE idx A d z)) ≤
          (m_f + 1 : ℝ) * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (l : ℝ)) ∧
        norm2 (matApp (sineDerivProd (fun k => A * d.entry (i_sh + k).natAbs)
            (torusCanonLift z.2) l) (normY idx A d z)) ≤
          (m_f + 1 : ℝ) * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (l : ℝ)))) :
    ∃ (δ_m B_m L_m : ℝ),
      0 < δ_m ∧ δ_m ≤ 1 ∧ 0 ≤ B_m ∧ 0 ≤ L_m ∧ 4 * (B_m + 1) * δ_m ≤ 1 ∧
      (∀ z ∈ P, z.1.val = i_sh) ∧ (∀ z ∈ P, |borelProjB idx A d k_bin z| ≤ B_m) ∧
      (∀ z ∈ P, ∀ u ∈ Icc (-δ_m) δ_m,
        ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
          (normE idx A d z) (normY idx A d z) 1),
          Γ_bor z u = C.Γ 0 (projParamR (borelProjB idx A d k_bin z) u)) ∧
      (∀ z ∈ P, Γ_bor z 0 = torusCanonLift z.2) ∧
      (∀ z ∈ P, ∀ z' ∈ P, ∀ u ∈ Icc (-δ_m) δ_m,
        norm2 ((Γ_bor z' u - torusCanonLift z'.2) - (Γ_bor z u - torusCanonLift z.2)) ≤
          L_m * |u| * norm2 (torusCanonLift z'.2 - torusCanonLift z.2)) := by
  by_cases hne : P.Nonempty
  · obtain ⟨z_w, hzw⟩ := hne
    have hzw_u := hunp z_w hzw
    set χ₀ : ℝ := (q_χ : ℝ); set K_f : ℝ := (m_f + 1 : ℝ)
    set A_hi : ℝ := scaleHi a; set d_max : ℝ := schedEntryMax d
    set C_q : ℝ := binCQuad 1 K_f A_hi d_max χ₀
    set i_cut : ℕ := binCutoff 1 K_f A_hi d_max χ₀ 10
    set C_w2 : ℝ := binCw2All (max (A_hi * d_max) K_f) K_f C_q χ₀ i_cut
    have hχ₀ : 0 < χ₀ := hzw_u.1; have hA_hi : A ≤ A_hi := hzw_u.2.1
    have hKf : 1 ≤ K_f := by dsimp [K_f]; linarith [Nat.cast_nonneg (α := ℝ) m_f]
    have hAhi : 1 ≤ A_hi := one_le_scaleHi a; have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
    have hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max := abs_entry_le_schedEntryMax d
    have hCq : 0 ≤ C_q := binCQuad_nonneg hχ₀ le_rfl hKf hAhi hd1
    have hCw2 : 0 ≤ C_w2 := binCw2All_nonneg (by positivity) (by linarith only [hKf]) hCq χ₀ i_cut
    let K'_f : ℝ := 2 * K_f
    have hKf' : 1 ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf]
    let C_Y := (A_hi * d_max * binCTrig 1 K'_f A_hi d_max χ₀ * K'_f ^ 2) *
      (1 - Real.exp (-(978 / 1000) * χ₀))⁻¹
    let C_DY := binCDY 1 K'_f A_hi d_max χ₀ * (1 + C_Y)
    let C_trig := binCTrig 1 K'_f A_hi d_max χ₀ * (1 + C_Y)
    let C_detw := A_hi * d_max * (C_trig * K'_f ^ 3 + 3 * K'_f ^ 2 * C_DY) *
      (1 - Real.exp (-(1968 / 1000) * χ₀))⁻¹
    let C_w0 := C_detw + C_Y * C_w2 * (2 + K'_f)
    let C_Dw2 := binCDw2 1 K'_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
    let C_h := K'_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
    let C'_q := 4 * C_q + 2 * C_h * K_f
    have hCY_nn : 0 ≤ C_Y := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [hAhi]) (by linarith only [hd1]))
      (binCTrig_pos hχ₀ le_rfl hKf' hAhi hd1).le) (sq_nonneg K'_f))
      (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])))).le
    have hCDY_nn : 0 ≤ C_DY := mul_nonneg (binCDY_pos hχ₀ le_rfl hKf' hAhi hd1).le
      (by linarith only [hCY_nn])
    have hCtrig_nn : 0 ≤ C_trig := mul_nonneg (binCTrig_pos hχ₀ le_rfl hKf' hAhi hd1).le
      (by linarith only [hCY_nn])
    have hCdetw_nn : 0 ≤ C_detw := mul_nonneg (mul_nonneg
      (mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1]))
      (add_nonneg (mul_nonneg hCtrig_nn (pow_nonneg (by linarith only [hKf']) 3))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K'_f)) hCDY_nn)))
      (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])))).le
    have hCw0_nn : 0 ≤ C_w0 := add_nonneg hCdetw_nn
      (mul_nonneg (mul_nonneg hCY_nn hCw2) (by linarith only [hKf']))
    have hCDw2_nn : 0 ≤ C_Dw2 := mul_nonneg (binCDw2_pos hχ₀ le_rfl hKf' hAhi hd1 hCw2).le
      (by linarith only [hCY_nn, hCw0_nn])
    have hCh_nn : 0 ≤ C_h := mul_nonneg (by linarith only [hKf'])
      (add_nonneg hCDw2_nn (mul_nonneg (mul_nonneg zero_le_two hCw2) (Real.exp_nonneg _)))
    have hCq' : 0 ≤ C'_q := add_nonneg (mul_nonneg (by norm_num) hCq)
      (mul_nonneg (mul_nonneg zero_le_two hCh_nn) (by linarith only [hKf]))
    let B_hom := 2 * binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
      (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹
    let i_ref : ℕ := max i_cut (⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1)
    have hiref_cut : i_cut ≤ i_ref := le_max_left _ _
    have hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := by
      simpa only [show (10 : ℝ) + 3 = 13 by norm_num] using
        (binCutoff_spec hχ₀ le_rfl hKf hAhi hd1 ten_pos_4d hiref_cut).1
    have hhom_half : ∀ l ≥ i_ref, binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
        (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹ *
        Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2 := fun l hl => by
      have hi_hom : ⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1 ≤ l :=
        le_trans (le_max_right _ _) hl
      have hlog1 : Real.log (max 1 B_hom) / ((197 / 1000) * χ₀) ≤ (l : ℝ) :=
        (Nat.le_ceil _).trans ((by push_cast; linarith : (_ : ℝ) ≤ ((_ + 1 : ℕ) : ℝ)).trans
          (Nat.cast_le.mpr hi_hom))
      rw [div_le_iff₀ (by linarith only [hχ₀])] at hlog1
      have hex_ge : B_hom ≤ Real.exp ((197 / 1000) * χ₀ * (l : ℝ)) :=
        (le_max_right 1 B_hom).trans
          (by rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B_hom))]
              exact Real.exp_le_exp.mpr (by linarith only [hlog1]))
      have hmul := mul_le_mul_of_nonneg_right hex_ge
        (Real.exp_nonneg (-(197 / 1000) * χ₀ * (l : ℝ)))
      rw [← Real.exp_add,
        show (197 / 1000) * χ₀ * (l : ℝ) + -(197 / 1000) * χ₀ * (l : ℝ) = 0 by ring,
        Real.exp_zero] at hmul
      dsimp only [B_hom] at hmul; linarith only [hmul]
    let L_cut : ℝ := max 1 (max (((i_ref + 1 : ℝ) * χ₀) / (93 / 100))
      ((Real.log (6 * (C_h + 1)) + χ₀) / (92 / 100)))
    let d_cut : ℝ := Real.exp (-L_cut)
    have hdcut_pos : 0 < d_cut := Real.exp_pos _
    let B_term := (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
      8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q) *
      27 * Real.exp ((1100 / 1000) * χ₀)
    let B_inh := binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
      (1 + C_Y + C_w0) * 27 * (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹
    let C_ref := 3 * binCDY 1 K'_f A_hi d_max χ₀ * (1 + C_Y + C_w0) *
        Real.exp ((30 / 1000) * χ₀ * (i_ref : ℝ)) +
      9 * C_Dw2 + 2 * (binCT 1 K'_f * B_term + B_inh)
    let M_pull := pullbackLipConst (A_hi * d_max) i_ref
    let C_0 := M_pull * (2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1) + C_ref) + 1
    let r_0 : ℝ := min 1 ((2 * (C_w2 + 1))⁻¹)
    have hr0_pos : 0 < r_0 := lt_min zero_lt_one (inv_pos.mpr (by linarith only [hCw2]))
    have hr0_le1 : r_0 ≤ 1 := min_le_left _ _
    let δ_m : ℝ := min (r_0 / 2) ((4 * (C_w2 + 1))⁻¹)
    have hδ_pos : 0 < δ_m := lt_min (half_pos hr0_pos) (inv_pos.mpr (by linarith only [hCw2]))
    have hδ_le1 : δ_m ≤ 1 := (min_le_left _ _).trans ((half_le_self hr0_pos.le).trans hr0_le1)
    have h4Bδ : 4 * (C_w2 + 1) * δ_m ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith only [hCw2])).trans_eq
        (mul_inv_cancel₀ (by linarith only [hCw2]))
    let L_m : ℝ := max (2 * ((20 / r_0) * C_0)) ((80 / (r_0 * d_cut)) * M_pull)
    have hCT_nn : 0 ≤ binCT 1 K'_f := by dsimp [binCT]; positivity
    have hBterm_nn : 0 ≤ B_term := mul_nonneg (mul_nonneg
      (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg C_h)) (by linarith only [hKf]))
        (mul_nonneg (mul_nonneg (by norm_num) hCh_nn) hCw2))
        (mul_nonneg (by norm_num) (binC3_nonneg hχ₀ le_rfl hKf hAhi hd1 hCq)))
        (binC3_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq')) (by norm_num)) (Real.exp_nonneg _)
    have hBinh_nn : 0 ≤ B_inh := mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hCT_nn (binCDZ3Inhom_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2))
      (by linarith only [hCY_nn, hCw0_nn])) (by norm_num))
      (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])))).le
    have hCref_nn : 0 ≤ C_ref := add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (binCDY_pos hχ₀ le_rfl hKf' hAhi hd1).le) (by linarith only [hCY_nn, hCw0_nn]))
        (Real.exp_nonneg _)) (mul_nonneg (by norm_num) hCDw2_nn))
      (mul_nonneg zero_le_two (add_nonneg (mul_nonneg hCT_nn hBterm_nn) hBinh_nn))
    have hMp_nn : 0 ≤ M_pull := le_trans zero_le_one
      (pullbackLipConst_ge_one (mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1])) i_ref)
    have hC0_nn : 0 ≤ C_0 := add_nonneg (mul_nonneg hMp_nn (add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg
        (by nlinarith only [hAhi, hd1]) i_ref)) (by linarith only [hd1])) hCref_nn)) zero_le_one
    have hLm_nn : 0 ≤ L_m := le_trans (mul_nonneg zero_le_two
      (mul_nonneg (div_nonneg (by norm_num) hr0_pos.le) hC0_nn)) (le_max_left _ _)
    let c_seq : ℤ → ℝ := fun l => d.entry (i_sh + l).natAbs
    have hc_bd : ∀ l : ℕ, |c_seq l| ≤ d_max := fun _ => hd_bd _
    have hsp := fun {z} (hz : z ∈ P) =>
      let u_z := hunp z hz
      single_point_code_pack hA hχ₀ hKf hAhi hd1 hA_hi hd_bd rfl
        u_z.2.2.1 (hb_eq0 z hz) u_z.2.2.2.2.1 u_z.2.2.2.2.2.2.1 u_z.2.2.2.2.2.2.2
    have hpar_Icc : ∀ z ∈ P, ∀ u ∈ Icc (-δ_m) δ_m,
        projParamR (borelProjB idx A d k_bin z) u ∈ Icc (-10 : ℝ) 10 := by
      intro z hz u hu
      have hb1 : |borelProjB idx A d k_bin z| ≤ C_w2 + 1 :=
        (hsp hz).2.2.1.trans (by linarith only)
      have hu_abs : |u| ≤ δ_m := abs_le.mpr hu
      have hbu : |borelProjB idx A d k_bin z| * ‖(u : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hb1 hu_abs (abs_nonneg u) (by linarith only [hCw2])).trans
          (by linarith only [h4Bδ])
      have h2 := (projParam_disk_bounds hbu).2.2.1
      rw [projParam_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h2
      exact abs_le.mp ((by linarith only [h2, hu_abs, hδ_le1] :
        |projParamR _ u| ≤ 2).trans (by norm_num))
    refine ⟨δ_m, C_w2, L_m, hδ_pos, hδ_le1, hCw2, hLm_nn, h4Bδ,
      fun z hz => (hunp z hz).2.2.1, fun z hz => (hsp hz).2.2.1,
      fun z hz u hu C => hΓ_eq z hz u (hpar_Icc z hz u hu) C,
      fun z hz => ?_, fun z hz z' hz' u hu => ?_⟩
    · have uz := hunp z hz
      let C_can := mkCanonicalCurve hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
        rfl uz.2.2.2.2.2.2.1 uz.2.2.2.2.1
      rw [hΓ_eq z hz 0 (hpar_Icc z hz 0 ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩) C_can,
        show projParamR _ 0 = 0 by simp [projParamR], C_can.base]
    · by_cases hdz0 : norm2 (torusCanonLift z'.2 - torusCanonLift z.2) = 0
      · have hzl_eq : torusCanonLift z'.2 = torusCanonLift z.2 :=
          sub_eq_zero.mp ((norm2_zero_iff _).mp hdz0)
        have hz_same : z' = z := Prod.ext (Fin.ext ((hunp z' hz').2.2.1.trans (hunp z hz).2.2.1.symm))
          (by rw [← radianLiftProj_torusCanonLift z'.2, ← radianLiftProj_torusCanonLift z.2, hzl_eq])
        subst hz_same; simp [norm2, normSq2]
      · set z_l := torusCanonLift z.2; set z_l' := torusCanonLift z'.2
        set d_z := norm2 (z_l' - z_l)
        have hu_abs : |u| ≤ δ_m := abs_le.mpr hu
        have hu_r0 : |u| ≤ r_0 / 2 := hu_abs.trans (min_le_left _ _)
        have uz := hunp z hz; have uz' := hunp z' hz'
        have sp := hsp hz; have sp' := hsp hz'
        have hdz_nn : 0 ≤ d_z := Real.sqrt_nonneg _
        have hdz_pos : 0 < d_z := lt_of_le_of_ne hdz_nn (Ne.symm hdz0)
        have hdz_le1 : d_z ≤ 1 := norm2_sub_le_one_of_unit_box uz.2.2.2.2.2.1 uz'.2.2.2.2.2.1
        let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj z_l))
          rfl uz.2.2.2.2.2.2.1 uz.2.2.2.2.1
        let D' := mkRegularOrbitData hA one_ne_zero (z := (z'.1, radianLiftProj z_l'))
          rfl uz'.2.2.2.2.2.2.1 uz'.2.2.2.2.1
        set b_z := borelProjB idx A d k_bin z; set b_z' := borelProjB idx A d k_bin z'
        rw [hΓ_eq z hz u (hpar_Icc z hz u hu)
              (mkCanonicalCurve hA one_ne_zero (z := (z.1, radianLiftProj z_l))
                rfl uz.2.2.2.2.2.2.1 uz.2.2.2.2.1),
            hΓ_eq z' hz' u (hpar_Icc z' hz' u hu)
              (mkCanonicalCurve hA one_ne_zero (z := (z'.1, radianLiftProj z_l'))
                rfl uz'.2.2.2.2.2.2.1 uz'.2.2.2.2.1)]
        change norm2 ((D'.Γ 0 (projParamR b_z' u) - z_l') - (D.Γ 0 (projParamR b_z u) - z_l)) ≤ _
        have hbr_of : ∀ {b : ℝ}, |b| ≤ C_w2 → |b| * r_0 ≤ 1 / 2 := fun hb => by
          have h1 : _ ≤ C_w2 * (2 * (C_w2 + 1))⁻¹ :=
            mul_le_mul hb (min_le_right _ _) hr0_pos.le hCw2
          have h2 : C_w2 * (2 * (C_w2 + 1))⁻¹ ≤ 1 / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by linarith only [hCw2] : 0 < 2 * (C_w2 + 1))]
            linarith only [hCw2]
          exact h1.trans h2
        have hbr_z := hbr_of sp.2.2.1; have hbr_z' := hbr_of sp'.2.2.1
        by_cases hd_small : d_z ≤ d_cut
        · have hKf_le' : K_f ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf]
          have hEY_K' : ∀ l : ℕ,
              norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) (normE idx A d z)) ≤
                K'_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
              norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) (normY idx A d z)) ≤
                K'_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := fun l =>
            ⟨(uz.2.2.2.2.2.2.2 l).1.trans (mul_le_mul_of_nonneg_right hKf_le' (Real.exp_nonneg _)),
             (uz.2.2.2.2.2.2.2 l).2.trans (mul_le_mul_of_nonneg_right hKf_le' (Real.exp_nonneg _))⟩
          have hEY'_K' : ∀ l : ℕ,
              norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) (normE idx A d z')) ≤
                K'_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
              norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) (normY idx A d z')) ≤
                K'_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := fun l =>
            ⟨(uz'.2.2.2.2.2.2.2 l).1.trans (mul_le_mul_of_nonneg_right hKf_le' (Real.exp_nonneg _)),
             (uz'.2.2.2.2.2.2.2 l).2.trans (mul_le_mul_of_nonneg_right hKf_le' (Real.exp_nonneg _))⟩
          obtain ⟨_, _, hY_lip, hw0_lip⟩ := norm_Y_and_proj_w2_lip hχ₀ hKf' hAhi hd1 hCw2 hc_bd
            hA hA_hi uz.2.2.2.2.1 uz'.2.2.2.2.1 uz.2.2.2.1 uz'.2.2.2.1
            (fun l => (hEY_K' l).1) (fun l => (hEY_K' l).2)
            (fun l => (hEY'_K' l).1) (fun l => (hEY'_K' l).2)
            sp.2.2.2.1 sp'.2.2.2.1 sp.2.2.2.2.2.1 sp'.2.2.2.2.2.1
          set h : ℝ := b_z' - b_z
          rw [show (-coordProj idx _) - (-coordProj idx _) = h by
            dsimp only [h]; rw [← sp'.2.1, ← sp.2.1]] at hw0_lip
          obtain ⟨_, _, hrel_cut⟩ := rel_proj_param_exp_bound hχ₀ hKf' hAhi hd1
            hCw2 hCY_nn hCw0_nn hc_bd hA hA_hi uz.2.2.2.2.1 uz'.2.2.2.2.1
            (fun l => (hEY_K' l).1) (fun l => (hEY_K' l).2)
            (fun l => (hEY'_K' l).1) (fun l => (hEY'_K' l).2)
            sp.2.2.2.1 sp'.2.2.2.1 sp.2.2.2.2.2.1 sp'.2.2.2.2.2.1 hY_lip hw0_lip
          obtain ⟨hterm_n, hh_exp⟩ := hrel_cut hdz_pos hdz_le1
          set n : ℕ := ⌊(93 / 100 : ℝ) * Real.log (1 / d_z) / χ₀⌋₊
          have hL_ge : L_cut ≤ Real.log (1 / d_z) := by
            rw [← Real.log_exp L_cut]; refine Real.log_le_log (Real.exp_pos _) ?_
            rw [le_div_iff₀ hdz_pos]
            exact (mul_le_mul_of_nonneg_left hd_small (Real.exp_nonneg _)).trans_eq
              (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
          have hi_n : i_ref ≤ n := by
            have h1 : ((i_ref + 1 : ℝ) * χ₀) / (93 / 100) ≤ Real.log (1 / d_z) :=
              le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
            rw [div_le_iff₀ (by norm_num)] at h1
            exact Nat.le_floor ((le_div_iff₀ hχ₀).mpr (by linarith only [h1, hχ₀]))
          have hh_sixth : |h| ≤ 1 / 6 := by
            have h1 : (Real.log (6 * (C_h + 1)) + χ₀) / (92 / 100) ≤ Real.log (1 / d_z) :=
              le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
            rw [div_le_iff₀ (by norm_num)] at h1
            have hlt := (Nat.lt_floor_add_one ((93 / 100 : ℝ) * Real.log (1 / d_z) / χ₀)).le
            have hm := mul_le_mul_of_nonneg_left
              (by linarith only [hlt] : (93 / 100 : ℝ) * Real.log (1 / d_z) / χ₀ - 1 ≤ (n : ℝ))
              hχ₀.le
            rw [mul_sub, mul_div_cancel₀ _ hχ₀.ne', mul_one] at hm
            have hc6 : 0 < 6 * (C_h + 1) := by linarith only [hCh_nn]
            have hex_le : Real.exp (-(997 / 1000) * χ₀ * (n : ℝ)) ≤ (6 * (C_h + 1))⁻¹ := by
              rw [← Real.exp_log hc6, ← Real.exp_neg]
              have hlog_nn : 0 ≤ Real.log (1 / d_z) :=
                le_trans (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le hL_ge
              exact Real.exp_le_exp.mpr (by linarith only [h1, hm, hlog_nn, hχ₀])
            exact (hh_exp n le_rfl).trans ((mul_le_mul_of_nonneg_left hex_le hCh_nn).trans
              (by rw [← div_eq_mul_inv, div_le_iff₀ hc6]; linarith only [hCh_nn]))
          have hZ_iref := reparam_Z_diff_at_iref D D' hχ₀ hKf hAhi hd1 hCq hCw2 hCY_nn hCw0_nn
            hc_bd hA hA_hi hiref_cut hi_n hR13 sp.1 sp'.1 uz.2.2.2.2.1 uz'.2.2.2.2.1
            uz.2.2.2.2.2.2.2 uz'.2.2.2.2.2.2.2 sp.2.2.2.1 sp'.2.2.2.1
            sp.2.2.2.2.1 sp'.2.2.2.2.1 sp.2.2.2.2.2.1 sp'.2.2.2.2.2.1
            sp.2.2.2.2.2.2 sp'.2.2.2.2.2.2 hY_lip hw0_lip hh_sixth hterm_n hh_exp hhom_half
          have hpb := pullback_reparam_Gamma0_diff D D' hAhi hd1 hc_bd hA.le hA_hi hCref_nn
            sp.1 sp'.1 hr0_pos hr0_le1 hbr_z hbr_z' hh_sixth hu_r0 hR13
            (fun w hw => (sp.2.2.2.2.2.2 i_ref hiref_cut i_ref le_rfl w hw).1)
            (fun w hw => (sp'.2.2.2.2.2.2 i_ref hiref_cut i_ref le_rfl w hw).1) hZ_iref
          exact hpb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg u)) hdz_nn)
        · have hd_gt : d_cut ≤ d_z := le_of_lt (not_le.mp hd_small)
          have hs_z := single_curve_reparam_Gamma0_lip D hAhi hd1 hc_bd hA.le hA_hi sp.1
            hr0_pos hr0_le1 hbr_z hu_r0 hR13
            (fun w hw => by
              have h1 := (sp.2.2.2.2.2.2 i_ref hiref_cut i_ref le_rfl w hw).1
              change ‖D.Γ_C (i_ref : ℤ) w -
                toC2 (sineOrbit (fun k => A * c_seq k) D.z₀ i_ref)‖ ≤ 1 at h1
              rwa [← sp.1] at h1)
          have hs_z' := single_curve_reparam_Gamma0_lip D' hAhi hd1 hc_bd hA.le hA_hi sp'.1
            hr0_pos hr0_le1 hbr_z' hu_r0 hR13
            (fun w hw => by
              have h1 := (sp'.2.2.2.2.2.2 i_ref hiref_cut i_ref le_rfl w hw).1
              change ‖D'.Γ_C (i_ref : ℤ) w -
                toC2 (sineOrbit (fun k => A * c_seq k) D'.z₀ i_ref)‖ ≤ 1 at h1
              rwa [← sp'.1] at h1)
          have h1 : 1 ≤ d_z / d_cut := (one_le_div hdcut_pos).mpr hd_gt
          have hsum : norm2 ((D'.Γ 0 (projParamR b_z' u) - z_l') -
              (D.Γ 0 (projParamR b_z u) - z_l)) ≤ ((80 / r_0) * M_pull * |u|) * 1 :=
            (norm2_sub_le _ _).trans ((add_le_add hs_z' hs_z).trans_eq (by ring))
          have hcoeff_nn : 0 ≤ (80 / r_0) * M_pull * |u| :=
            mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hr0_pos.le) hMp_nn) (abs_nonneg u)
          exact (hsum.trans ((mul_le_mul_of_nonneg_left h1 hcoeff_nn).trans_eq
            (by field_simp [hr0_pos.ne', hdcut_pos.ne']))).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg u)) hdz_nn)
  · refine ⟨1 / 8, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun z hz => False.elim (hne ⟨z, hz⟩), fun z hz => False.elim (hne ⟨z, hz⟩),
      fun z hz => False.elim (hne ⟨z, hz⟩), fun z hz => False.elim (hne ⟨z, hz⟩),
      fun z hz => False.elim (hne ⟨z, hz⟩)⟩

lemma exists_projPiece_shortArc_lip {A : ℝ} (hA : 0 < A) (d : SineSchedule) (m : ℕ) :
    ∃ (δ_m B_m L_m : ℝ),
      0 < δ_m ∧ δ_m ≤ 1 ∧ 0 ≤ B_m ∧ 0 ≤ L_m ∧ 4 * (B_m + 1) * δ_m ≤ 1 ∧
      (∀ z ∈ projPiece A d m, z.1.val = (decodePiece m).2.1) ∧
      (∀ z ∈ projPiece A d m, |borelProjB (decodeIdx m) A d (decodePiece m).1 z| ≤ B_m) ∧
      (∀ z ∈ projPiece A d m, ∀ u ∈ Icc (-δ_m) δ_m,
        ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
          (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1),
          borelProjGamma A d m z u =
            C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)) ∧
      (∀ z ∈ projPiece A d m, borelProjGamma A d m z 0 = torusCanonLift z.2) ∧
      (∀ z ∈ projPiece A d m, ∀ z' ∈ projPiece A d m, ∀ u ∈ Icc (-δ_m) δ_m,
        norm2 ((borelProjGamma A d m z' u - torusCanonLift z'.2) -
          (borelProjGamma A d m z u - torusCanonLift z.2)) ≤
        L_m * |u| * norm2 (torusCanonLift z'.2 - torusCanonLift z.2)) := by
  obtain ⟨idx, hidx⟩ : ∃ idx, decodeIdx m = idx := ⟨_, rfl⟩
  obtain ⟨k_bin, i_sh, idx_n, a_box, b_box, hdec⟩ :
      ∃ k_bin i_sh idx_n a_box b_box, decodePiece m = (k_bin, i_sh, idx_n, a_box, b_box) :=
    ⟨_, _, _, _, _, rfl⟩
  obtain ⟨a, q_χ, m_f, m_Q, hcode⟩ :
      ∃ a q_χ m_f m_Q, (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm k_bin = (a, q_χ, m_f, m_Q) :=
    ⟨_, _, _, _, rfl⟩
  have h1 : (decodePiece m).1 = k_bin := by rw [hdec]
  have h2 : (decodePiece m).2.1 = i_sh := by rw [hdec]
  have hΓ : ∀ z ∈ projPiece A d m, ∀ u : ℝ,
      projParamR (borelProjB idx A d k_bin z) u ∈ Icc (-10 : ℝ) 10 →
      ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
        (normE idx A d z) (normY idx A d z) 1),
      borelProjGamma A d m z u = C.Γ 0 (projParamR (borelProjB idx A d k_bin z) u) := by
    rw [← hidx, ← h1]; exact fun z hz u hu C => borelProjGamma_eq_of_mem_projPiece hA hz C hu
  have hb0 : ∀ z ∈ projPiece A d m,
      ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
        (normE idx A d z) (normY idx A d z) 1),
      borelProjB idx A d k_bin z = -(1 / 2 : ℝ) * coordProj idx
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
    rw [← hidx, ← h1]; exact fun z hz C => borelProjB_eq_of_mem_projPiece hA hz C
  rw [hidx, h1, h2]
  exact exists_shortArc_lip_of_code hA d idx k_bin i_sh a_box b_box (projPiece A d m)
    (borelProjGamma A d m) hΓ hb0 (fun z hz => unpack_projPiece_code hA hidx hdec hcode hz)

/-! ### 4E.2. 2D & 1D Hausdorff null-preimage lemmas and Tonelli short-arc transfer -/

private lemma dist_le_norm2_sub (x y : ℝ × ℝ) : dist x y ≤ norm2 (x - y) := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨?_, ?_⟩ <;> rw [norm2, ← Real.sqrt_sq_eq_abs] <;>
    exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)])

private lemma norm2_sub_le_two_mul_dist (x y : ℝ × ℝ) : norm2 (x - y) ≤ 2 * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have h1 : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  rw [norm2, show 2 * dist x y = Real.sqrt ((2 * dist x y) ^ 2) from
    (Real.sqrt_sq (by linarith only [hd])).symm]
  refine Real.sqrt_le_sqrt ?_; dsimp [normSq2]
  have hs1 : (x.1 - y.1) ^ 2 ≤ (dist x y) ^ 2 := by
    rw [← sq_abs (x.1 - y.1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : (x.2 - y.2) ^ 2 ≤ (dist x y) ^ 2 := by
    rw [← sq_abs (x.2 - y.2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith only [hs1, hs2]

private lemma volume_eq_zero_of_antilipschitz_on_R2 {S U : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ × ℝ}
    (hanti : ∀ x ∈ S, ∀ y ∈ S, norm2 (x - y) ≤ 2 * norm2 (Φ x - Φ y))
    (hU : (volume : Measure (ℝ × ℝ)) U = 0) :
    (volume : Measure (ℝ × ℝ)) (S ∩ Φ ⁻¹' U) = 0 := by
  classical
  let E := S ∩ Φ ⁻¹' U
  have hinj : InjOn Φ E := fun x hx y hy hxy => by
    have h0 : norm2 (x - y) ≤ 0 := (hanti x hx.1 y hy.1).trans
      (by rw [hxy, sub_self]; simp [norm2, normSq2])
    exact sub_eq_zero.mp ((norm2_zero_iff _).mp (le_antisymm h0 (Real.sqrt_nonneg _)))
  let g := Function.invFunOn Φ E
  have hg_spec : ∀ v ∈ Φ '' E, g v ∈ E ∧ Φ (g v) = v := fun v hv => by
    rcases hv with ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  have hsub : E ⊆ g '' (Φ '' E) := fun x hx => by
    refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨hmem, heq⟩ := hg_spec (Φ x) ⟨x, hx, rfl⟩
    exact hinj hmem hx heq
  have hlip : LipschitzOnWith 4 g (Φ '' E) := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ => ?_
    obtain ⟨hm₁, he₁⟩ := hg_spec v₁ hv₁; obtain ⟨hm₂, he₂⟩ := hg_spec v₂ hv₂
    have hbd : dist (g v₁) (g v₂) ≤ 4 * dist v₁ v₂ :=
      (dist_le_norm2_sub _ _).trans ((hanti _ hm₁.1 _ hm₂.1).trans
        ((by rw [he₁, he₂] : 2 * norm2 (Φ (g v₁) - Φ (g v₂)) = 2 * norm2 (v₁ - v₂)).trans_le
          ((mul_le_mul_of_nonneg_left (norm2_sub_le_two_mul_dist v₁ v₂) zero_le_two).trans_eq
            (by ring))))
    simpa only [NNReal.coe_ofNat] using hbd
  have hΦE_null : (volume : Measure (ℝ × ℝ)) (Φ '' E) = 0 :=
    measure_mono_null (image_subset_iff.mpr fun _ hx => hx.2) hU
  have himg_le := hlip.hausdorffMeasure_image_le (d := 2) zero_le_two
  rw [hausdorffMeasure_prod_real, hΦE_null, mul_zero, nonpos_iff_eq_zero] at himg_le
  exact measure_mono_null hsub himg_le

private lemma ae_projParamR_of_ae_param {b B_m δ'_m : ℝ} {N_u : Set ℝ} {P : ℝ → Prop}
    (hB : 0 ≤ B_m) (hδ : 0 < δ'_m) (h4Bδ : 4 * (B_m + 1) * δ'_m ≤ 1) (hb : |b| ≤ B_m)
    (hNu : (volume : Measure ℝ) N_u = 0)
    (hP : ∀ u ∈ Ioo (-δ'_m) δ'_m, u ∉ N_u → P (projParamR b u)) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (-(δ'_m / 2)) (δ'_m / 2) → P t := by
  rw [ae_iff]
  let S_t : Set ℝ := {t : ℝ | ¬ (t ∈ Ioo (-(δ'_m / 2)) (δ'_m / 2) → P t)}
  change (volume : Measure ℝ) S_t = 0
  have hsub : S_t ⊆ projParamR b '' (N_u ∩ Icc (-δ'_m) δ'_m) := fun t ht => by
    have ht' : t ∈ Ioo (-(δ'_m / 2)) (δ'_m / 2) ∧ ¬ P t := Classical.not_imp.mp ht
    rcases ht' with ⟨ht_ioo, hnotP⟩
    have ht_lt : |t| < δ'_m / 2 := abs_lt.mpr ht_ioo
    have hbt : |-b| * ‖(t : ℂ)‖ ≤ 1 / 2 := by
      rw [abs_neg, Complex.norm_real, Real.norm_eq_abs]
      have hb1 : |b| ≤ B_m + 1 := by linarith only [hb]
      exact (mul_le_mul hb1 ht_lt.le (abs_nonneg t) (by linarith only [hB])).trans
        (by linarith only [h4Bδ, hB, hδ])
    have hp := projParam_disk_bounds hbt
    set u := projParamR (-b) t
    have hbu_inv : projParamR b u = t := by
      have hne : 1 - (-b) * t ≠ 0 := fun h0 => hp.2.1 (by exact_mod_cast h0)
      simpa only [neg_neg] using projParamR_left_inv hne
    have hu_ioo : u ∈ Ioo (-δ'_m) δ'_m := by
      have h2 := hp.2.2.1
      rw [projParam_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h2
      exact abs_lt.mp (lt_of_le_of_lt h2 (by linarith only [ht_lt]))
    have hu_N : u ∈ N_u := by
      by_contra hu_not
      exact hnotP (hbu_inv ▸ hP u hu_ioo hu_not)
    exact ⟨u, ⟨hu_N, Ioo_subset_Icc_self hu_ioo⟩, hbu_inv⟩
  have hbδ : |b| * δ'_m ≤ 1 / 2 := by
    have hb1 : |b| ≤ B_m + 1 := by linarith only [hb]
    exact (mul_le_mul_of_nonneg_right hb1 hδ.le).trans (by linarith only [h4Bδ])
  have hlip := (lipschitzOnWith_projParamR hδ.le hbδ).mono
    (inter_subset_right : N_u ∩ Icc (-δ'_m) δ'_m ⊆ Icc (-δ'_m) δ'_m)
  have himg_le := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  have hNI_null : (volume : Measure ℝ) (N_u ∩ Icc (-δ'_m) δ'_m) = 0 :=
    measure_mono_null inter_subset_left hNu
  rw [hausdorffMeasure_real, hNI_null, mul_zero, nonpos_iff_eq_zero] at himg_le
  exact measure_mono_null hsub himg_le

lemma shortArc_transfer_on_projPiece {A : ℝ} (hA : 0 < A) (d : SineSchedule) (m : ℕ)
    {T : Set (Fin d.period × RadianTorus)} (hT_null : scheduleArea d T = 0) :
    ∃ η_m : ℝ, 0 < η_m ∧
      ∀ᵐ z ∂(scheduleArea d), z ∈ projPiece A d m →
        ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (-η_m) η_m →
          ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
            (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1),
            (z.1, radianLiftProj (C.Γ 0 t)) ∉ T := by
  by_cases hne : (projPiece A d m).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    let i₀ : Fin d.period := z₀.1
    obtain ⟨δ_m, B_m, L_m, hδ_pos, _, hBm_nn, hLm_nn, h4Bδ_orig, hsh, hb_bd, hΓ_bor, _, hlip2⟩ :=
      exists_projPiece_shortArc_lip hA d m
    let δ'_m : ℝ := min δ_m ((2 * (L_m + 1))⁻¹)
    have hδ'_pos : 0 < δ'_m := lt_min hδ_pos (inv_pos.mpr (by linarith only [hLm_nn]))
    have hδ'_le : δ'_m ≤ δ_m := min_le_left _ _
    have h4Bδ' : 4 * (B_m + 1) * δ'_m ≤ 1 :=
      (mul_le_mul_of_nonneg_left hδ'_le (by linarith only [hBm_nn])).trans h4Bδ_orig
    let η_m : ℝ := δ'_m / 2
    refine ⟨η_m, half_pos hδ'_pos, ?_⟩
    obtain ⟨T', hT_sub, hT'_meas, hT'_null⟩ := exists_measurable_superset_of_null hT_null
    have hsheet_pos : scheduleSheetMeasure d {i₀} ≠ 0 := by
      unfold scheduleSheetMeasure
      rw [Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d.period)
    let U_sh : Set RadianTorus := {x : RadianTorus | (i₀, x) ∈ T'}
    have hU_meas : MeasurableSet U_sh :=
      hT'_meas.preimage (measurable_const.prodMk measurable_id)
    have hU_null : radianArea U_sh = 0 := by
      have hprod_sub : ({i₀} : Set (Fin d.period)) ×ˢ U_sh ⊆ T' := by
        rintro ⟨i, x⟩ ⟨hi, hx⟩; dsimp only at hi hx; rw [mem_singleton_iff.mp hi]; exact hx
      have h0 : scheduleArea d ({i₀} ×ˢ U_sh) = 0 := measure_mono_null hprod_sub hT'_null
      change ((scheduleSheetMeasure d).prod radianArea) ({i₀} ×ˢ U_sh) = 0 at h0
      rw [Measure.prod_prod, mul_eq_zero] at h0
      exact h0.resolve_left hsheet_pos
    have hUlift_null := volume_preimage_radianLiftProj_null hU_meas hU_null
    have hrad_m : Measurable radianLiftProj :=
      (AddCircle.measurable_mk'.comp measurable_fst).prodMk
        (AddCircle.measurable_mk'.comp measurable_snd)
    let B_bad : Set ((Fin d.period × RadianTorus) × ℝ) :=
      {p | p.1 ∈ projPiece A d m ∧ p.2 ∈ Ioo (-δ'_m) δ'_m ∧
        (p.1.1, radianLiftProj (borelProjGamma A d m p.1 p.2)) ∈ T'}
    have hB_meas : MeasurableSet B_bad :=
      ((measurableSet_projPiece A d m).preimage measurable_fst).inter
        ((measurableSet_Ioo.preimage measurable_snd).inter
          (((measurable_fst.comp measurable_fst).prodMk
            (hrad_m.comp (measurable_borelProjGamma A d m))) hT'_meas))
    have hslice_u : ∀ u : ℝ, scheduleArea d {z | (z, u) ∈ B_bad} = 0 := fun u => by
      by_cases hu : u ∈ Ioo (-δ'_m) δ'_m
      · let W_u : Set (Fin d.period × RadianTorus) := {z | (z, u) ∈ B_bad}
        let V_u : Set RadianTorus := {x : RadianTorus | (i₀, x) ∈ W_u}
        have hV_meas : MeasurableSet V_u :=
          hB_meas.preimage ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        have hW_sub : W_u ⊆ {i₀} ×ˢ V_u := fun z hz => by
          have hi : z.1 = i₀ := Fin.ext ((hsh z hz.1).trans (hsh z₀ hz₀).symm)
          refine ⟨mem_singleton_iff.mpr hi, ?_⟩
          show ((i₀, z.2), u) ∈ B_bad; rwa [← hi, Prod.mk.eta]
        have hV_null : radianArea V_u = 0 := by
          rw [radianArea_eq_zero_iff_volume_lift hV_meas]
          let S_m : Set (ℝ × ℝ) := torusCanonLift '' {x : RadianTorus | (i₀, x) ∈ projPiece A d m}
          let Φ_u : ℝ × ℝ → ℝ × ℝ := fun y => borelProjGamma A d m (i₀, radianLiftProj y) u
          have hu_icc : u ∈ Icc (-δ_m) δ_m :=
            ⟨by linarith only [hu.1, hδ'_le], by linarith only [hu.2, hδ'_le]⟩
          have hLu_half : L_m * |u| ≤ 1 / 2 := by
            have hu_lt : |u| < δ'_m := abs_lt.mpr hu
            have hL1 : L_m ≤ L_m + 1 := by linarith only
            have hinv : (L_m + 1) * (2 * (L_m + 1))⁻¹ = 1 / 2 := by
              have hne : L_m + 1 ≠ 0 := by linarith only [hLm_nn]
              field_simp [hne]
            exact (mul_le_mul hL1 (hu_lt.le.trans (min_le_right _ _)) (abs_nonneg u)
              (by linarith only [hLm_nn])).trans_eq hinv
          have hanti : ∀ y₁ ∈ S_m, ∀ y₂ ∈ S_m, norm2 (y₁ - y₂) ≤ 2 * norm2 (Φ_u y₁ - Φ_u y₂) := by
            rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
            dsimp only [Φ_u]; rw [radianLiftProj_torusCanonLift, radianLiftProj_torusCanonLift]
            have hdisp := (hlip2 (i₀, x₂) hx₂ (i₀, x₁) hx₁ u hu_icc).trans
              (mul_le_mul_of_nonneg_right hLu_half (Real.sqrt_nonneg _))
            have htri : norm2 (torusCanonLift x₁ - torusCanonLift x₂) ≤
                norm2 (borelProjGamma A d m (i₀, x₁) u - borelProjGamma A d m (i₀, x₂) u) +
                norm2 ((borelProjGamma A d m (i₀, x₁) u - torusCanonLift x₁) -
                  (borelProjGamma A d m (i₀, x₂) u - torusCanonLift x₂)) := by
              rw [show torusCanonLift x₁ - torusCanonLift x₂ =
                  (borelProjGamma A d m (i₀, x₁) u - borelProjGamma A d m (i₀, x₂) u) -
                  ((borelProjGamma A d m (i₀, x₁) u - torusCanonLift x₁) -
                    (borelProjGamma A d m (i₀, x₂) u - torusCanonLift x₂)) by ext <;> dsimp <;> ring]
              exact norm2_sub_le _ _
            linarith only [htri, hdisp]
          have himg_sub : torusCanonLift '' V_u ⊆ S_m ∩ Φ_u ⁻¹' (radianLiftProj ⁻¹' U_sh) := by
            rintro _ ⟨x, hx, rfl⟩
            refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
            show (i₀, radianLiftProj (borelProjGamma A d m (i₀, radianLiftProj (torusCanonLift x)) u)) ∈ T'
            rw [radianLiftProj_torusCanonLift]; exact hx.2.2
          exact measure_mono_null himg_sub (volume_eq_zero_of_antilipschitz_on_R2 hanti hUlift_null)
        refine measure_mono_null hW_sub ?_
        change ((scheduleSheetMeasure d).prod radianArea) ({i₀} ×ˢ V_u) = 0
        rw [Measure.prod_prod, hV_null, mul_zero]
      · have hemp : {z | (z, u) ∈ B_bad} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ hz => hu hz.2.1
        rw [hemp, measure_empty]
    have hprod_zero : ((scheduleArea d).prod (volume : Measure ℝ)) B_bad = 0 := by
      rw [Measure.prod_apply_symm hB_meas,
        show (fun y : ℝ => scheduleArea d ((fun x => (x, y)) ⁻¹' B_bad)) = fun _ => 0
          from funext hslice_u,
        lintegral_zero]
    have hae_z := (Measure.measure_prod_null hB_meas).mp hprod_zero
    filter_upwards [hae_z] with z hz_null hz_mem
    have hu_icc_of : ∀ u ∈ Ioo (-δ'_m) δ'_m, u ∈ Icc (-δ_m) δ_m := fun u hu =>
      ⟨by linarith only [hu.1, hδ'_le], by linarith only [hu.2, hδ'_le]⟩
    refine ae_projParamR_of_ae_param hBm_nn hδ'_pos h4Bδ' (hb_bd z hz_mem) hz_null
      fun u hu_ioo hu_not C => ?_
    intro hmem_T
    apply hu_not
    show (z, u) ∈ B_bad
    refine ⟨hz_mem, hu_ioo, ?_⟩
    rw [hΓ_bor z hz_mem u (hu_icc_of u hu_ioo) C]
    exact hT_sub hmem_T
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun z hz => False.elim (hne ⟨z, hz⟩)⟩

end SmallParameterStandardMap.Rigidity.R23
