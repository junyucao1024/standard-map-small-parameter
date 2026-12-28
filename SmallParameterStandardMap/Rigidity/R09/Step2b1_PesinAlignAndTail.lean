module

public import SmallParameterStandardMap.Rigidity.R09.Step2a_RepeatedOrbit

@[expose] public section

/-!
# Track 5 (`R09`/`R24`, Stage 2b1): Pesin Frame Alignment, Tail Decay & Close-Return Extraction

Splits the construction of `RepeatedClosingSetup` cleanly into two ≤ 550-line stages:
1. `pesinTuple_collinear_dirs`: aligns Pesin frames `(E, Y)` on `RefinedPieceData` with the
   measurable unit vectors along `unstableVelOf` and `normY`.
2. `projGamma_tail_decay_at`: uniform exponential tail decay at a fixed `z ∈ projPiece A d m`
   for a pre-chosen `exists_projPiece_shortArc_lip` radius `δ₀`.
3. `AlignedReturnData` & `exists_aligned_close_return`: given a measurable positive-area regular
   set `X ⊆ scheduleRegSet A d` and null set `N`, extracts a typical return `(z, n, k_q, k_p)`
   with aligned Pesin frames, uniform shadowing branch `branch`, boundary graphs `φ, ψ`, and
   uniform future/past tail decay constants.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 1. Alignment of Pesin frames with `normY` / `unstableVelOf` on `RefinedPieceData` -/

lemma pesinTuple_sign_inv {A : ℝ} {d : SineSchedule} {χ₀ ε C : ℝ}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {sE sY : ℝ}
    (hsE : |sE| = 1) (hsY : |sY| = 1)
    (h : (z, E, Y) ∈ PesinTuple A d χ₀ ε C) :
    (z, sE • E, sY • Y) ∈ PesinTuple A d χ₀ ε C := by
  rcases h with ⟨hE1, hY1, hdet, hfe, hfy, hbe, hby⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm2_smul', hsE, one_mul]; exact hE1
  · rw [norm2_smul', hsY, one_mul]; exact hY1
  · have hdet_eq : det2 (sE • E) (sY • Y) = sE * sY * det2 E Y := by unfold det2; simp; ring
    rw [hdet_eq, abs_mul, abs_mul, hsE, hsY, one_mul, one_mul]; exact hdet
  · intro m; rw [matApp_smul, norm2_smul', hsE, one_mul]; exact hfe m
  · intro m; rw [matApp_smul, norm2_smul', hsY, one_mul]; exact hfy m
  · intro m; rw [matApp_smul, norm2_smul', hsE, one_mul]; exact hbe m
  · intro m; rw [matApp_smul, norm2_smul', hsY, one_mul]; exact hby m

lemma pesinTuple_collinear_dirs {A : ℝ} {d : SineSchedule} {χ₀ C : ℝ}
    (hχ : 0 < χ₀) (hC : 1 ≤ C) (P : RefinedPieceData A d)
    {z : Fin d.period × RadianTorus} (hzP : z ∈ P.piece)
    {E Y : ℝ × ℝ} (hT : (z, E, Y) ∈ PesinTuple A d χ₀ (χ₀ / 40) C) :
    det2 (unstableVelOf A d P.m' z) E = 0 ∧
    det2 (normY (decodeIdx P.m) A d z) Y = 0 ∧
    (z, (norm2 (unstableVelOf A d P.m' z))⁻¹ • unstableVelOf A d P.m' z,
        (norm2 (normY (decodeIdx P.m) A d z))⁻¹ • normY (decodeIdx P.m) A d z) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hdet_ne : det2 E Y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hC_pos) hT.2.2.1)
  have ha_pos : 0 < χ₀ - χ₀ / 40 / 2 := by linarith
  have hreg_s : IsScheduleRegular A d z (normE (decodeIdx P.m) A d z) (normY (decodeIdx P.m) A d z)
      (scheduleChiSel A d z) := by
    have hz1 := (P.hsub hzP).1
    exact (normYE_spec_of_regSet hz1.1 hz1.2.2.1).2.2
  have hreg_u_rev : IsScheduleRegular A d (scheduleRev d z)
      (normE (decodeIdx P.m') A d (scheduleRev d z))
      (normY (decodeIdx P.m') A d (scheduleRev d z))
      (scheduleChiSel A d (scheduleRev d z)) := by
    have hz2 := (P.hsub hzP).2
    exact (normYE_spec_of_regSet hz2.1 hz2.2.2.1).2.2
  have hreg_u : IsScheduleRegular A d z (unstableVelOf A d P.m' z)
      (revLift (normE (decodeIdx P.m') A d (scheduleRev d z)))
      (scheduleChiSel A d (scheduleRev d z)) := by
    have h1 := isScheduleRegular_scheduleRev hreg_u_rev
    rwa [R08.scheduleRev_involutive] at h1
  have hY_col : det2 (normY (decodeIdx P.m) A d z) Y = 0 := by
    set v := normY (decodeIdx P.m) A d z
    set a := uCoord E Y v
    set b := sCoord E Y v
    have hdec : v = a • E + b • Y := frame_decomp hdet_ne v
    by_contra hne
    have ha_ne : a ≠ 0 := div_ne_zero hne hdet_ne
    have ha_pos' : 0 < |a| := abs_pos.mpr ha_ne
    have hv_lim : Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d)
        (scheduleDerivMat A d) z m) v)) / (m : ℝ)) atTop (𝓝 (-scheduleChiSel A d z)) := hreg_s.2.2.2.1
    have hχs_pos : 0 < scheduleChiSel A d z := hreg_s.1
    have hv_ev : ∀ᶠ m : ℕ in atTop,
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m) v) ≤ 1 := by
      filter_upwards [hv_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr hχs_pos)),
        eventually_ge_atTop (1 : ℕ)] with m hm hm1
      have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d)
          (scheduleDerivMat A d) z m) v)) < 0 := (div_lt_iff₀ hmp).mp hm |>.trans_eq (zero_mul _)
      by_cases h0 : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m) v) = 0
      · linarith
      · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm h0))).mp hlog.le
          |>.trans_eq Real.exp_zero
    have hexp_unb : Tendsto (fun m : ℕ => |a| * (C⁻¹ * Real.exp ((χ₀ - χ₀ / 40 / 2) * (m : ℝ))))
        atTop atTop :=
      Tendsto.const_mul_atTop ha_pos'
        (Tendsto.const_mul_atTop (inv_pos.mpr hC_pos)
          (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop ha_pos tendsto_natCast_atTop_atTop)))
    have hbig := hexp_unb.eventually (Filter.eventually_gt_atTop (1 + |b| * C))
    obtain ⟨m, hvm, hbm⟩ := (hv_ev.and hbig).exists
    set M := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m
    have haE : a • matApp M E = matApp M v + (-b) • matApp M Y := by
      have h1 : matApp M v = a • matApp M E + b • matApp M Y := by
        rw [hdec, matApp_add, matApp_smul, matApp_smul]
      rw [h1]; ext <;> simp
    have hlo : |a| * (C⁻¹ * Real.exp ((χ₀ - χ₀ / 40 / 2) * (m : ℝ))) ≤ norm2 (a • matApp M E) := by
      rw [norm2_smul']; exact mul_le_mul_of_nonneg_left (hT.2.2.2.1 m).1 ha_pos'.le
    have hhi : norm2 (a • matApp M E) ≤ 1 + |b| * C := by
      rw [haE]
      refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', abs_neg]
      have hYm : norm2 (matApp M Y) ≤ C := (hT.2.2.2.2.1 m).2.trans
        (mul_le_of_le_one_right hC_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))
      exact add_le_add hvm (mul_le_mul_of_nonneg_left hYm (abs_nonneg _))
    linarith only [hlo, hhi, hbm]
  have hE_col : det2 (unstableVelOf A d P.m' z) E = 0 := by
    set w := unstableVelOf A d P.m' z
    set a := uCoord E Y w
    set b := sCoord E Y w
    have hdec : w = a • E + b • Y := frame_decomp hdet_ne w
    by_contra hne
    have hEw_ne : det2 E w ≠ 0 := fun h0 => hne (by unfold det2 at h0 ⊢; linarith)
    have hb_ne : b ≠ 0 := div_ne_zero hEw_ne hdet_ne
    have hb_pos' : 0 < |b| := abs_pos.mpr hb_ne
    have hw_lim : Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d)
        (scheduleInvDerivMat A d) z m) w)) / (m : ℝ)) atTop (𝓝 (-scheduleChiSel A d (scheduleRev d z))) :=
      hreg_u.2.2.2.2.1
    have hχu_pos : 0 < scheduleChiSel A d (scheduleRev d z) := hreg_u.1
    have hw_ev : ∀ᶠ m : ℕ in atTop,
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m) w) ≤ 1 := by
      filter_upwards [hw_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr hχu_pos)),
        eventually_ge_atTop (1 : ℕ)] with m hm hm1
      have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d)
          (scheduleInvDerivMat A d) z m) w)) < 0 := (div_lt_iff₀ hmp).mp hm |>.trans_eq (zero_mul _)
      by_cases h0 : norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m) w) = 0
      · linarith
      · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm h0))).mp hlog.le
          |>.trans_eq Real.exp_zero
    have hexp_unb : Tendsto (fun m : ℕ => |b| * (C⁻¹ * Real.exp ((χ₀ - χ₀ / 40 / 2) * (m : ℝ))))
        atTop atTop :=
      Tendsto.const_mul_atTop hb_pos'
        (Tendsto.const_mul_atTop (inv_pos.mpr hC_pos)
          (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop ha_pos tendsto_natCast_atTop_atTop)))
    have hbig := hexp_unb.eventually (Filter.eventually_gt_atTop (1 + |a| * C))
    obtain ⟨m, hwm, hbm⟩ := (hw_ev.and hbig).exists
    set M := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z m
    have hbY : b • matApp M Y = matApp M w + (-a) • matApp M E := by
      have h1 : matApp M w = a • matApp M E + b • matApp M Y := by
        rw [hdec, matApp_add, matApp_smul, matApp_smul]
      rw [h1]; ext <;> simp
    have hlo : |b| * (C⁻¹ * Real.exp ((χ₀ - χ₀ / 40 / 2) * (m : ℝ))) ≤ norm2 (b • matApp M Y) := by
      rw [norm2_smul']; exact mul_le_mul_of_nonneg_left (hT.2.2.2.2.2.2 m).1 hb_pos'.le
    have hhi : norm2 (b • matApp M Y) ≤ 1 + |a| * C := by
      rw [hbY]
      refine (norm2_add_le' _ _).trans ?_
      rw [norm2_smul', abs_neg]
      have hEm : norm2 (matApp M E) ≤ C := (hT.2.2.2.2.2.1 m).2.trans
        (mul_le_of_le_one_right hC_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))
      exact add_le_add hwm (mul_le_mul_of_nonneg_left hEm (abs_nonneg _))
    linarith only [hlo, hhi, hbm]
  refine ⟨hE_col, hY_col, ?_⟩
  have hvs_ne : normY (decodeIdx P.m) A d z ≠ 0 := fun h0 => by
    have := det2_stable_unstable_ne_zero (P.hsub hzP); rw [h0] at this; simp [det2] at this
  have hvu_ne : unstableVelOf A d P.m' z ≠ 0 := fun h0 => by
    have := det2_stable_unstable_ne_zero (P.hsub hzP); rw [h0] at this; simp [det2] at this
  have hns_pos : 0 < norm2 (normY (decodeIdx P.m) A d z) :=
    lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hvs_ne))
  have hnu_pos : 0 < norm2 (unstableVelOf A d P.m' z) :=
    lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hvu_ne))
  set E' := (norm2 (unstableVelOf A d P.m' z))⁻¹ • unstableVelOf A d P.m' z
  set Y' := (norm2 (normY (decodeIdx P.m) A d z))⁻¹ • normY (decodeIdx P.m) A d z
  have hE'_unit : norm2 E' = 1 := by
    dsimp only [E']; rw [norm2_smul', abs_of_pos (inv_pos.mpr hnu_pos), inv_mul_cancel₀ hnu_pos.ne']
  have hY'_unit : norm2 Y' = 1 := by
    dsimp only [Y']; rw [norm2_smul', abs_of_pos (inv_pos.mpr hns_pos), inv_mul_cancel₀ hns_pos.ne']
  have hE'_det : det2 E' E = 0 := by
    have : det2 E' E = (norm2 (unstableVelOf A d P.m' z))⁻¹ * det2 (unstableVelOf A d P.m' z) E := by
      dsimp only [E']; unfold det2; simp; ring
    rw [this, hE_col, mul_zero]
  have hY'_det : det2 Y' Y = 0 := by
    have : det2 Y' Y = (norm2 (normY (decodeIdx P.m) A d z))⁻¹ * det2 (normY (decodeIdx P.m) A d z) Y := by
      dsimp only [Y']; unfold det2; simp; ring
    rw [this, hY_col, mul_zero]
  have hE_eq : E' = E ∨ E' = -E :=
    eq_or_eq_neg_of_unit_det2_zero hT.1 hE'_unit (by unfold det2 at hE'_det ⊢; linarith)
  have hY_eq : Y' = Y ∨ Y' = -Y :=
    eq_or_eq_neg_of_unit_det2_zero hT.2.1 hY'_unit (by unfold det2 at hY'_det ⊢; linarith)
  rcases hE_eq with hEp | hEn <;> rcases hY_eq with hYp | hYn
  · rw [hEp, hYp]; exact hT
  · rw [hEp, hYn]; simpa using pesinTuple_sign_inv (sE := 1) (sY := -1) (by norm_num) (by norm_num) hT
  · rw [hEn, hYp]; simpa using pesinTuple_sign_inv (sE := -1) (sY := 1) (by norm_num) (by norm_num) hT
  · rw [hEn, hYn]; simpa using pesinTuple_sign_inv (sE := -1) (sY := -1) (by norm_num) (by norm_num) hT

/-! ### 2. Uniform tail decay at fixed `z` for a pre-chosen `exists_projPiece_shortArc_lip` radius -/

lemma projGamma_tail_decay_at {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {δ₀ B_m : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1) (hBm_nn : 0 ≤ B_m)
    (h4Bδ : 4 * (B_m + 1) * δ₀ ≤ 1)
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m)
    (hb : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| ≤ B_m)
    (hΓ_bor : ∀ u ∈ Icc (-δ₀) δ₀,
      ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
          (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1),
        borelProjGamma A d m z u =
          C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)) :
    ∃ (C_t β_t : ℝ), 0 < C_t ∧ 0 < β_t ∧
      ∀ u ∈ Icc (-δ₀) δ₀, ∀ k : ℕ,
        norm2 (scheduleLiftIter A d z.1.val k (borelProjGamma A d m z u) -
          scheduleLiftIter A d z.1.val k (torusCanonLift z.2)) ≤ C_t * Real.exp (-β_t * (k : ℝ)) := by
  let idx : Bool := decodeIdx m
  have hidx : decodeIdx m = idx := rfl
  obtain ⟨k_bin, i_sh, idx_n, a_box, b_box, hdec⟩ :
      ∃ k_bin i_sh idx_n a_box b_box, decodePiece m = (k_bin, i_sh, idx_n, a_box, b_box) :=
    ⟨_, _, _, _, _, rfl⟩
  obtain ⟨a, q_χ, m_f, m_Q, hcode⟩ :
      ∃ a q_χ m_f m_Q, (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm k_bin = (a, q_χ, m_f, m_Q) :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, hbr, _, hreg_l, _⟩ := unpack_projPiece_code hA hidx hdec hcode hz
  let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
    rfl hreg_l hbr
  let C_curv : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE idx A d z) (normY idx A d z) 1 :=
    mkCanonicalCurve hA (d₀ := 1) one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
      rfl hreg_l hbr
  set N := D.radAnchor 10
  have hR1 : (1 : ℝ) ≤ (10 : ℕ) + 2 := by norm_num
  have hcut : D.cutoff ((10 : ℕ) + 2) hR1 ≤ N := D.cutoff_le_radAnchor 10
  have hcont_k : ∀ k : ℕ, Continuous (fun t : ℝ => norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)) := fun k => by
    have hΓk : Continuous (fun t : ℝ => D.Γ k t) := by
      have hc : Continuous (fun t : ℝ => D.Γ_C k (t : ℂ)) :=
        (D.differentiable_Γ_C k).continuous.comp Complex.continuous_ofReal
      exact ((Complex.continuous_re.comp (continuous_fst.comp hc)).prodMk
        (Complex.continuous_re.comp (continuous_snd.comp hc)))
    exact continuous_norm2.comp (hΓk.sub continuous_const)
  have hfin_bd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ t ∈ Icc (-10 : ℝ) 10, norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k) ≤ M_k := fun k => by
    obtain ⟨M_k, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_k k).continuousOn
    refine ⟨max 0 M_k, le_max_left _ _, fun t ht => ?_⟩
    have h1 := hMk t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg' _)] at h1
    exact h1.trans (le_max_right _ _)
  choose M_of hM_nn hM_bd using hfin_bd
  set C_t : ℝ := 2 + ∑ k ∈ Finset.range N, M_of k * Real.exp (D.mu * (k : ℝ))
  have hCt_ge2 : 2 ≤ C_t := by
    have : 0 ≤ ∑ k ∈ Finset.range N, M_of k * Real.exp (D.mu * (k : ℝ)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hM_nn k) (Real.exp_nonneg _)
    dsimp only [C_t]; linarith
  refine ⟨C_t, D.mu, by linarith only [hCt_ge2], D.mu_pos, ?_⟩
  intro u hu k
  have hC_eq : borelProjGamma A d m z u =
      D.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u) :=
    hΓ_bor u hu C_curv
  set t := projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u
  have ht_abs : |t| ≤ 2 := by
    have hu_abs : |u| ≤ δ₀ := abs_le.mpr hu
    have hbu : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * |u| ≤ 1 / 2 := by
      have h1 : |borelProjB (decodeIdx m) A d (decodePiece m).1 z| * |u| ≤ B_m * δ₀ :=
        mul_le_mul hb hu_abs (abs_nonneg _) hBm_nn
      have h2 : B_m * δ₀ ≤ (B_m + 1) * δ₀ := mul_le_mul_of_nonneg_right (by linarith) hδ₀_pos.le
      linarith only [h1, h2, h4Bδ]
    have hden : 1 / 2 ≤ 1 - borelProjB (decodeIdx m) A d (decodePiece m).1 z * u := by
      have habs : |borelProjB (decodeIdx m) A d (decodePiece m).1 z * u| ≤ 1 / 2 := by
        rw [abs_mul]; exact hbu
      linarith only [(abs_le.mp habs).2]
    dsimp only [t, projParamR]
    rw [abs_div, abs_of_pos (by linarith only [hden] : 0 < 1 - borelProjB (decodeIdx m) A d (decodePiece m).1 z * u)]
    rw [div_le_iff₀ (by linarith only [hden])]
    linarith only [hu_abs, hδ₀_le1, hden]
  have ht_icc : t ∈ Icc (-10 : ℝ) 10 := by
    have := abs_le.mp ht_abs; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have htr : ∀ s : ℝ, scheduleLiftIter A d z.1.val k (D.Γ 0 s) = D.Γ k s := fun s => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [scheduleLiftIter, ih]
      exact (C_curv.transport k s).symm
  have horb : scheduleLiftIter A d z.1.val k (torusCanonLift z.2) = sineOrbit D.K_seq D.z₀ k := by
    have h0 : D.Γ 0 0 = torusCanonLift z.2 := C_curv.base
    rw [← h0, htr 0]
    have h1 := (D.Γ_C_zero_at_nat k).1
    have h2 : re2 (D.Γ_C (k : ℤ) 0) = re2 (toC2 (sineOrbit D.K_seq D.z₀ k)) := congrArg re2 h1
    simpa [RegularOrbitData.Γ, re2_toC2] using h2
  rw [hC_eq, htr t, horb]
  by_cases hk : k < N
  · have hterm_le : M_of k * Real.exp (D.mu * (k : ℝ)) ≤ C_t := by
      have hs := Finset.single_le_sum (f := fun j => M_of j * Real.exp (D.mu * (j : ℝ)))
        (fun j _ => mul_nonneg (hM_nn j) (Real.exp_nonneg _)) (Finset.mem_range.mpr hk)
      dsimp only [C_t]; linarith
    have hexp0 : D.mu * (k : ℝ) + -D.mu * (k : ℝ) = 0 := by ring
    calc norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)
        ≤ M_of k := hM_bd k t ht_icc
      _ = (M_of k * Real.exp (D.mu * (k : ℝ))) * Real.exp (-D.mu * (k : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
      _ ≤ C_t * Real.exp (-D.mu * (k : ℝ)) := mul_le_mul_of_nonneg_right hterm_le (Real.exp_nonneg _)
  · have hkN : N ≤ k := not_lt.mp hk
    have htR : (t : ℂ) ∈ ball (0 : ℂ) ((10 : ℕ) + 2 : ℝ) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; push_cast; linarith only [ht_abs]
    have hEqC : toC2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k) = D.Z_lim k (t : ℂ) := by
      have h1 : toC2 (D.Γ k t) = toC2 (sineOrbit D.K_seq D.z₀ k) + D.Z_lim k (t : ℂ) := by
        rw [D.toC2_Γ k t, D.Γ_C_eq_anchorCurve 10 k htR]
        exact D.anchorCurve_nat_ge hR1 hcut hkN htR
      rw [toC2_sub, h1, add_sub_cancel_left]
    have hnorm : ‖toC2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)‖ ≤ Real.exp (-D.mu * (k : ℝ)) := by
      rw [hEqC]
      exact (D.norm_Z_lim_le hR1 (le_trans hcut hkN) htR).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 _))
    calc norm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)
        ≤ 2 * ‖toC2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k)‖ := eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * Real.exp (-D.mu * (k : ℝ)) := mul_le_mul_of_nonneg_left hnorm zero_le_two
      _ ≤ C_t * Real.exp (-D.mu * (k : ℝ)) := mul_le_mul_of_nonneg_right hCt_ge2 (Real.exp_nonneg _)

/-! ### 3. Close-return extraction with aligned Pesin frames, branch, boundary graphs & tail decay -/

structure AlignedReturnData (A : ℝ) (d : SineSchedule)
    (X N : Set (Fin d.period × RadianTorus)) where
  P : RefinedPieceData A d
  χ₀ : ℝ
  C : ℝ
  hχ₀ : 0 < χ₀
  hC : 1 ≤ C
  z : Fin d.period × RadianTorus
  hz_X : z ∈ X
  hz_P : z ∈ P.piece
  hret_good : ∀ m_ret : ℕ, 0 < m_ret →
    ∀ t ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
    ∀ s ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
    (scheduleMap A d)^[m_ret] (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) =
      (P.i₀, radianLiftProj (borelProjGamma A d P.m z s)) →
    (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) ∉ N
  E₀ : ℝ × ℝ
  Y₀ : ℝ × ℝ
  E_n : ℝ × ℝ
  Y_n : ℝ × ℝ
  n : ℕ
  hn_pos : 1 ≤ n
  hn_per : d.period ∣ n
  hE_col : det2 (unstableVelOf A d P.m' z) E₀ = 0
  hY_col : det2 (normY (decodeIdx P.m) A d z) Y₀ = 0
  hTup0 : (z, E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C
  hTupn : ((scheduleMap A d)^[n] z, E_n, Y_n) ∈ PesinTuple A d χ₀ (χ₀ / 40) C
  k_q : ℤ
  k_p : ℤ
  r_eff : ℝ
  hr_eff : 0 < r_eff
  C_out : ℝ
  hC_out : 0 < C_out
  branch : ℝ × ℝ → Fin (n + 1) → ℝ × ℝ
  hbranch_orb : ∀ p : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff →
    ∀ j : Fin (n + 1),
      scheduleLiftIter A d P.i₀.val j.val (torusCanonLift z.2 + branch p ⟨0, Nat.zero_lt_succ n⟩) =
        scheduleLiftIter A d P.i₀.val j.val (torusCanonLift z.2) + branch p j
  hbranch_coords : ∀ p : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff →
    let Δ := scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2) -
      (2 * Real.pi * k_q, 2 * Real.pi * k_p) - torusCanonLift z.2
    sCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) = p.1 ∧
    uCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) = p.2
  hbranch_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |q.1| ≤ r_eff → |q.2| ≤ r_eff →
    wNorm n ((χ₀ - χ₀ / 80) / 3) (branch p - branch q) ≤ C_out * max |p.1 - q.1| |p.2 - q.2|
  hQ0_half :
    let Δ := scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2) -
      (2 * Real.pi * k_q, 2 * Real.pi * k_p) - torusCanonLift z.2
    max |uCoord E₀ Y₀ (branch (0, 0) ⟨0, Nat.zero_lt_succ n⟩)|
        |sCoord E₀ Y₀ (branch (0, 0) ⟨n, Nat.lt_succ_self n⟩ + Δ)| ≤ (r_eff / 2) / 2
  hQ_lip : ∀ p q : ℝ × ℝ, |p.1| ≤ r_eff → |p.2| ≤ r_eff → |q.1| ≤ r_eff → |q.2| ≤ r_eff →
    let Δ := scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2) -
      (2 * Real.pi * k_q, 2 * Real.pi * k_p) - torusCanonLift z.2
    max |uCoord E₀ Y₀ (branch p ⟨0, Nat.zero_lt_succ n⟩) - uCoord E₀ Y₀ (branch q ⟨0, Nat.zero_lt_succ n⟩)|
        |sCoord E₀ Y₀ (branch p ⟨n, Nat.lt_succ_self n⟩ + Δ) - sCoord E₀ Y₀ (branch q ⟨n, Nat.lt_succ_self n⟩ + Δ)| ≤
      (1 / 8 : ℝ) * max |p.1 - q.1| |p.2 - q.2|
  φ : ℝ → ℝ
  ψ : ℝ → ℝ
  hφ0 : φ 0 = 0
  hψ0 : ψ 0 = 0
  hφ_lip : ∀ u₁ u₂ : ℝ, |u₁| ≤ r_eff → |u₂| ≤ r_eff → |φ u₁ - φ u₂| ≤ (1 / 8 : ℝ) * |u₁ - u₂|
  hψ_lip : ∀ s₁ s₂ : ℝ, |s₁| ≤ r_eff → |s₂| ≤ r_eff → |ψ s₁ - ψ s₂| ≤ (1 / 8 : ℝ) * |s₁ - s₂|
  hφ_onU : ∀ u : ℝ, |u| ≤ r_eff → ∃ t ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
    borelProjUnstable A d P.m' z t = torusCanonLift z.2 + u • E₀ + φ u • Y₀
  hψ_onS : ∀ s : ℝ, |s| ≤ r_eff → ∃ τ ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
    borelProjGamma A d P.m z τ = torusCanonLift z.2 + ψ s • E₀ + s • Y₀
  δ_f0 : ℝ
  δ_p0 : ℝ
  hδf0 : 0 < δ_f0
  hδp0 : 0 < δ_p0
  hδf0_le1 : δ_f0 ≤ 1
  hδp0_le1 : δ_p0 ≤ 1
  hbf_small : 4 * (|borelProjB (decodeIdx P.m) A d (decodePiece P.m).1 z| + 1) * δ_f0 ≤ 1
  hbp_small : 4 * (|borelProjB (decodeIdx P.m') A d (decodePiece P.m').1 (scheduleRev d z)| + 1) * δ_p0 ≤ 1
  hreff_tail : r_eff ≤ min δ_f0 δ_p0 / (8 * ((norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀| + 1))
  C_fut : ℝ
  β_fut : ℝ
  hCf : 0 < C_fut
  hβf : 0 < β_fut
  hfut_dec : ∀ u ∈ Icc (-δ_f0) δ_f0, ∀ k : ℕ,
    norm2 (scheduleLiftIter A d z.1.val k (borelProjGamma A d P.m z u) -
      scheduleLiftIter A d z.1.val k (torusCanonLift z.2)) ≤ C_fut * Real.exp (-β_fut * (k : ℝ))
  C_past : ℝ
  β_past : ℝ
  hCp : 0 < C_past
  hβp : 0 < β_past
  hpast_dec : ∀ u ∈ Icc (-δ_p0) δ_p0, ∀ k : ℕ,
    norm2 (scheduleLiftIter A d (scheduleRev d z).1.val k (borelProjGamma A d P.m' (scheduleRev d z) u) -
      scheduleLiftIter A d (scheduleRev d z).1.val k (torusCanonLift (scheduleRev d z).2)) ≤
      C_past * Real.exp (-β_past * (k : ℝ))

theorem exists_aligned_close_return {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {X N : Set (Fin d.period × RadianTorus)}
    (hX_meas : MeasurableSet X) (hX_reg : X ⊆ scheduleRegSet A d)
    (hX_pos : 0 < scheduleArea d X) (hN_null : scheduleArea d N = 0) :
    Nonempty (AlignedReturnData A d X N) := by
  classical
  obtain ⟨ι, hι_cnt, P_fam, hP_cov⟩ := exists_countable_refinedPiece_cover hA d
  have hX_sub_cov : X ⊆ ⋃ i : ι, (X ∩ (P_fam i).piece) := fun z hz => by
    have hz' : z ∈ ⋃ i : ι, (P_fam i).piece := hP_cov.symm ▸ hX_reg hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz'
    exact mem_iUnion.mpr ⟨i, hz, hi⟩
  have hex_P : ∃ i : ι, 0 < scheduleArea d (X ∩ (P_fam i).piece) := by
    by_contra hall; push Not at hall
    have : Countable ι := hι_cnt
    have h0 : scheduleArea d (⋃ i : ι, (X ∩ (P_fam i).piece)) = 0 :=
      measure_iUnion_null fun i => le_antisymm (hall i) bot_le
    exact hX_pos.ne' (measure_mono_null hX_sub_cov h0)
  obtain ⟨i_P, hXP_pos⟩ := hex_P
  let P := P_fam i_P
  obtain ⟨χ₀, C, hχ₀, hC, hXPB_pos⟩ :=
    exists_pesinBlock_pos_area hXP_pos (fun z hz => hX_reg hz.1)
  have hae_ret := ae_shortArc_return_avoids_null P hN_null
  let Bad_ret : Set (Fin d.period × RadianTorus) :=
    { z | ¬ (z ∈ P.piece → ∀ m_ret : ℕ, 0 < m_ret →
        ∀ t ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
        ∀ s ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
        (scheduleMap A d)^[m_ret] (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) =
          (P.i₀, radianLiftProj (borelProjGamma A d P.m z s)) →
        (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) ∉ N) }
  have hBad_null : scheduleArea d Bad_ret = 0 := ae_iff.mp hae_ret
  obtain ⟨Bad_m, hBad_sub, hBad_meas, hBad_m_null⟩ := exists_measurable_superset_of_null hBad_null
  let S₀ : Set (Fin d.period × RadianTorus) :=
    (X ∩ P.piece) ∩ PesinBlock A d χ₀ (χ₀ / 40) C ∩ Bad_mᶜ
  have hS₀_meas : MeasurableSet S₀ :=
    ((hX_meas.inter P.hmeas).inter (measurableSet_pesinBlock A d χ₀ (χ₀ / 40) C)).inter hBad_meas.compl
  have hS₀_pos : 0 < scheduleArea d S₀ := by
    have hsub : (X ∩ P.piece) ∩ PesinBlock A d χ₀ (χ₀ / 40) C ⊆ S₀ ∪ Bad_m := fun z hz => by
      by_cases hb : z ∈ Bad_m
      · exact Or.inr hb
      · exact Or.inl ⟨hz, hb⟩
    have hle := (measure_mono (μ := scheduleArea d) hsub).trans (measure_union_le S₀ Bad_m)
    rw [hBad_m_null, add_zero] at hle
    exact hXPB_pos.trans_le hle
  have hm_vs : Measurable (normY (decodeIdx P.m) A d) := measurable_normY (decodeIdx P.m) A d
  have hm_vu : Measurable (unstableVelOf A d P.m') :=
    (measurable_snd.prodMk measurable_fst).comp ((measurable_normY (decodeIdx P.m') A d).comp (measurable_scheduleRev d))
  let S_α_of (k : ℕ) : Set (Fin d.period × RadianTorus) :=
    { z ∈ S₀ | (1 : ℝ) / ((k : ℝ) + 1) ≤ norm2 (unstableVelOf A d P.m' z) ∧
               (1 : ℝ) / ((k : ℝ) + 1) ≤ norm2 (normY (decodeIdx P.m) A d z) }
  have hSα_meas : ∀ k : ℕ, MeasurableSet (S_α_of k) := fun k =>
    hS₀_meas.inter ((measurableSet_Ici.preimage (continuous_norm2.measurable.comp hm_vu)).inter
      (measurableSet_Ici.preimage (continuous_norm2.measurable.comp hm_vs)))
  have hS₀_sub_α : S₀ ⊆ ⋃ k : ℕ, S_α_of k := fun z hz => by
    have hvs_ne : normY (decodeIdx P.m) A d z ≠ 0 := fun h0 => by
      have := det2_stable_unstable_ne_zero (P.hsub hz.1.1.2); rw [h0] at this; simp [det2] at this
    have hvu_ne : unstableVelOf A d P.m' z ≠ 0 := fun h0 => by
      have := det2_stable_unstable_ne_zero (P.hsub hz.1.1.2); rw [h0] at this; simp [det2] at this
    have hmin_pos : 0 < min (norm2 (unstableVelOf A d P.m' z)) (norm2 (normY (decodeIdx P.m) A d z)) :=
      lt_min (lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hvu_ne)))
        (lt_of_le_of_ne (norm2_nonneg' _) (Ne.symm (mt (norm2_eq_zero_iff' _).mp hvs_ne)))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hmin_pos
    exact mem_iUnion.mpr ⟨k, hz, hk.le.trans (min_le_left _ _), hk.le.trans (min_le_right _ _)⟩
  have hex_kα : ∃ k : ℕ, 0 < scheduleArea d (S_α_of k) := by
    by_contra hall; push Not at hall
    exact hS₀_pos.ne' (measure_mono_null hS₀_sub_α (measure_iUnion_null fun k => le_antisymm (hall k) bot_le))
  obtain ⟨k_α, hSα_pos⟩ := hex_kα
  let α_lo : ℝ := 1 / ((k_α : ℝ) + 1)
  have hαlo_pos : 0 < α_lo := div_pos one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k_α])
  obtain ⟨δ_f0, B_f, _, hδf0_pos, hδf0_le1, hBf_nn, _, h4Bδ_f, _, hbf_bd, hΓf_bor, _, _⟩ :=
    exists_projPiece_shortArc_lip hA d P.m
  obtain ⟨δ_p0, B_p, _, hδp0_pos, hδp0_le1, hBp_nn, _, h4Bδ_p, _, hbp_bd, hΓp_bor, _, _⟩ :=
    exists_projPiece_shortArc_lip hA d P.m'
  let C_inv : ℝ := (norm2 P.v₀ + norm2 P.w₀ + 1) / |det2 P.v₀ P.w₀|
  have hCinv_pos : 0 < C_inv :=
    div_pos (by linarith [norm2_nonneg' P.v₀, norm2_nonneg' P.w₀]) (abs_pos.mpr P.hdet)
  obtain ⟨r_g, hrg_pos, hgraphs⟩ := exists_shortArc_boundary_graphs hA P hαlo_pos hC
  obtain ⟨η₀, R₀, r₀, ρ₀, C_out, N₀, hη₀, _, hr₀, hρ₀, hCout, hN₀, _, hbranch⟩ :=
    exists_shadowing_branch (A := A) (d := d) hχ₀ hC
  let r_eff : ℝ := min (min r₀ r_g) (min δ_f0 δ_p0 / (8 * (C_inv + 1)))
  have hreff_pos : 0 < r_eff :=
    lt_min (lt_min hr₀ hrg_pos) (div_pos (lt_min hδf0_pos hδp0_pos) (mul_pos (by norm_num) (by linarith only [hCinv_pos])))
  have hreff_le_r0 : r_eff ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hreff_le_rg : r_eff ≤ r_g := (min_le_left _ _).trans (min_le_right _ _)
  have hreff_le_tail : r_eff ≤ min δ_f0 δ_p0 / (8 * (C_inv + 1)) := min_le_right _ _
  let ε_x : ℝ := min (ρ₀ / 4) ((r_eff / 2) / (8 * C_out))
  have hεx_pos : 0 < ε_x :=
    lt_min (div_pos hρ₀ (by norm_num)) (div_pos (div_pos hreff_pos two_pos) (mul_pos (by norm_num) hCout))
  let E_sel : (Fin d.period × RadianTorus) → ℝ × ℝ := fun z =>
    (norm2 (unstableVelOf A d P.m' z))⁻¹ • unstableVelOf A d P.m' z
  let Y_sel : (Fin d.period × RadianTorus) → ℝ × ℝ := fun z =>
    (norm2 (normY (decodeIdx P.m) A d z))⁻¹ • normY (decodeIdx P.m) A d z
  have hm_Esel : Measurable E_sel := (continuous_norm2.measurable.comp hm_vu).inv.smul hm_vu
  let S_ball (q : (ℚ × ℚ) × (ℚ × ℚ)) : Set (Fin d.period × RadianTorus) :=
    { z ∈ S_α_of k_α |
      norm2 (torusCanonLift z.2 - ((q.1.1 : ℝ), (q.1.2 : ℝ))) ≤ ε_x ∧
      norm2 (E_sel z - ((q.2.1 : ℝ), (q.2.2 : ℝ))) ≤ η₀ / 2 }
  have hSball_meas : ∀ q, MeasurableSet (S_ball q) := fun q =>
    (hSα_meas k_α).inter
      ((measurableSet_Iic.preimage (continuous_norm2.measurable.comp
        ((measurable_torusCanonLift.comp measurable_snd).sub measurable_const))).inter
       (measurableSet_Iic.preimage (continuous_norm2.measurable.comp (hm_Esel.sub measurable_const))))
  have hSα_cov : S_α_of k_α ⊆ ⋃ q : (ℚ × ℚ) × (ℚ × ℚ), S_ball q := fun z hz => by
    have hdense : ∀ (v : ℝ × ℝ) {δ : ℝ}, 0 < δ → ∃ q : ℚ × ℚ, norm2 (v - ((q.1 : ℝ), (q.2 : ℝ))) ≤ δ := by
      intro v δ hδ
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show v.1 - δ / 2 < v.1 + δ / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show v.2 - δ / 2 < v.2 + δ / 2 by linarith)
      refine ⟨(q1, q2), ?_⟩
      have h1 : |v.1 - (q1 : ℝ)| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |v.2 - (q2 : ℝ)| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs1 : (v.1 - (q1 : ℝ)) ^ 2 ≤ (δ / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : (v.2 - (q2 : ℝ)) ^ 2 ≤ (δ / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      unfold norm2 normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hs1, hs2, hδ])).trans_eq (Real.sqrt_sq hδ.le)
    obtain ⟨qx, hqx⟩ := hdense (torusCanonLift z.2) hεx_pos
    obtain ⟨qE, hqE⟩ := hdense (E_sel z) (div_pos hη₀ two_pos)
    exact mem_iUnion.mpr ⟨(qx, qE), hz, hqx, hqE⟩
  have hex_q : ∃ q : (ℚ × ℚ) × (ℚ × ℚ), 0 < scheduleArea d (S_ball q) := by
    by_contra hall; push Not at hall
    exact hSα_pos.ne' (measure_mono_null hSα_cov (measure_iUnion_null fun q => le_antisymm (hall q) bot_le))
  obtain ⟨q_ball, hSball_pos⟩ := hex_q
  obtain ⟨z, hz_S, n, hn_ge, hn_per, hzn_S⟩ :=
    exists_poincare_return_meas (hSball_meas q_ball) hSball_pos hN₀
  let z_n := (scheduleMap A d)^[n] z
  have hz_P : z ∈ P.piece := hz_S.1.1.1.1.2
  have hz_X : z ∈ X := hz_S.1.1.1.1.1
  have hz_sh : z.1 = P.i₀ := P.hsh z hz_P
  have hzn_P : z_n ∈ P.piece := hzn_S.1.1.1.1.2
  obtain ⟨⟨z0', E₀_raw, Y₀_raw⟩, hT0_raw, hz0_eq⟩ := hz_S.1.1.1.2
  dsimp only at hz0_eq; rw [hz0_eq] at hT0_raw
  obtain ⟨⟨zn', En_raw, Yn_raw⟩, hTn_raw, hzn_eq⟩ := hzn_S.1.1.1.2
  dsimp only at hzn_eq; rw [hzn_eq] at hTn_raw
  obtain ⟨_, _, hT0⟩ := pesinTuple_collinear_dirs hχ₀ hC P hz_P hT0_raw
  obtain ⟨_, _, hTn⟩ := pesinTuple_collinear_dirs hχ₀ hC P hzn_P hTn_raw
  let E₀ := E_sel z; let Y₀ := Y_sel z; let E_n := E_sel z_n; let Y_n := Y_sel z_n
  have hE_col : det2 (unstableVelOf A d P.m' z) E₀ = 0 := by
    dsimp only [E₀, E_sel]; unfold det2; simp; ring
  have hY_col : det2 (normY (decodeIdx P.m) A d z) Y₀ = 0 := by
    dsimp only [Y₀, Y_sel]; unfold det2; simp; ring
  have hEn_close : norm2 (E_n - E₀) ≤ η₀ := by
    have hsp : E_n - E₀ = (E_n - ((q_ball.2.1 : ℝ), (q_ball.2.2 : ℝ))) +
        -(E₀ - ((q_ball.2.1 : ℝ), (q_ball.2.2 : ℝ))) := by abel
    have hneg : norm2 (-(E₀ - ((q_ball.2.1 : ℝ), (q_ball.2.2 : ℝ)))) =
        norm2 (E₀ - ((q_ball.2.1 : ℝ), (q_ball.2.2 : ℝ))) := by
      have h := norm2_smul' (-1 : ℝ) (E₀ - ((q_ball.2.1 : ℝ), (q_ball.2.2 : ℝ)))
      rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h
    rw [hsp]
    exact (norm2_add_le' _ _).trans (by rw [hneg]; linarith only [hzn_S.2.2, hz_S.2.2])
  have hproj_n : radianLiftProj (scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2)) = z_n.2 := by
    have hp := scheduleLiftIter_proj A d P.i₀ n (torusCanonLift z.2)
    rw [show (P.i₀, radianLiftProj (torusCanonLift z.2)) = z from
      Prod.ext hz_sh.symm (radianLiftProj_torusCanonLift z.2)] at hp
    exact (congrArg Prod.snd hp).symm
  have hk_ex : ∃ k_q k_p : ℤ,
      scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2) - (2 * Real.pi * k_q, 2 * Real.pi * k_p) =
        torusCanonLift z_n.2 := by
    have hpeq : radianLiftProj (scheduleLiftIter A d P.i₀.val n (torusCanonLift z.2)) =
        radianLiftProj (torusCanonLift z_n.2) := by rw [hproj_n, radianLiftProj_torusCanonLift]
    have h1 := congrArg Prod.fst hpeq; have h2 := congrArg Prod.snd hpeq
    dsimp only [radianLiftProj] at h1 h2; rw [QuotientAddGroup.eq] at h1 h2
    obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
    simp only [zsmul_eq_mul] at hk₁ hk₂
    exact ⟨-k₁, -k₂, by ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_neg] <;> linarith⟩
  obtain ⟨k_q, k_p, hk_eq⟩ := hk_ex
  let z_lift := torusCanonLift z.2
  let Δ : ℝ × ℝ := scheduleLiftIter A d P.i₀.val n z_lift - (2 * Real.pi * k_q, 2 * Real.pi * k_p) - z_lift
  have hΔ_le : norm2 Δ ≤ 2 * ε_x := by
    have hΔ_eq : Δ = torusCanonLift z_n.2 - torusCanonLift z.2 := by dsimp only [Δ, z_lift]; rw [hk_eq]
    rw [hΔ_eq]
    have hsp : torusCanonLift z_n.2 - torusCanonLift z.2 =
        (torusCanonLift z_n.2 - ((q_ball.1.1 : ℝ), (q_ball.1.2 : ℝ))) +
        -(torusCanonLift z.2 - ((q_ball.1.1 : ℝ), (q_ball.1.2 : ℝ))) := by abel
    have hneg : norm2 (-(torusCanonLift z.2 - ((q_ball.1.1 : ℝ), (q_ball.1.2 : ℝ)))) =
        norm2 (torusCanonLift z.2 - ((q_ball.1.1 : ℝ), (q_ball.1.2 : ℝ))) := by
      have h := norm2_smul' (-1 : ℝ) (torusCanonLift z.2 - ((q_ball.1.1 : ℝ), (q_ball.1.2 : ℝ)))
      rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h
    rw [hsp]
    exact (norm2_add_le' _ _).trans (by rw [hneg]; linarith only [hzn_S.2.1, hz_S.2.1])
  have hΔ_ρ₀ : norm2 Δ ≤ ρ₀ :=
    hΔ_le.trans (by have : ε_x ≤ ρ₀ / 4 := min_le_left _ _; linarith only [this, hρ₀])
  have hz_lift_eq : (P.i₀, radianLiftProj z_lift) = z :=
    Prod.ext hz_sh.symm (radianLiftProj_torusCanonLift z.2)
  have hT0' : ((P.i₀, radianLiftProj z_lift), E₀, Y₀) ∈ PesinTuple A d χ₀ (χ₀ / 40) C := by
    rw [hz_lift_eq]; exact hT0
  have hTn' : ((scheduleMap A d)^[n] (P.i₀, radianLiftProj z_lift), E_n, Y_n) ∈
      PesinTuple A d χ₀ (χ₀ / 40) C := by
    rw [hz_lift_eq]; exact hTn
  obtain ⟨branch, hbr_spec, _, hbr_lip, hQ0_bd, hQ_lip_full⟩ :=
    hbranch hn_ge hT0' hTn' hEn_close hΔ_ρ₀
  obtain ⟨φ, ψ, hφ0, hψ0, hφ_lip, hψ_lip, hφ_onU, hψ_onS⟩ :=
    hgraphs hz_P hz_S.1.2.1 hz_S.1.2.2 hT0.1 hT0.2.1 hT0.2.2.1 hE_col hY_col
  obtain ⟨C_fut, β_fut, hCf_pos, hβf_pos, hfut_dec⟩ :=
    projGamma_tail_decay_at hA hδf0_pos hδf0_le1 hBf_nn h4Bδ_f (P.hsub hz_P).1
      (hbf_bd z (P.hsub hz_P).1) (hΓf_bor z (P.hsub hz_P).1)
  obtain ⟨C_past, β_past, hCp_pos, hβp_pos, hpast_dec⟩ :=
    projGamma_tail_decay_at hA hδp0_pos hδp0_le1 hBp_nn h4Bδ_p (P.hsub hz_P).2
      (hbp_bd (scheduleRev d z) (P.hsub hz_P).2) (hΓp_bor (scheduleRev d z) (P.hsub hz_P).2)
  have hQ0_half : max |uCoord E₀ Y₀ (branch (0, 0) ⟨0, Nat.zero_lt_succ n⟩)|
      |sCoord E₀ Y₀ (branch (0, 0) ⟨n, Nat.lt_succ_self n⟩ + Δ)| ≤ (r_eff / 2) / 2 := by
    have hε_le : ε_x ≤ (r_eff / 2) / (8 * C_out) := min_le_right _ _
    calc _ ≤ C_out * norm2 Δ := hQ0_bd
      _ ≤ C_out * (2 * ε_x) := mul_le_mul_of_nonneg_left hΔ_le hCout.le
      _ ≤ C_out * (2 * ((r_eff / 2) / (8 * C_out))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_le zero_le_two) hCout.le
      _ = (r_eff / 2) / 4 := by field_simp [hCout.ne']; ring
      _ ≤ (r_eff / 2) / 2 := by linarith only [hreff_pos]
  have hret_good : ∀ m_ret : ℕ, 0 < m_ret →
      ∀ t ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
      ∀ s ∈ Icc (-(returnSubRadius P)) (returnSubRadius P),
      (scheduleMap A d)^[m_ret] (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) =
        (P.i₀, radianLiftProj (borelProjGamma A d P.m z s)) →
      (P.i₀, radianLiftProj (borelProjUnstable A d P.m' z t)) ∉ N := by
    intro m_ret hm_pos t ht s hs heq hmem
    have hz_not_bad : z ∉ Bad_ret := fun hb => hz_S.1.1.2 (hBad_sub hb)
    exact hz_not_bad (fun h => h hz_P m_ret hm_pos t ht s hs heq hmem)
  exact ⟨{
    P := P, χ₀ := χ₀, C := C, hχ₀ := hχ₀, hC := hC,
    z := z, hz_X := hz_X, hz_P := hz_P, hret_good := hret_good,
    E₀ := E₀, Y₀ := Y₀, E_n := E_n, Y_n := Y_n,
    n := n, hn_pos := hN₀.trans hn_ge, hn_per := hn_per,
    hE_col := hE_col, hY_col := hY_col, hTup0 := hT0, hTupn := hTn,
    k_q := k_q, k_p := k_p, r_eff := r_eff, hr_eff := hreff_pos,
    C_out := C_out, hC_out := hCout, branch := branch,
    hbranch_orb := fun p hp1 hp2 => (hbr_spec p (hp1.trans hreff_le_r0) (hp2.trans hreff_le_r0)).2.2.1,
    hbranch_coords := fun p hp1 hp2 =>
      let h := (hbr_spec p (hp1.trans hreff_le_r0) (hp2.trans hreff_le_r0)).2.2.2
      ⟨h.1, h.2⟩,
    hbranch_lip := fun p q hp1 hp2 hq1 hq2 =>
      hbr_lip p q (hp1.trans hreff_le_r0) (hp2.trans hreff_le_r0) (hq1.trans hreff_le_r0) (hq2.trans hreff_le_r0),
    hQ0_half := hQ0_half,
    hQ_lip := fun p q hp1 hp2 hq1 hq2 =>
      hQ_lip_full p q (hp1.trans hreff_le_r0) (hp2.trans hreff_le_r0) (hq1.trans hreff_le_r0) (hq2.trans hreff_le_r0),
    φ := φ, ψ := ψ, hφ0 := hφ0, hψ0 := hψ0,
    hφ_lip := fun u₁ u₂ hu₁ hu₂ => hφ_lip u₁ u₂ (hu₁.trans hreff_le_rg) (hu₂.trans hreff_le_rg),
    hψ_lip := fun s₁ s₂ hs₁ hs₂ => hψ_lip s₁ s₂ (hs₁.trans hreff_le_rg) (hs₂.trans hreff_le_rg),
    hφ_onU := fun u hu => hφ_onU u (hu.trans hreff_le_rg),
    hψ_onS := fun s hs => hψ_onS s (hs.trans hreff_le_rg),
    δ_f0 := δ_f0, δ_p0 := δ_p0, hδf0 := hδf0_pos, hδp0 := hδp0_pos,
    hδf0_le1 := hδf0_le1, hδp0_le1 := hδp0_le1,
    hbf_small := by
      have hb := hbf_bd z (P.hsub hz_P).1
      calc 4 * (|borelProjB (decodeIdx P.m) A d (decodePiece P.m).1 z| + 1) * δ_f0
          ≤ 4 * (B_f + 1) * δ_f0 := by nlinarith only [hb, hδf0_pos]
        _ ≤ 1 := h4Bδ_f,
    hbp_small := by
      have hb := hbp_bd (scheduleRev d z) (P.hsub hz_P).2
      calc 4 * (|borelProjB (decodeIdx P.m') A d (decodePiece P.m').1 (scheduleRev d z)| + 1) * δ_p0
          ≤ 4 * (B_p + 1) * δ_p0 := by nlinarith only [hb, hδp0_pos]
        _ ≤ 1 := h4Bδ_p,
    hreff_tail := hreff_le_tail,
    C_fut := C_fut, β_fut := β_fut, hCf := hCf_pos, hβf := hβf_pos, hfut_dec := hfut_dec,
    C_past := C_past, β_past := β_past, hCp := hCp_pos, hβp := hβp_pos, hpast_dec := hpast_dec }⟩

end SmallParameterStandardMap.Rigidity.R09
