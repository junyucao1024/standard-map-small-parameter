module

public import SmallParameterStandardMap.Excursions.OneStageReduction

@[expose] public section

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology Matrix

/-! ### 5. Iterative `⌈√N⌉`-stage segment transfer disk (`R06` Sec 2, L58–74) -/

section SegmentTransferDisk

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
variable {F : ReturnGeomFamily d_plus d_minus h_mult b C}

/-- Radius exponent constant `C_P` for the `⌈√N⌉`-stage segment transfer disk at decay order `P_nat`. -/
def segRadiusConst (P_nat : ℕ) : ℝ :=
  let K_c : ℕ := P_nat + 2
  let Q_nat : ℕ := P_nat + 4
  let A_exp : ℕ := Q_nat + K_c + 15
  (30 * (K_c : ℝ) + 3 * (A_exp : ℝ) + 30) + 1

/-- Probability constant `C'_P` for the `⌈√N⌉`-stage segment transfer disk at decay order `P_nat`. -/
def segProbConst (C₂ : ℝ) (P_nat : ℕ) : ℝ :=
  let K_c : ℕ := P_nat + 2
  C₂ + 61440 * ((K_c + 1 : ℕ) : ℝ) ^ 3

lemma SectionStageData.mp_goodOrb
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (t : ℤ) :
    MeasurePreserving (fun z => goodOrb F k z t) (F.sec k).prob (F.sec k).prob :=
  measurePreserving_goodOrb F S.returnMap_mp S.prob_goodCarrier
    (fun w hw => (S.good_germs w hw).1)
    (fun w hw => (S.good_germs w hw).2.1)
    (fun w hw => (S.good_germs w hw).2.2.1) t

lemma SectionStageData.prob_ne_top
    (_S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (X : Set Torus) :
    (F.sec k).prob X ≠ ⊤ := by
  have hlt_top_carr : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
    unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
  dsimp only [ReturnSection.prob]
  rw [Measure.smul_apply, smul_eq_mul]
  have hrest_le : (SmallParameterStandardMap.area.restrict (F.sec k).carrier) X ≤
      SmallParameterStandardMap.area (F.sec k).carrier :=
    (measure_mono (Set.subset_univ X)).trans_eq (Measure.restrict_apply_univ _)
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (F.sec k).area_pos.ne')
    (lt_of_le_of_lt hrest_le hlt_top_carr).ne

private lemma eucOpNorm_le_two_mul_of_entry_le
    {M : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hM : ∀ p q : Fin 2, |M p q| ≤ K) :
    eucOpNorm M ≤ 2 * K := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  change ‖L‖ ≤ 2 * K
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  let w : ℂ × ℂ := ((x.ofLp 0 : ℂ), (x.ofLp 1 : ℂ))
  have hw_norm : cNorm w = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold cNorm cNormSq
    congr 1
    rw [Fin.sum_univ_two]
    simp [w, Complex.norm_real]
  have hLx_norm : ‖L x‖ = cNorm (cMatApp (M.map Complex.ofReal) w) := by
    rw [EuclideanSpace.norm_eq]
    unfold cNorm cNormSq cMatApp
    congr 1
    rw [Fin.sum_univ_two]
    have h0 : (L x).ofLp 0 = M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1 := by
      simp [L, Matrix.toEuclideanLin]
    have h1 : (L x).ofLp 1 = M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1 := by
      simp [L, Matrix.toEuclideanLin]
    have hc0 : (M.map Complex.ofReal 0 0 * w.1 + M.map Complex.ofReal 0 1 * w.2) =
        (((L x).ofLp 0 : ℝ) : ℂ) := by
      rw [h0]; simp [w]
    have hc1 : (M.map Complex.ofReal 1 0 * w.1 + M.map Complex.ofReal 1 1 * w.2) =
        (((L x).ofLp 1 : ℝ) : ℂ) := by
      rw [h1]; simp [w]
    rw [hc0, hc1, Complex.norm_real, Complex.norm_real]
  rw [hLx_norm, ← hw_norm]
  exact cNorm_cMatApp_le hK0
    (fun p q => by simpa [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs] using hM p q) w

private lemma exists_three_halves_bin {M : ℝ} (h1 : 1 ≤ M) :
    ∀ B : ℕ, M < (3 / 2 : ℝ) ^ B →
      ∃ m ∈ Finset.range B, (3 / 2 : ℝ) ^ m ≤ M ∧ M < (3 / 2 : ℝ) ^ (m + 1) := by
  intro B
  induction B with
  | zero =>
    intro hlt
    rw [pow_zero] at hlt
    linarith
  | succ B ih =>
    intro hlt
    by_cases hge : (3 / 2 : ℝ) ^ B ≤ M
    · exact ⟨B, Finset.mem_range.mpr (Nat.lt_succ_self B), hge, hlt⟩
    · push Not at hge
      obtain ⟨m, hm_in, hm1, hm2⟩ := ih hge
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm_in)), hm1, hm2⟩

lemma SectionStageData.eucOpNorm_transferMat_le_pow
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} (hz : z ∈ F.goodCarrier k)
    {t₁ t₂ a : ℤ} (h₁ : t₁ ≤ a) (h₂ : a ≤ t₂)
    {B_max : ℝ} (hB2 : 2 ≤ B_max)
    (hB : ∀ j : ℤ, t₁ ≤ j → j < t₂ → (F.sec k).stepBound (goodOrb F k z j) ≤ B_max)
    {i : ℤ} (hi : i ∈ Finset.Icc t₁ t₂) :
    eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) ≤
      2 * (2 * B_max) ^ (t₂ - t₁).toNat := by
  let N : ℕ := (t₂ - t₁).toNat
  let R_tiny : ℝ := (10 * B_max ^ 2 * (2 * B_max) ^ N)⁻¹
  have hR_pos : 0 < R_tiny := by dsimp only [R_tiny]; positivity
  have hv0 : S.HasValidContinuation z a a a R_tiny :=
    ⟨hz, le_rfl, le_rfl, hR_pos, fun _ hj1 hj2 => (by omega)⟩
  have hsmall : 2 * (1 : ℝ) * R_tiny * (2 * B_max) ^ N ≤ (5 * B_max ^ 2)⁻¹ := by
    dsimp only [R_tiny]
    have hB_ne : B_max ≠ 0 := by linarith
    have hP_ne : (2 * B_max) ^ N ≠ 0 := (pow_pos (by linarith) N).ne'
    have heq : 2 * (1 : ℝ) * (10 * B_max ^ 2 * (2 * B_max) ^ N)⁻¹ * (2 * B_max) ^ N =
        (5 * B_max ^ 2)⁻¹ := by
      field_simp [hB_ne, hP_ne]
      ring
    exact heq.le
  have hv_ext := S.extend_validContinuation hv0 h₁ h₂ hB2 zero_le_one hB
    (fun ζ _ => by rw [S.orbitPhi_start]; linarith [cNorm_nonneg ζ])
    (fun ζ _ => by rw [S.orbitPhi_start]; linarith [cNorm_nonneg ζ])
    hsmall
  have hL_eq : max t₁ (a - (N : ℤ)) = t₁ := by dsimp only [N]; omega
  have hR_eq : min t₂ (a + (N : ℤ)) = t₂ := by dsimp only [N]; omega
  rw [hL_eq, hR_eq] at hv_ext
  refine eucOpNorm_le_two_mul_of_entry_le (by positivity) fun p q => ?_
  have h0_eq : S.orbitDPhi z a i (0, 0) p q =
      ((transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) p q : ℂ) := by
    rw [((S.validContinuation_props hv_ext).1 i hi).2.2.2.2.2]; rfl
  have heb := S.orbitDPhi_entry_le_pow hv_ext hB2 hB i hi (0, 0) (zero_mem_cBall hR_pos) p q
  rwa [h0_eq, Complex.norm_real, Real.norm_eq_abs] at heb

/-- **Segment Analytic Transfer Disk Along Area Segments (`R06`, Sec 2, L58–74)**:
For any polynomial decay order `P_nat : ℕ` and any segment `[t₁, t₂]` of length
`N = (t₂ - t₁).toNat ≥ 2`, there is a measurable exceptional set `BadSeg ⊆ F.goodCarrier k` with
`((F.sec k).prob BadSeg).toReal ≤ segProbConst C₂ P_nat * N^{-P_nat}` outside which every
`z ∈ F.goodCarrier k \ BadSeg` and every anchor `a ∈ [t₁, t₂]` has a valid analytic continuation
across `[t₁, t₂]` on `cBall (r_seg / M_a)` (`r_seg = exp(-segRadiusConst P_nat * √N log N)`) with
relative linear derivative variation `(1 / 10) * eucOpNorm T_{a, i} * (M_a * cNorm ζ / r_seg)`. -/
theorem SectionStageData.exists_measurable_segment_transfer_disk
    (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (P_nat : ℕ) {t₁ t₂ : ℤ} (hN : 2 ≤ (t₂ - t₁).toNat) :
    let N : ℕ := (t₂ - t₁).toNat
    ∃ BadSeg : Set Torus,
      MeasurableSet BadSeg ∧
      BadSeg ⊆ F.goodCarrier k ∧
      ((F.sec k).prob BadSeg).toReal ≤ segProbConst C₂ P_nat * ((N : ℝ) ^ P_nat)⁻¹ ∧
      ∀ z ∈ F.goodCarrier k \ BadSeg,
        ∀ (a : ℤ) (ha : a ∈ Finset.Icc t₁ t₂),
          let I_seg : Finset ℤ := Finset.Icc t₁ t₂
          let h_ne : I_seg.Nonempty := ⟨a, ha⟩
          let M_a : ℝ := Finset.sup' I_seg h_ne
            (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i))
          let r_seg : ℝ := Real.exp (-segRadiusConst P_nat * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
          S.HasValidContinuation z a t₁ t₂ (r_seg / M_a) ∧
          (∀ i ∈ I_seg, ∀ ζ ∈ cBall (r_seg / M_a),
            let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
            ∀ p q : Fin 2,
              ‖S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ)‖ ≤
                (1 / 10 : ℝ) * eucOpNorm T_ai * (M_a * cNorm ζ / r_seg)) := by
  classical
  intro N
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let K_c : ℕ := P_nat + 2
  let Q_nat : ℕ := P_nat + 4
  let A_exp : ℕ := Q_nat + K_c + 15
  have hKc : 2 ≤ K_c := by dsimp only [K_c]; omega
  have hA : 2 ≤ A_exp := by dsimp only [A_exp]; omega
  let B_max : ℝ := (N : ℝ) ^ K_c
  have hB2 : 2 ≤ B_max := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ K_c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (N : ℝ) ^ K_c := pow_le_pow_left₀ (by norm_num) hN_ge2 K_c
  -- Step 1: Segment step-bound tail event `StepBad`
  let StepBadJ (j : ℤ) : Set Torus :=
    F.goodCarrier k ∩ { z : Torus | B_max < (F.sec k).stepBound (goodOrb F k z j) }
  let StepBad : Set Torus := ⋃ j ∈ Finset.Ico t₁ t₂, StepBadJ j
  have hStepBadJ_meas : ∀ j : ℤ, MeasurableSet (StepBadJ j) := fun j =>
    (F.measurable_goodCarrier k).inter
      (measurableSet_lt measurable_const
        ((F.sec k).measurable_stepBound.comp (S.mp_goodOrb j).measurable))
  have hStepBad_meas : MeasurableSet StepBad :=
    Finset.measurableSet_biUnion (Finset.Ico t₁ t₂) (fun j _ => hStepBadJ_meas j)
  have hStepBad_sub : StepBad ⊆ F.goodCarrier k :=
    Set.iUnion₂_subset (fun _ _ => Set.inter_subset_left)
  have hStepBadJ_prob : ∀ j : ℤ, ((F.sec k).prob (StepBadJ j)).toReal ≤ C₂ * (B_max)⁻¹ := by
    intro j
    let RawTail : Set Torus := { w : Torus | B_max < (F.sec k).stepBound w }
    have hRaw_meas : MeasurableSet RawTail :=
      measurableSet_lt measurable_const (F.sec k).measurable_stepBound
    have hsub_pre : StepBadJ j ⊆ (fun z => goodOrb F k z j) ⁻¹' RawTail :=
      fun _ hz => hz.2
    have hprob_pre : ((F.sec k).prob (StepBadJ j)).toReal ≤ ((F.sec k).prob RawTail).toReal := by
      calc ((F.sec k).prob (StepBadJ j)).toReal
          ≤ ((F.sec k).prob ((fun z => goodOrb F k z j) ⁻¹' RawTail)).toReal :=
            ENNReal.toReal_mono (S.prob_ne_top _) (measure_mono hsub_pre)
        _ = ((F.sec k).prob RawTail).toReal := by
            rw [(S.mp_goodOrb j).measure_preimage hRaw_meas.nullMeasurableSet]
    let u_log : ℝ := (K_c : ℝ) * Real.log (N : ℝ)
    have hu_nn : 0 ≤ u_log :=
      mul_nonneg (Nat.cast_nonneg K_c) (Real.log_nonneg (by linarith))
    have hRaw_sub : RawTail ⊆ { w : Torus | u_log < Real.log ((F.sec k).stepBound w) } := by
      intro w hw
      change B_max < (F.sec k).stepBound w at hw
      change u_log < Real.log ((F.sec k).stepBound w)
      have hlog := Real.log_lt_log (by linarith : (0 : ℝ) < B_max) hw
      dsimp only [B_max] at hlog
      rwa [Real.log_pow] at hlog
    have htail := S.stepBound_log_tail u_log hu_nn
    have hexp_u : Real.exp (-u_log) = B_max⁻¹ := by
      dsimp only [u_log, B_max]
      rw [show -((K_c : ℝ) * Real.log (N : ℝ)) = -Real.log ((N : ℝ) ^ K_c) by
        rw [Real.log_pow]]
      rw [Real.exp_neg, Real.exp_log (pow_pos hN_pos K_c)]
    rw [hexp_u] at htail
    exact hprob_pre.trans
      ((ENNReal.toReal_mono (S.prob_ne_top _) (measure_mono hRaw_sub)).trans htail)
  have hStepBad_prob : ((F.sec k).prob StepBad).toReal ≤ C₂ * ((N : ℝ) ^ P_nat)⁻¹ := by
    have hsum_enn : (F.sec k).prob StepBad ≤ ∑ j ∈ Finset.Ico t₁ t₂, (F.sec k).prob (StepBadJ j) :=
      measure_biUnion_finset_le (Finset.Ico t₁ t₂) StepBadJ
    have hfin : (∑ j ∈ Finset.Ico t₁ t₂, (F.sec k).prob (StepBadJ j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun j _ => S.prob_ne_top _)
    have hcard : (Finset.Ico t₁ t₂).card = N := Int.card_Ico t₁ t₂
    calc ((F.sec k).prob StepBad).toReal
        ≤ (∑ j ∈ Finset.Ico t₁ t₂, (F.sec k).prob (StepBadJ j)).toReal :=
          ENNReal.toReal_mono hfin hsum_enn
      _ = ∑ j ∈ Finset.Ico t₁ t₂, ((F.sec k).prob (StepBadJ j)).toReal :=
          ENNReal.toReal_sum (fun j _ => S.prob_ne_top _)
      _ ≤ ∑ _j ∈ Finset.Ico t₁ t₂, (C₂ * B_max⁻¹) :=
          Finset.sum_le_sum (fun j _ => hStepBadJ_prob j)
      _ = (N : ℝ) * (C₂ * B_max⁻¹) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = C₂ * ((N : ℝ) ^ P_nat)⁻¹ * (N : ℝ)⁻¹ := by
          dsimp only [B_max, K_c]
          have hsplit : (N : ℝ) ^ (P_nat + 2) = (N : ℝ) ^ P_nat * (N : ℝ) * (N : ℝ) := by
            rw [pow_succ, pow_succ]
          rw [hsplit]
          have hNP_ne : (N : ℝ) ^ P_nat ≠ 0 := (pow_pos hN_pos P_nat).ne'
          field_simp [hNP_ne, hN_pos.ne']
      _ ≤ C₂ * ((N : ℝ) ^ P_nat)⁻¹ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by have := S.hC₂_pos; positivity)
          exact inv_le_one_of_one_le₀ (by linarith)
      _ = C₂ * ((N : ℝ) ^ P_nat)⁻¹ := mul_one _
  -- Step 2: `b_stg = ⌈√N⌉`-stage radius reduction per anchor `a ∈ [t₁, t₂]` and `(3/2)`-adic bin
  let b_stg : ℕ := Nat.ceil (Real.sqrt (N : ℝ))
  have hb_ge1 : 1 ≤ b_stg := by
    dsimp only [b_stg]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hN_pos)).ne'
  have hb_le_N : b_stg ≤ N := by
    dsimp only [b_stg]
    rw [Nat.ceil_le]
    have hsq_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hN_pos.le] at hsq_le
  have hb_sq_ge : N ≤ b_stg * b_stg := by
    have h1 : Real.sqrt (N : ℝ) ≤ (b_stg : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (b_stg : ℝ) * (b_stg : ℝ) := by
      calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hN_pos.le).symm
        _ ≤ (b_stg : ℝ) * (b_stg : ℝ) :=
            mul_le_mul h1 h1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast h2
  let B_bins : ℕ := 2 * ((K_c + 1) * N ^ 2 + 1)
  let I_seg : Finset ℤ := Finset.Icc t₁ t₂
  let M_of (z : Torus) (a : ℤ) (ha : a ∈ I_seg) : ℝ :=
    Finset.sup' I_seg ⟨a, ha⟩
      (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i))
  let L_of (a : ℤ) (s : ℕ) : ℤ := max t₁ (a - (s : ℤ) * (b_stg : ℤ))
  let R_idx_of (a : ℤ) (s : ℕ) : ℤ := min t₂ (a + (s : ℤ) * (b_stg : ℤ))
  let R0_of (m_bin : ℕ) : ℝ :=
    ((3 / 2 : ℝ) ^ (m_bin + 1))⁻¹ * (N : ℝ) ^ (-(10 * (K_c : ℝ) * (b_stg : ℝ)))
  let R_of (m_bin s : ℕ) : ℝ :=
    R0_of m_bin * ((N : ℝ) ^ (-(A_exp : ℝ)) / 1000) ^ s
  have hR0_eq_nat : ∀ m_bin : ℕ,
      R0_of m_bin = ((3 / 2 : ℝ) ^ (m_bin + 1))⁻¹ * ((N : ℝ) ^ (10 * K_c * b_stg))⁻¹ := by
    intro m_bin
    dsimp only [R0_of]
    congr 1
    have hcast : -(10 * (K_c : ℝ) * (b_stg : ℝ)) = -((10 * K_c * b_stg : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
  have hR_step : ∀ m_bin s : ℕ,
      R_of m_bin (s + 1) = R_of m_bin s / (1000 * (N : ℝ) ^ A_exp) := by
    intro m_bin s
    dsimp only [R_of]
    rw [pow_succ, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    have hNA_ne : (N : ℝ) ^ A_exp ≠ 0 := (pow_pos hN_pos A_exp).ne'
    field_simp [hNA_ne]
  have hR_pos_le1 : ∀ m_bin s : ℕ, 0 < R_of m_bin s ∧ R_of m_bin s ≤ 1 := by
    intro m_bin s
    have hR0_pos : 0 < R0_of m_bin := by rw [hR0_eq_nat]; positivity
    have hR0_le1 : R0_of m_bin ≤ 1 := by
      rw [hR0_eq_nat]
      have h1 : ((3 / 2 : ℝ) ^ (m_bin + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have h2 : ((N : ℝ) ^ (10 * K_c * b_stg))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      nlinarith [inv_nonneg.mpr (pow_nonneg hN_pos.le (10 * K_c * b_stg))]
    have hfac_pos : 0 < (N : ℝ) ^ (-(A_exp : ℝ)) / 1000 :=
      div_pos (Real.rpow_pos_of_pos hN_pos _) (by norm_num)
    have hfac_le1 : (N : ℝ) ^ (-(A_exp : ℝ)) / 1000 ≤ 1 := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      have h1 : ((N : ℝ) ^ A_exp)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      linarith
    refine ⟨by dsimp only [R_of]; exact mul_pos hR0_pos (pow_pos hfac_pos s), ?_⟩
    dsimp only [R_of]
    calc R0_of m_bin * ((N : ℝ) ^ (-(A_exp : ℝ)) / 1000) ^ s
        ≤ 1 * 1 := mul_le_mul hR0_le1 (pow_le_one₀ hfac_pos.le hfac_le1)
          (pow_nonneg hfac_pos.le s) zero_le_one
      _ = 1 := mul_one 1
  have hsmall_ext : ∀ m_bin s : ℕ,
      2 * ((3 / 2 : ℝ) ^ (m_bin + 1)) * R_of m_bin s * (2 * B_max) ^ b_stg ≤
        (5 * B_max ^ 2)⁻¹ := by
    intro m_bin s
    have hR_le_R0 : R_of m_bin s ≤ R0_of m_bin := by
      dsimp only [R_of]
      have hfac_pos : 0 ≤ (N : ℝ) ^ (-(A_exp : ℝ)) / 1000 :=
        div_nonneg (Real.rpow_nonneg hN_pos.le _) (by norm_num)
      have hfac_le1 : (N : ℝ) ^ (-(A_exp : ℝ)) / 1000 ≤ 1 := by
        rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast]
        have h1 : ((N : ℝ) ^ A_exp)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        linarith
      have hR0_nn : 0 ≤ R0_of m_bin := by rw [hR0_eq_nat]; positivity
      calc R0_of m_bin * ((N : ℝ) ^ (-(A_exp : ℝ)) / 1000) ^ s
          ≤ R0_of m_bin * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ hfac_pos hfac_le1) hR0_nn
        _ = R0_of m_bin := mul_one _
    have h1 : 2 * ((3 / 2 : ℝ) ^ (m_bin + 1)) * R_of m_bin s * (2 * B_max) ^ b_stg ≤
        2 * ((3 / 2 : ℝ) ^ (m_bin + 1)) * R0_of m_bin * (2 * B_max) ^ b_stg := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hR_le_R0 (by positivity)
    refine h1.trans ?_
    rw [hR0_eq_nat]
    have hm_ne : (3 / 2 : ℝ) ^ (m_bin + 1) ≠ 0 := by positivity
    have hcancel : 2 * (3 / 2 : ℝ) ^ (m_bin + 1) *
        (((3 / 2 : ℝ) ^ (m_bin + 1))⁻¹ * ((N : ℝ) ^ (10 * K_c * b_stg))⁻¹) *
        (2 * B_max) ^ b_stg =
        (2 * (2 * B_max) ^ b_stg) / (N : ℝ) ^ (10 * K_c * b_stg) := by
      field_simp [hm_ne]
    rw [hcancel, ← one_div, div_le_div_iff₀ (pow_pos hN_pos _) (by positivity), one_mul]
    have h10_le : 10 * B_max ^ 2 ≤ (N : ℝ) ^ (4 * K_c) := by
      dsimp only [B_max]
      have h10_N : (10 : ℝ) ≤ (N : ℝ) ^ (2 * K_c) := by
        have h4 : 4 ≤ 2 * K_c := by omega
        calc (10 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * K_c) := pow_le_pow_right₀ (by norm_num) h4
          _ ≤ (N : ℝ) ^ (2 * K_c) := pow_le_pow_left₀ (by norm_num) hN_ge2 _
      calc 10 * ((N : ℝ) ^ K_c) ^ 2
          ≤ (N : ℝ) ^ (2 * K_c) * ((N : ℝ) ^ K_c) ^ 2 :=
            mul_le_mul_of_nonneg_right h10_N (by positivity)
        _ = (N : ℝ) ^ (4 * K_c) := by
            rw [← pow_mul, ← pow_add, show 2 * K_c + K_c * 2 = 4 * K_c by omega]
    have h2B_le : (2 * B_max) ^ b_stg ≤ (N : ℝ) ^ (2 * K_c * b_stg) := by
      dsimp only [B_max]
      have h2_le : 2 * (N : ℝ) ^ K_c ≤ (N : ℝ) ^ (2 * K_c) := by
        calc 2 * (N : ℝ) ^ K_c
            ≤ (N : ℝ) ^ K_c * (N : ℝ) ^ K_c :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (N : ℝ) ^ (2 * K_c) := by rw [← pow_add, two_mul]
      calc (2 * (N : ℝ) ^ K_c) ^ b_stg
          ≤ ((N : ℝ) ^ (2 * K_c)) ^ b_stg := pow_le_pow_left₀ (by positivity) h2_le b_stg
        _ = (N : ℝ) ^ (2 * K_c * b_stg) := (pow_mul (N : ℝ) (2 * K_c) b_stg).symm
    have hexp_le : 4 * K_c + 2 * K_c * b_stg ≤ 10 * K_c * b_stg := by
      calc 4 * K_c + 2 * K_c * b_stg
          ≤ 4 * K_c * b_stg + 2 * K_c * b_stg :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right (4 * K_c) hb_ge1) _
        _ = 6 * K_c * b_stg := by ring
        _ ≤ 10 * K_c * b_stg :=
            Nat.mul_le_mul_right b_stg (Nat.mul_le_mul_right K_c (by norm_num))
    calc 2 * (2 * B_max) ^ b_stg * (5 * B_max ^ 2)
        = (10 * B_max ^ 2) * (2 * B_max) ^ b_stg := by ring
      _ ≤ (N : ℝ) ^ (4 * K_c) * (N : ℝ) ^ (2 * K_c * b_stg) :=
          mul_le_mul h10_le h2B_le (by positivity) (by positivity)
      _ = (N : ℝ) ^ (4 * K_c + 2 * K_c * b_stg) := (pow_add _ _ _).symm
      _ ≤ (N : ℝ) ^ (10 * K_c * b_stg) := pow_le_pow_right₀ (by linarith) hexp_le
  -- Inductive `b_stg`-stage construction for fixed `(a, ha, m_bin)`
  have hbin_stages : ∀ (a : ℤ) (ha : a ∈ I_seg) (m_bin : ℕ) (s : ℕ), s ≤ b_stg →
      ∃ RemS : Set Torus,
        MeasurableSet RemS ∧
        RemS ⊆ F.goodCarrier k ∧
        ((F.sec k).prob RemS).toReal ≤
          (s : ℝ) * (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹) ∧
        ∀ z ∈ F.goodCarrier k \ (StepBad ∪ RemS),
          M_of z a ha ≤ (3 / 2 : ℝ) ^ (m_bin + 1) →
            S.HasValidContinuation z a (L_of a s) (R_idx_of a s) (R_of m_bin s) ∧
            (∀ i ∈ Finset.Icc (L_of a s) (R_idx_of a s),
              ∀ ζ : ℂ × ℂ, cNorm ζ ≤ R_of m_bin s → ∀ p q : Fin 2,
                let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
                ‖S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ)‖ ≤
                  (1 / 25 : ℝ) * eucOpNorm T_ai) ∧
            (∀ i ∈ Finset.Icc (L_of a s) (R_idx_of a s),
              ∀ ζ ∈ cBall (R_of m_bin s),
                cNorm (S.orbitPhi z a i ζ) ≤
                  2 * ((3 / 2 : ℝ) ^ (m_bin + 1)) * cNorm ζ) := by
    intro a ha m_bin s
    have ha_bounds : t₁ ≤ a ∧ a ≤ t₂ := Finset.mem_Icc.mp ha
    induction s with
    | zero =>
      intro _
      refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp, ?_⟩
      intro z hz _hM
      have hz_good : z ∈ F.goodCarrier k := hz.1
      have hL0 : L_of a 0 = a := by dsimp only [L_of]; omega
      have hR0 : R_idx_of a 0 = a := by dsimp only [R_idx_of]; omega
      rw [hL0, hR0]
      refine ⟨⟨hz_good, le_rfl, le_rfl, (hR_pos_le1 m_bin 0).1, fun _ h1 h2 => (by omega)⟩,
        ?_, ?_⟩
      · intro i hi ζ _hζ p q T_ai
        have hia : i = a := by rw [Finset.mem_Icc] at hi; omega
        subst hia
        have hfun : S.orbitPhi z i i = id := funext (S.orbitPhi_start z i)
        have hD : S.orbitDPhi z i i ζ = 1 := by
          unfold SectionStageData.orbitDPhi
          rw [hfun, (hasFDerivAt_id ζ).fderiv, cLinMat_id]
        have hT : T_ai = 1 := by
          dsimp only [T_ai, transferMat]
          simp [forwardTransfer]
        have hT_ge1 : 1 ≤ eucOpNorm T_ai := by
          apply one_le_eucOpNorm_of_det_abs_ge_one
          rw [hT, Matrix.det_one, abs_one]
        rw [hD, hT]
        have hsub0 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) p q -
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) p q : ℝ) : ℂ)) = 0 := by
          fin_cases p <;> fin_cases q <;> simp
        rw [hsub0, norm_zero]
        exact mul_nonneg (by norm_num) (norm_nonneg _)
      · intro i hi ζ _hζ
        have hia : i = a := by rw [Finset.mem_Icc] at hi; omega
        subst hia
        rw [S.orbitPhi_start]
        have h1 : (1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ (m_bin + 1) := by
          have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (m_bin + 1) := one_le_pow₀ (by norm_num)
          linarith
        nlinarith [cNorm_nonneg ζ]
    | succ s ih =>
      intro hs_le
      obtain ⟨RemPrev, hPrev_meas, hPrev_sub, hPrev_prob, hPrev_spec⟩ := ih (by omega)
      let L_next := L_of a (s + 1)
      let R_next_idx := R_idx_of a (s + 1)
      have hmul_sb : (((s + 1 : ℕ) : ℤ) * (b_stg : ℤ)) = (s : ℤ) * (b_stg : ℤ) + (b_stg : ℤ) := by
        push_cast; ring
      have hL_rel : L_next = max t₁ (L_of a s - (b_stg : ℤ)) := by
        dsimp only [L_next, L_of]; rw [hmul_sb]; omega
      have hR_rel : R_next_idx = min t₂ (R_idx_of a s + (b_stg : ℤ)) := by
        dsimp only [R_next_idx, R_idx_of]; rw [hmul_sb]; omega
      have hLa_next : L_next ≤ a := by
        dsimp only [L_next, L_of]
        exact max_le ha_bounds.1 (by nlinarith)
      have haR_next : a ≤ R_next_idx := by
        dsimp only [R_next_idx, R_idx_of]
        exact le_min ha_bounds.2 (by nlinarith)
      have hseg_len_next : (R_next_idx - L_next).toNat ≤ N := by
        dsimp only [R_next_idx, L_next, R_idx_of, L_of, N]; omega
      let AdmNext : Torus → Prop := fun z =>
        z ∈ F.goodCarrier k \ (StepBad ∪ RemPrev) ∧
        M_of z a ha ≤ (3 / 2 : ℝ) ^ (m_bin + 1)
      have hAdm_step : ∀ z, AdmNext z →
          ∀ j : ℤ, t₁ ≤ j → j < t₂ → (F.sec k).stepBound (goodOrb F k z j) ≤ B_max := by
        intro z hz j hj1 hj2
        by_contra hgt
        push Not at hgt
        exact hz.1.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩,
          ⟨hz.1.1, hgt⟩⟩))
      have hAdm_valid : ∀ z, AdmNext z →
          S.HasValidContinuation z a L_next R_next_idx (R_of m_bin s) := by
        intro z hz
        obtain ⟨hv_s, _, hphi_s⟩ := hPrev_spec z hz.1 hz.2
        have hLs_in : L_of a s ∈ Finset.Icc (L_of a s) (R_idx_of a s) :=
          Finset.mem_Icc.mpr ⟨le_rfl, hv_s.2.1.trans hv_s.2.2.1⟩
        have hRs_in : R_idx_of a s ∈ Finset.Icc (L_of a s) (R_idx_of a s) :=
          Finset.mem_Icc.mpr ⟨hv_s.2.1.trans hv_s.2.2.1, le_rfl⟩
        rw [hL_rel, hR_rel]
        exact S.extend_validContinuation hv_s (le_max_left _ _) (min_le_left _ _)
          hB2 (by positivity) (hAdm_step z hz)
          (hphi_s (L_of a s) hLs_in) (hphi_s (R_idx_of a s) hRs_in)
          (hsmall_ext m_bin s)
      obtain ⟨RemStep, hStep_meas, hStep_sub, hStep_prob, hStep_spec⟩ :=
        S.one_stage_radius_reduction hN hKc Q_nat hLa_next haR_next hseg_len_next
          (hR_pos_le1 m_bin s).1 (hR_pos_le1 m_bin s).2 AdmNext hAdm_valid
          (fun z hz j hLj hjR => hAdm_step z hz j ((le_max_left _ _).trans hLj)
            (lt_of_lt_of_le hjR (min_le_left _ _)))
      refine ⟨RemPrev ∪ RemStep, hPrev_meas.union hStep_meas,
        Set.union_subset hPrev_sub hStep_sub, ?_, ?_⟩
      · have hu_le : (F.sec k).prob (RemPrev ∪ RemStep) ≤
            (F.sec k).prob RemPrev + (F.sec k).prob RemStep := measure_union_le _ _
        have hfin_u : (F.sec k).prob RemPrev + (F.sec k).prob RemStep ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨S.prob_ne_top _, S.prob_ne_top _⟩
        calc ((F.sec k).prob (RemPrev ∪ RemStep)).toReal
            ≤ ((F.sec k).prob RemPrev + (F.sec k).prob RemStep).toReal :=
              ENNReal.toReal_mono hfin_u hu_le
          _ = ((F.sec k).prob RemPrev).toReal + ((F.sec k).prob RemStep).toReal :=
              ENNReal.toReal_add (S.prob_ne_top _) (S.prob_ne_top _)
          _ ≤ (s : ℝ) * (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹) +
                7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹ :=
              add_le_add hPrev_prob hStep_prob
          _ = ((s + 1 : ℕ) : ℝ) * (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹) := by
              push_cast; ring
      · intro z hz hM
        have hz_adm : AdmNext z :=
          ⟨⟨hz.1, fun h => hz.2 (h.elim Or.inl (fun hr => Or.inr (Or.inl hr)))⟩, hM⟩
        have hz_not_step : z ∉ RemStep := fun hs => hz.2 (Or.inr (Or.inr hs))
        have hv_big := hAdm_valid z hz_adm
        have hR_le_prev : R_of m_bin (s + 1) ≤ R_of m_bin s := by
          rw [hR_step]
          exact div_le_self (hR_pos_le1 m_bin s).1.le
            (by have : (1 : ℝ) ≤ (N : ℝ) ^ A_exp := one_le_pow₀ (by linarith); linarith)
        have hv_small : S.HasValidContinuation z a L_next R_next_idx (R_of m_bin (s + 1)) := by
          obtain ⟨hz_g, h1, h2, _, hmarg⟩ := hv_big
          exact ⟨hz_g, h1, h2, (hR_pos_le1 m_bin (s + 1)).1,
            fun i hi1 hi2 ζ hζ => hmarg i hi1 hi2 ζ
              (cBall_mono (hR_pos_le1 m_bin (s + 1)).1.le hR_le_prev hζ)⟩
        obtain ⟨hder_next, hphi_next⟩ := hStep_spec hz_adm hz_not_step
        rw [← hR_step m_bin s] at hder_next hphi_next
        refine ⟨hv_small, hder_next, fun i hi ζ hζ => ?_⟩
        have hi_seg : i ∈ I_seg := by
          rw [Finset.mem_Icc] at hi ⊢
          exact ⟨(le_max_left _ _).trans hi.1, hi.2.trans (min_le_left _ _)⟩
        have hT_le_M : eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) ≤
            (3 / 2 : ℝ) ^ (m_bin + 1) :=
          (Finset.le_sup' (f := fun j =>
            eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a j)) hi_seg).trans hM
        exact (hphi_next i hi ζ hζ).trans
          (mul_le_mul_of_nonneg_right (by linarith) (cNorm_nonneg ζ))
  -- Step 3: Union `RemS` at `s = b_stg` across all `a ∈ I_seg` and `m_bin ∈ Finset.range B_bins`
  let RemAM (a : ℤ) (m_bin : ℕ) : Set Torus :=
    if ha : a ∈ I_seg then Classical.choose (hbin_stages a ha m_bin b_stg le_rfl) else ∅
  let BadSeg : Set Torus :=
    StepBad ∪ ⋃ a ∈ I_seg, ⋃ m_bin ∈ Finset.range B_bins, RemAM a m_bin
  have hRemAM_meas : ∀ a ∈ I_seg, ∀ m_bin : ℕ, MeasurableSet (RemAM a m_bin) := by
    intro a ha m_bin
    dsimp only [RemAM]; split_ifs
    exact (Classical.choose_spec (hbin_stages a ha m_bin b_stg le_rfl)).1
  have hRemAM_sub : ∀ a ∈ I_seg, ∀ m_bin : ℕ, RemAM a m_bin ⊆ F.goodCarrier k := by
    intro a ha m_bin
    dsimp only [RemAM]; split_ifs
    exact (Classical.choose_spec (hbin_stages a ha m_bin b_stg le_rfl)).2.1
  have hRemAM_prob : ∀ a ∈ I_seg, ∀ m_bin : ℕ,
      ((F.sec k).prob (RemAM a m_bin)).toReal ≤
        (b_stg : ℝ) * (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹) := by
    intro a ha m_bin
    dsimp only [RemAM]; split_ifs
    exact (Classical.choose_spec (hbin_stages a ha m_bin b_stg le_rfl)).2.2.1
  have hBad_meas : MeasurableSet BadSeg :=
    hStepBad_meas.union (Finset.measurableSet_biUnion I_seg (fun a ha =>
      Finset.measurableSet_biUnion (Finset.range B_bins) (fun m_bin _ => hRemAM_meas a ha m_bin)))
  have hBad_sub : BadSeg ⊆ F.goodCarrier k :=
    Set.union_subset hStepBad_sub (Set.iUnion₂_subset (fun a ha =>
      Set.iUnion₂_subset (fun m_bin _ => hRemAM_sub a ha m_bin)))
  have hBad_prob : ((F.sec k).prob BadSeg).toReal ≤ segProbConst C₂ P_nat * ((N : ℝ) ^ P_nat)⁻¹ := by
    let BigU : Set Torus := ⋃ a ∈ I_seg, ⋃ m_bin ∈ Finset.range B_bins, RemAM a m_bin
    have hBigU_enn : (F.sec k).prob BigU ≤
        ∑ a ∈ I_seg, ∑ m_bin ∈ Finset.range B_bins, (F.sec k).prob (RemAM a m_bin) :=
      (measure_biUnion_finset_le I_seg _).trans
        (Finset.sum_le_sum (fun a _ => measure_biUnion_finset_le (Finset.range B_bins) _))
    have hBigU_fin : (∑ a ∈ I_seg, ∑ m_bin ∈ Finset.range B_bins,
        (F.sec k).prob (RemAM a m_bin)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun a _ => ENNReal.sum_ne_top.mpr (fun m _ => S.prob_ne_top _))
    have hI_card : (I_seg.card : ℝ) ≤ 2 * (N : ℝ) := by
      dsimp only [I_seg]
      rw [Int.card_Icc]
      have ht₁_lt_t₂ : t₁ < t₂ := by omega
      have h1 : (t₂ + 1 - t₁).toNat = N + 1 := by dsimp only [N]; omega
      rw [h1]; push_cast; linarith
    have hB_card : (B_bins : ℝ) ≤ 4 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
      dsimp only [B_bins]
      have h1 : (1 : ℝ) ≤ ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((K_c + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_c + 1)
        nlinarith
      push_cast at h1 ⊢; linarith
    have hBigU_prob : ((F.sec k).prob BigU).toReal ≤
        61440 * ((K_c + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) ^ P_nat)⁻¹ := by
      let c_unit : ℝ := (b_stg : ℝ) * (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ Q_nat)⁻¹)
      have hsum_real : ((F.sec k).prob BigU).toReal ≤
          (I_seg.card : ℝ) * (B_bins : ℝ) * c_unit := by
        calc ((F.sec k).prob BigU).toReal
            ≤ (∑ a ∈ I_seg, ∑ m_bin ∈ Finset.range B_bins,
                (F.sec k).prob (RemAM a m_bin)).toReal :=
              ENNReal.toReal_mono hBigU_fin hBigU_enn
          _ = ∑ a ∈ I_seg, ∑ m_bin ∈ Finset.range B_bins,
                ((F.sec k).prob (RemAM a m_bin)).toReal := by
              rw [ENNReal.toReal_sum (fun a _ =>
                ENNReal.sum_ne_top.mpr (fun m _ => S.prob_ne_top _))]
              exact Finset.sum_congr rfl (fun a _ =>
                ENNReal.toReal_sum (fun m _ => S.prob_ne_top _))
          _ ≤ ∑ _a ∈ I_seg, ∑ _m_bin ∈ Finset.range B_bins, c_unit :=
              Finset.sum_le_sum (fun a ha =>
                Finset.sum_le_sum (fun m_bin _ => hRemAM_prob a ha m_bin))
          _ = (I_seg.card : ℝ) * (B_bins : ℝ) * c_unit := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
      refine hsum_real.trans ?_
      have hb_r : (b_stg : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb_le_N
      have hprod3 : (I_seg.card : ℝ) * (B_bins : ℝ) * (b_stg : ℝ) ≤
          8 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 4 := by
        have h12 : (I_seg.card : ℝ) * (B_bins : ℝ) ≤
            8 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3 := by
          calc (I_seg.card : ℝ) * (B_bins : ℝ)
              ≤ (2 * (N : ℝ)) * (4 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2) :=
                mul_le_mul hI_card hB_card (Nat.cast_nonneg _) (by positivity)
            _ = 8 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3 := by ring
        calc (I_seg.card : ℝ) * (B_bins : ℝ) * (b_stg : ℝ)
            ≤ (8 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3) * (N : ℝ) :=
              mul_le_mul h12 hb_r (Nat.cast_nonneg _) (by positivity)
          _ = 8 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 4 := by ring
      dsimp only [c_unit, Q_nat]
      have hsplitQ : (N : ℝ) ^ (P_nat + 4) = (N : ℝ) ^ P_nat * (N : ℝ) ^ 4 :=
        pow_add (N : ℝ) P_nat 4
      calc (I_seg.card : ℝ) * (B_bins : ℝ) *
            ((b_stg : ℝ) * (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ (P_nat + 4))⁻¹))
          = ((I_seg.card : ℝ) * (B_bins : ℝ) * (b_stg : ℝ)) *
              (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ (P_nat + 4))⁻¹) := by ring
        _ ≤ (8 * ((K_c + 1 : ℕ) : ℝ) * (N : ℝ) ^ 4) *
              (7680 * ((K_c + 1 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ (P_nat + 4))⁻¹) :=
            mul_le_mul_of_nonneg_right hprod3 (by positivity)
        _ = 61440 * ((K_c + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) ^ P_nat)⁻¹ := by
            rw [hsplitQ]
            have hN4_ne : (N : ℝ) ^ 4 ≠ 0 := (pow_pos hN_pos 4).ne'
            have hNP_ne : (N : ℝ) ^ P_nat ≠ 0 := (pow_pos hN_pos P_nat).ne'
            field_simp [hN4_ne, hNP_ne]
            ring
    have hu_bad : (F.sec k).prob BadSeg ≤ (F.sec k).prob StepBad + (F.sec k).prob BigU :=
      measure_union_le _ _
    have hfin_bad : (F.sec k).prob StepBad + (F.sec k).prob BigU ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨S.prob_ne_top _, S.prob_ne_top _⟩
    calc ((F.sec k).prob BadSeg).toReal
        ≤ ((F.sec k).prob StepBad + (F.sec k).prob BigU).toReal :=
          ENNReal.toReal_mono hfin_bad hu_bad
      _ = ((F.sec k).prob StepBad).toReal + ((F.sec k).prob BigU).toReal :=
          ENNReal.toReal_add (S.prob_ne_top _) (S.prob_ne_top _)
      _ ≤ C₂ * ((N : ℝ) ^ P_nat)⁻¹ +
            61440 * ((K_c + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) ^ P_nat)⁻¹ :=
          add_le_add hStepBad_prob hBigU_prob
      _ = segProbConst C₂ P_nat * ((N : ℝ) ^ P_nat)⁻¹ := by
          dsimp only [segProbConst, K_c]; ring
  refine ⟨BadSeg, hBad_meas, hBad_sub, hBad_prob, ?_⟩
  -- Step 4: Verify `HasValidContinuation` and radial Cauchy–Schwarz linear bound outside `BadSeg`
  intro z hz a ha I_seg' h_ne M_a r_seg
  have hz_good : z ∈ F.goodCarrier k := hz.1
  have hz_not_step : z ∉ StepBad := fun hs => hz.2 (Or.inl hs)
  have hB_z : ∀ j : ℤ, t₁ ≤ j → j < t₂ → (F.sec k).stepBound (goodOrb F k z j) ≤ B_max := by
    intro j hj1 hj2
    by_contra hgt
    push Not at hgt
    exact hz_not_step (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, ⟨hz_good, hgt⟩⟩)
  have ha_bounds : t₁ ≤ a ∧ a ≤ t₂ := Finset.mem_Icc.mp ha
  have hMa_eq : M_a = M_of z a ha := rfl
  have hMa_ge1 : 1 ≤ M_a := by
    have h1 : 1 ≤ eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a a) := by
      apply one_le_eucOpNorm_of_det_abs_ge_one
      rw [transferMat_det_eq_one (fun t => (S.good_germs _ (S.orb_mem hz_good t)).2.2.2.2.1),
        abs_one]
    exact h1.trans (Finset.le_sup'
      (f := fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i)) ha)
  have hMa_pos : 0 < M_a := lt_of_lt_of_le zero_lt_one hMa_ge1
  -- Locate `(3/2)`-adic bin `m_bin ∈ Finset.range B_bins`
  have hMa_lt_bin : M_a < (3 / 2 : ℝ) ^ B_bins := by
    have hMa_pow : M_a ≤ 2 * (2 * B_max) ^ N := by
      dsimp only [M_a]
      exact Finset.sup'_le h_ne _ (fun i hi =>
        S.eucOpNorm_transferMat_le_pow hz_good ha_bounds.1 ha_bounds.2 hB2 hB_z hi)
    have hN_lt_2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hB_lt : B_max ≤ ((2 : ℝ) ^ N) ^ K_c :=
      pow_le_pow_left₀ hN_pos.le hN_lt_2N.le K_c
    rw [← pow_mul] at hB_lt
    have h2B_le : 2 * B_max ≤ (2 : ℝ) ^ (N * K_c + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hB_lt zero_le_two
    have hpowN : 2 * (2 * B_max) ^ N ≤ (2 : ℝ) ^ ((N * K_c + 1) * N + 1) := by
      rw [pow_succ', pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2B_le N) zero_le_two
    have hexp_lt : (N * K_c + 1) * N + 1 < (K_c + 1) * N ^ 2 + 1 := by
      have : N < N ^ 2 := by nlinarith
      nlinarith
    have hlt_2 : M_a < (2 : ℝ) ^ ((K_c + 1) * N ^ 2 + 1) :=
      lt_of_le_of_lt (hMa_pow.trans hpowN) (pow_lt_pow_right₀ one_lt_two hexp_lt)
    have h2_le_32 : (2 : ℝ) ^ ((K_c + 1) * N ^ 2 + 1) ≤ (3 / 2 : ℝ) ^ B_bins := by
      dsimp only [B_bins]
      rw [pow_mul]
      exact pow_le_pow_left₀ zero_le_two (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2) _
    exact lt_of_lt_of_le hlt_2 h2_le_32
  obtain ⟨m_bin, hm_in, hm_lo, hm_hi⟩ := exists_three_halves_bin hMa_ge1 B_bins hMa_lt_bin
  let M' : ℝ := (3 / 2 : ℝ) ^ (m_bin + 1)
  have hMa_le_M' : M_a ≤ M' := hm_hi.le
  have hM'_lt_2Ma : M' < 2 * M_a := by
    dsimp only [M']
    rw [pow_succ']
    linarith
  have hz_not_rem : z ∉ RemAM a m_bin := fun hr =>
    hz.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr ⟨m_bin, hm_in, hr⟩⟩))
  have hspec_b := Classical.choose_spec (hbin_stages a ha m_bin b_stg le_rfl)
  have hRem_eq : RemAM a m_bin = Classical.choose (hbin_stages a ha m_bin b_stg le_rfl) := by
    dsimp only [RemAM]; split_ifs with h
    · rfl
    · exact (h ha).elim
  rw [hRem_eq] at hz_not_rem
  have hz_in_final : z ∈ F.goodCarrier k \ (StepBad ∪
      Classical.choose (hbin_stages a ha m_bin b_stg le_rfl)) :=
    ⟨hz_good, fun h => h.elim hz_not_step hz_not_rem⟩
  obtain ⟨hv_b, hder_b, _⟩ := hspec_b.2.2.2 z hz_in_final hMa_le_M'
  have hLb : L_of a b_stg = t₁ := by
    dsimp only [L_of]
    have hbb : (N : ℤ) ≤ (b_stg : ℤ) * (b_stg : ℤ) := by exact_mod_cast hb_sq_ge
    dsimp only [N] at hbb
    omega
  have hRb : R_idx_of a b_stg = t₂ := by
    dsimp only [R_idx_of]
    have hbb : (N : ℤ) ≤ (b_stg : ℤ) * (b_stg : ℤ) := by exact_mod_cast hb_sq_ge
    dsimp only [N] at hbb
    omega
  rw [hLb, hRb] at hv_b hder_b
  -- Compare `2 * r_seg / M_a < 2 * r_raw / M_a ≤ R_of m_bin b_stg` via `transfer_disk_shrinkage_schedule`
  have hKc_r : (2 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast hKc
  have hsched := (transfer_disk_shrinkage_schedule hKc_r hA).2 N hN
  let C_P_raw : ℝ := 30 * (K_c : ℝ) + 3 * (A_exp : ℝ) + 30
  let r_raw : ℝ := Real.exp (-C_P_raw * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
  have hr_raw_Rb : 2 * r_raw / M_a ≤ R_of m_bin b_stg :=
    (hsched.2.2 hMa_ge1 hMa_le_M' hM'_lt_2Ma).1
  have hr_seg_pos : 0 < r_seg := Real.exp_pos _
  have hr_seg_lt_raw : r_seg < r_raw := by
    dsimp only [r_seg, r_raw, segRadiusConst, C_P_raw, K_c, Q_nat, A_exp]
    apply Real.exp_lt_exp.mpr
    have hprod_pos : 0 < Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr hN_pos) (Real.log_pos (by linarith))
    nlinarith
  have h2r_lt_Rb : 2 * r_seg / M_a < R_of m_bin b_stg := by
    have hlt : 2 * r_seg / M_a < 2 * r_raw / M_a :=
      div_lt_div_of_pos_right (by linarith) hMa_pos
    exact lt_of_lt_of_le hlt hr_raw_Rb
  have hr_div_pos : 0 < r_seg / M_a := div_pos hr_seg_pos hMa_pos
  have hr_le_Rb : r_seg / M_a ≤ R_of m_bin b_stg := by
    have h2eq : 2 * (r_seg / M_a) = 2 * r_seg / M_a := by ring
    linarith
  have hv_final : S.HasValidContinuation z a t₁ t₂ (r_seg / M_a) := by
    obtain ⟨hz_g, h1, h2, _, hmarg⟩ := hv_b
    exact ⟨hz_g, h1, h2, hr_div_pos,
      fun i hi1 hi2 ζ hζ => hmarg i hi1 hi2 ζ (cBall_mono hr_div_pos.le hr_le_Rb hζ)⟩
  refine ⟨hv_final, fun i hi ζ hζ => ?_⟩
  intro T_ai p q
  have hT_nn : 0 ≤ eucOpNorm T_ai := norm_nonneg _
  by_cases hζ0 : cNorm ζ = 0
  · have hζ_eq : ζ = (0, 0) := by
      have h1 : toEucC2 ζ = 0 := norm_eq_zero.mp (by rw [norm_toEucC2]; exact hζ0)
      have h00 := congr_arg (fun v => v.ofLp 0) h1
      have h01 := congr_arg (fun v => v.ofLp 1) h1
      ext
      · exact h00
      · exact h01
    have hD_eq : S.orbitDPhi z a i ζ = T_ai.map Complex.ofReal := by
      rw [congr_arg (S.orbitDPhi z a i) hζ_eq]
      exact ((S.validContinuation_props hv_b).1 i hi).2.2.2.2.2
    have hsub0 : S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ) = 0 := by
      rw [hD_eq]; simp [Matrix.map_apply]
    rw [hsub0, hζ0, norm_zero]
    positivity
  · have hζ_pos : 0 < cNorm ζ := lt_of_le_of_ne (cNorm_nonneg ζ) (Ne.symm hζ0)
    have hζ_lt : cNorm ζ < r_seg / M_a := (mem_cBall_iff hr_div_pos).mp hζ
    let R_w : ℝ := (2 * r_seg / M_a) / cNorm ζ
    have hRw_pos : 0 < R_w := by dsimp only [R_w]; positivity
    let g : ℂ → ℂ := fun w => S.orbitDPhi z a i (w • ζ) p q - (T_ai p q : ℂ)
    have hmaps : Set.MapsTo (fun w : ℂ => w • ζ) (closedBall (0 : ℂ) R_w)
        (cBall (R_of m_bin b_stg)) := by
      intro w hw
      rw [mem_closedBall, dist_zero_right] at hw
      rw [mem_cBall_iff (hR_pos_le1 m_bin b_stg).1, cNorm_smul]
      have h1 : ‖w‖ * cNorm ζ ≤ R_w * cNorm ζ :=
        mul_le_mul_of_nonneg_right hw hζ_pos.le
      have h2 : R_w * cNorm ζ = 2 * r_seg / M_a := div_mul_cancel₀ _ hζ_pos.ne'
      linarith
    have hsmul_diff : Differentiable ℂ (fun w : ℂ => w • ζ) :=
      (differentiable_id.mul_const ζ.1).prodMk (differentiable_id.mul_const ζ.2)
    have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) R_w) :=
      ((((S.validContinuation_props hv_b).1 i hi).2.2.1 p q).comp
        hsmul_diff.differentiableOn hmaps).sub (differentiableOn_const _)
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0_smul : (0 : ℂ) • ζ = (0, 0) := by ext <;> simp
      have hD0 : S.orbitDPhi z a i ((0 : ℂ) • ζ) = T_ai.map Complex.ofReal := by
        rw [congr_arg (S.orbitDPhi z a i) h0_smul]
        exact ((S.validContinuation_props hv_b).1 i hi).2.2.2.2.2
      rw [hD0]; simp [Matrix.map_apply]
    have hg_bound : ∀ w ∈ closedBall (0 : ℂ) R_w, ‖g w‖ ≤ (1 / 25 : ℝ) * eucOpNorm T_ai := by
      intro w hw
      have hmem := hmaps hw
      have hle : cNorm (w • ζ) ≤ R_of m_bin b_stg :=
        ((mem_cBall_iff (hR_pos_le1 m_bin b_stg).1).mp hmem).le
      exact hder_b i hi (w • ζ) hle p q
    have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) (R_w / 2) := by
      rw [mem_closedBall, dist_zero_right, norm_one]
      have hhalf : R_w / 2 = (r_seg / M_a) / cNorm ζ := by dsimp only [R_w]; ring
      rw [hhalf, le_div_iff₀ hζ_pos, one_mul]
      exact hζ_lt.le
    have hlin := (holomorphic_closedBall_linear_bound hRw_pos hg_diff hg0 hg_bound).2 1 h1_mem
    have hg1 : g 1 = S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ) := by
      dsimp only [g]; rw [one_smul]
    rw [hg1, norm_one, mul_one] at hlin
    have hrew : 2 * ((1 / 25 : ℝ) * eucOpNorm T_ai) / R_w =
        (1 / 25 : ℝ) * eucOpNorm T_ai * (M_a * cNorm ζ / r_seg) := by
      dsimp only [R_w]
      field_simp [hMa_pos.ne', hr_seg_pos.ne', hζ_pos.ne']
    rw [hrew] at hlin
    refine hlin.trans ?_
    have hfac_nn : 0 ≤ eucOpNorm T_ai * (M_a * cNorm ζ / r_seg) := by positivity
    nlinarith

end SegmentTransferDisk

/-! ### 6. Uniform scale transfer disks `HasScaleTransferDisks` across all windows (`R06`, `R07`, `R17`) -/

section ScaleTransferDisks

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ : ℝ}
variable {F : ReturnGeomFamily d_plus d_minus h_mult b C}

private lemma sum_inv_succ_sq_le_two (M : ℕ) :
    ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  suffices h : ∀ m : ℕ,
      ∑ n ∈ Finset.range m, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        2 - (((max 1 m : ℕ) : ℝ))⁻¹ by
    have hm := h M
    have hnn : 0 ≤ (((max 1 M : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [Finset.sum_range_one]
      norm_num
    | succ k =>
      rw [Finset.sum_range_succ]
      have hmax1 : max 1 (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      have hmax2 : max 1 (k + 2) = k + 2 := Nat.max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          (((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹ := by
        rw [inv_sub_inv hk1.ne' hk2.ne']
        have hnum : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hnum, one_div, inv_le_inv₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith

private lemma tsum_ofReal_inv_succ_sq_le {A : ℝ} (hA : 0 ≤ A) :
    (∑' n : ℕ, ENNReal.ofReal (A * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ≤ ENNReal.ofReal (2 * A) := by
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum]
  have h2 := sum_inv_succ_sq_le_two M
  nlinarith

private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have hpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  have h1 : Real.log (x ^ ε) ≤ x ^ ε := by
    have hexp := Real.add_one_le_exp (Real.log (x ^ ε))
    rw [Real.exp_log hpow_pos] at hexp
    linarith
  rw [Real.log_rpow hx] at h1
  calc Real.log x = ε⁻¹ * (ε * Real.log x) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * x ^ ε := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)

/-- Deterministic short-segment continuation and linear derivative error when all step bounds on
`[t₁, t₂)` satisfy `stepBound ≤ B_short` and `80 * B_short² * (2 * B_short)^{2 N} ≤ exp(m^{0.9})`. -/
lemma SectionStageData.short_segment_transfer_disk
    {k : ℝ} (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} (hz : z ∈ F.goodCarrier k)
    {t₁ t₂ a : ℤ} (h₁ : t₁ ≤ a) (h₂ : a ≤ t₂)
    {B_short m : ℝ} (hB2 : 2 ≤ B_short)
    (hB : ∀ j : ℤ, t₁ ≤ j → j < t₂ → (F.sec k).stepBound (goodOrb F k z j) ≤ B_short)
    (hsmall_m : 80 * B_short ^ 2 * (2 * B_short) ^ (2 * (t₂ - t₁).toNat) ≤
      Real.exp (m ^ (9 / 10 : ℝ))) :
    let I_seg : Finset ℤ := Finset.Icc t₁ t₂
    let h_ne : I_seg.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
    let M_max : ℝ := Finset.sup' I_seg h_ne
      (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i))
    let rad : ℝ := Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max
    S.HasValidContinuation z a t₁ t₂ rad ∧
    (∀ i ∈ I_seg, ∀ ζ ∈ cBall rad,
      let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
      ∀ p q : Fin 2,
        ‖S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ)) := by
  intro I_seg h_ne M_max rad
  let N : ℕ := (t₂ - t₁).toNat
  let R_mid : ℝ := (10 * B_short ^ 2 * (2 * B_short) ^ N)⁻¹
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; positivity
  have hv0 : S.HasValidContinuation z a a a R_mid :=
    ⟨hz, le_rfl, le_rfl, hR_mid_pos, fun _ hj1 hj2 => (by omega)⟩
  have hsmall_ext : 2 * (1 : ℝ) * R_mid * (2 * B_short) ^ N ≤ (5 * B_short ^ 2)⁻¹ := by
    dsimp only [R_mid]
    have hB_ne : B_short ≠ 0 := by linarith
    have hP_ne : (2 * B_short) ^ N ≠ 0 := (pow_pos (by linarith) N).ne'
    have heq : 2 * (1 : ℝ) * (10 * B_short ^ 2 * (2 * B_short) ^ N)⁻¹ * (2 * B_short) ^ N =
        (5 * B_short ^ 2)⁻¹ := by
      field_simp [hB_ne, hP_ne]; norm_num
    exact heq.le
  have hv_mid := S.extend_validContinuation hv0 h₁ h₂ hB2 zero_le_one hB
    (fun ζ _ => by rw [S.orbitPhi_start]; linarith [cNorm_nonneg ζ])
    (fun ζ _ => by rw [S.orbitPhi_start]; linarith [cNorm_nonneg ζ])
    hsmall_ext
  have hL_eq : max t₁ (a - (N : ℤ)) = t₁ := by dsimp only [N]; omega
  have hR_eq : min t₂ (a + (N : ℤ)) = t₂ := by dsimp only [N]; omega
  rw [hL_eq, hR_eq] at hv_mid
  have hT_ge1 : ∀ i : ℤ,
      1 ≤ eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i) := by
    intro i
    apply one_le_eucOpNorm_of_det_abs_ge_one
    rw [transferMat_det_eq_one (fun t => (S.good_germs _ (S.orb_mem hz t)).2.2.2.2.1), abs_one]
  have hMa_ge1 : 1 ≤ M_max :=
    (hT_ge1 a).trans (Finset.le_sup'
      (f := fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i))
      (Finset.mem_Icc.mpr ⟨h₁, h₂⟩))
  have hrad_pos : 0 < rad := div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hMa_ge1)
  have h4rad_lt : 4 * rad < R_mid := by
    have hpow_ge1 : 1 ≤ (2 * B_short) ^ N := one_le_pow₀ (by linarith)
    have h2N : (2 * B_short) ^ N ≤ (2 * B_short) ^ (2 * N) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h40_lt : 40 * B_short ^ 2 * (2 * B_short) ^ N < Real.exp (m ^ (9 / 10 : ℝ)) := by
      have : 40 * B_short ^ 2 * (2 * B_short) ^ N <
          80 * B_short ^ 2 * (2 * B_short) ^ (2 * N) := by
        nlinarith [sq_pos_of_pos (show 0 < B_short by linarith), hpow_ge1, h2N]
      exact lt_of_lt_of_le this hsmall_m
    have hrad_le_exp : rad ≤ Real.exp (-(m ^ (9 / 10 : ℝ))) :=
      div_le_self (Real.exp_pos _).le hMa_ge1
    have hlt_inv : 4 * Real.exp (-(m ^ (9 / 10 : ℝ))) < R_mid := by
      dsimp only [R_mid]
      rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div,
        div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    exact lt_of_le_of_lt (by linarith) hlt_inv
  have hrad_le_mid : rad ≤ R_mid := by linarith
  have hv_rad : S.HasValidContinuation z a t₁ t₂ rad := by
    obtain ⟨hz_g, ha1, ha2, _, hmarg⟩ := hv_mid
    exact ⟨hz_g, ha1, ha2, hrad_pos,
      fun i hi1 hi2 ζ hζ => hmarg i hi1 hi2 ζ (cBall_mono hrad_pos.le hrad_le_mid hζ)⟩
  refine ⟨hv_rad, fun i hi ζ hζ => ?_⟩
  intro T_ai p q
  have hTi_ge1 : 1 ≤ eucOpNorm T_ai := hT_ge1 i
  by_cases hζ0 : cNorm ζ = 0
  · have hζ_eq : ζ = (0, 0) := by
      have h1 : toEucC2 ζ = 0 := norm_eq_zero.mp (by rw [norm_toEucC2]; exact hζ0)
      have h00 := congr_arg (fun v => v.ofLp 0) h1
      have h01 := congr_arg (fun v => v.ofLp 1) h1
      ext
      · exact h00
      · exact h01
    have hD_eq : S.orbitDPhi z a i ζ = T_ai.map Complex.ofReal := by
      rw [congr_arg (S.orbitDPhi z a i) hζ_eq]
      exact ((S.validContinuation_props hv_mid).1 i hi).2.2.2.2.2
    have hsub0 : S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ) = 0 := by
      rw [hD_eq]; simp [Matrix.map_apply]
    rw [hsub0, hζ0, norm_zero, mul_zero, mul_zero]
  · have hζ_pos : 0 < cNorm ζ := lt_of_le_of_ne (cNorm_nonneg ζ) (Ne.symm hζ0)
    have hζ_lt : cNorm ζ < rad := (mem_cBall_iff hrad_pos).mp hζ
    let R_w : ℝ := (R_mid / 2) / cNorm ζ
    have hRw_pos : 0 < R_w := by dsimp only [R_w]; positivity
    let g : ℂ → ℂ := fun w => S.orbitDPhi z a i (w • ζ) p q - (T_ai p q : ℂ)
    have hmaps : Set.MapsTo (fun w : ℂ => w • ζ) (closedBall (0 : ℂ) R_w) (cBall R_mid) := by
      intro w hw
      rw [mem_closedBall, dist_zero_right] at hw
      rw [mem_cBall_iff hR_mid_pos, cNorm_smul]
      have h1 : ‖w‖ * cNorm ζ ≤ R_w * cNorm ζ :=
        mul_le_mul_of_nonneg_right hw hζ_pos.le
      have h2 : R_w * cNorm ζ = R_mid / 2 := div_mul_cancel₀ _ hζ_pos.ne'
      linarith
    have hsmul_diff : Differentiable ℂ (fun w : ℂ => w • ζ) :=
      (differentiable_id.mul_const ζ.1).prodMk (differentiable_id.mul_const ζ.2)
    have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) R_w) :=
      ((((S.validContinuation_props hv_mid).1 i hi).2.2.1 p q).comp
        hsmul_diff.differentiableOn hmaps).sub (differentiableOn_const _)
    have h0_mat : S.orbitDPhi z a i (0, 0) p q = (T_ai p q : ℂ) := by
      rw [((S.validContinuation_props hv_mid).1 i hi).2.2.2.2.2]; rfl
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0_smul : (0 : ℂ) • ζ = (0, 0) := by ext <;> simp
      have hD0 : S.orbitDPhi z a i ((0 : ℂ) • ζ) = T_ai.map Complex.ofReal := by
        rw [congr_arg (S.orbitDPhi z a i) h0_smul]
        exact ((S.validContinuation_props hv_mid).1 i hi).2.2.2.2.2
      rw [hD0]; simp [Matrix.map_apply]
    have hT_entry : ‖(T_ai p q : ℂ)‖ ≤ (2 * B_short) ^ N := by
      rw [← h0_mat]
      exact S.orbitDPhi_entry_le_pow hv_mid hB2 hB i hi (0, 0) (zero_mem_cBall hR_mid_pos) p q
    have hg_bound : ∀ w ∈ closedBall (0 : ℂ) R_w, ‖g w‖ ≤ 2 * (2 * B_short) ^ N := by
      intro w hw
      dsimp only [g]
      have hu := S.orbitDPhi_entry_le_pow hv_mid hB2 hB i hi (w • ζ) (hmaps hw) p q
      calc ‖S.orbitDPhi z a i (w • ζ) p q - (T_ai p q : ℂ)‖
          ≤ ‖S.orbitDPhi z a i (w • ζ) p q‖ + ‖(T_ai p q : ℂ)‖ := norm_sub_le _ _
        _ ≤ (2 * B_short) ^ N + (2 * B_short) ^ N := add_le_add hu hT_entry
        _ = 2 * (2 * B_short) ^ N := by ring
    have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) (R_w / 2) := by
      rw [mem_closedBall, dist_zero_right, norm_one]
      have hhalf : R_w / 2 = (R_mid / 4) / cNorm ζ := by dsimp only [R_w]; ring
      rw [hhalf, le_div_iff₀ hζ_pos, one_mul]
      linarith
    have hlin := (holomorphic_closedBall_linear_bound hRw_pos hg_diff hg0 hg_bound).2 1 h1_mem
    have hg1 : g 1 = S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ) := by
      dsimp only [g]; rw [one_smul]
    rw [hg1, norm_one, mul_one] at hlin
    have hrew : 2 * (2 * (2 * B_short) ^ N) / R_w =
        80 * B_short ^ 2 * (2 * B_short) ^ (2 * N) * cNorm ζ := by
      dsimp only [R_w, R_mid]
      have hB_ne : B_short ≠ 0 := by linarith
      have hP_ne : (2 * B_short) ^ N ≠ 0 := (pow_pos (by linarith) N).ne'
      rw [two_mul N, pow_add]
      field_simp [hB_ne, hP_ne, hζ_pos.ne']; norm_num
    rw [hrew] at hlin
    refine hlin.trans ?_
    have h1_le_prod : 1 ≤ eucOpNorm T_ai * M_max := one_le_mul_of_one_le_of_one_le hTi_ge1 hMa_ge1
    calc 80 * B_short ^ 2 * (2 * B_short) ^ (2 * N) * cNorm ζ
        ≤ Real.exp (m ^ (9 / 10 : ℝ)) * cNorm ζ :=
          mul_le_mul_of_nonneg_right hsmall_m hζ_pos.le
      _ = 1 * (Real.exp (m ^ (9 / 10 : ℝ)) * cNorm ζ) := (one_mul _).symm
      _ ≤ (eucOpNorm T_ai * M_max) * (Real.exp (m ^ (9 / 10 : ℝ)) * cNorm ζ) :=
          mul_le_mul_of_nonneg_right h1_le_prod (by positivity)
      _ = eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) := by ring

/-- Packaging `HasValidContinuation` + entrywise derivative error bound into the existential witness
required by `HasScaleTransferDisks` (`Defs.lean` L1713–1737). -/
private lemma SectionStageData.pack_scaleTransferDisk_witness
    {k : ℝ} (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} {t₁ t₂ a : ℤ} {rad K_err : ℝ}
    (hv : S.HasValidContinuation z a t₁ t₂ rad)
    (herr : ∀ i ∈ Finset.Icc t₁ t₂, ∀ ζ ∈ cBall rad,
      let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
      ∀ p q : Fin 2,
        ‖S.orbitDPhi z a i ζ p q - (T_ai p q : ℂ)‖ ≤
          eucOpNorm T_ai * (K_err * cNorm ζ)) :
    let I_seg : Finset ℤ := Finset.Icc t₁ t₂
    let U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
    ∃ (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΦ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ U_disk, Φ a ζ = ζ) ∧
      (∀ i ∈ I_seg,
        Φ i (0, 0) = (0, 0) ∧
        DifferentiableOn ℂ (Φ i) U_disk ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_disk →
          (Φ i (u, v)).1.im = 0 ∧ (Φ i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ U_disk, ∀ w : ℂ × ℂ,
          fderiv ℂ (Φ i) ζ w =
            (DΦ i ζ 0 0 * w.1 + DΦ i ζ 0 1 * w.2,
             DΦ i ζ 1 0 * w.1 + DΦ i ζ 1 1 * w.2))) ∧
      (∀ i : ℤ, t₁ ≤ i → i < t₂ → ∀ ζ ∈ U_disk,
        let x₀ : ℂ := (F.phaseLift k (goodOrb F k z i) : ℂ)
        let w₀ : ℂ := ((F.sec k).energy (goodOrb F k z i) : ℂ)
        let sh₀ : Bool := (F.sec k).sheet (goodOrb F k z i)
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (goodOrb F k z i))⁻¹ ^ 2 ∧
        let base := F.sectionLiftStep k sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k sh₀ (x₀ + (Φ i ζ).1, w₀ + (Φ i ζ).2)
        Φ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      (∀ i ∈ I_seg, ∀ ζ ∈ U_disk,
        let T_ai := transferMat ((F.sec k).returnDeriv) (goodOrb F k z) a i
        let ζ_norm := Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2)
        ∀ p q : Fin 2,
          ‖DΦ i ζ p q - (T_ai p q : ℂ)‖ ≤ eucOpNorm T_ai * (K_err * ζ_norm)) := by
  intro I_seg U_disk
  have hprops := S.validContinuation_props hv
  refine ⟨S.orbitPhi z a, S.orbitDPhi z a, ?_, ?_, ?_, ?_⟩
  · intro ζ _; exact S.orbitPhi_start z a ζ
  · intro i hi
    obtain ⟨h00, hdiff, _, hreal, hfder, _⟩ := hprops.1 i hi
    exact ⟨h00, hdiff, hreal, hfder⟩
  · intro i ht₁i hit₂ ζ hζ
    exact hprops.2 i ht₁i hit₂ ζ hζ
  · intro i hi ζ hζ
    exact herr i hi ζ hζ

/-- **Uniform Measurable Scale-Transfer-Disk Event (`R06` + `R07` L61 + `R17` L71)**:
For every `0 < C₂` and `0 < W_const`, there exists a constant `C_tail > 0` (depending ONLY on
`C₂` and `W_const`, independent of `k`, `S`, and `L_cut`) such that for every parameter `k`,
every `S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k`, and every integer cutoff `1 ≤ L_cut`,
there is a measurable set `GoodDisk ⊆ F.goodCarrier k` with
`((F.sec k).prob GoodDiskᶜ).toReal ≤ C_tail * (L_cut : ℝ) ^ (-15 : ℝ)` such that every
`z₀ ∈ GoodDisk` satisfies `HasScaleTransferDisks F k (goodOrb F k z₀) 0 W_const (L_cut : ℝ)`. -/
theorem exists_measurable_centered_scaleTransferDisks
    (hC₂ : 0 < C₂) {W_const : ℝ} (hW : 0 < W_const) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {k : ℝ} (_S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
        (L_cut : ℕ), 1 ≤ L_cut →
        ∃ GoodDisk : Set Torus,
          MeasurableSet GoodDisk ∧
          GoodDisk ⊆ F.goodCarrier k ∧
          ((F.sec k).prob GoodDiskᶜ).toReal ≤ C_tail * (L_cut : ℝ) ^ (-15 : ℝ) ∧
          ∀ z₀ ∈ GoodDisk,
            HasScaleTransferDisks F k (goodOrb F k z₀) 0 W_const (L_cut : ℝ) := by
  classical
  let W1 : ℝ := max 1 W_const
  have hW1_ge1 : 1 ≤ W1 := le_max_left 1 W_const
  have hW_le_W1 : W_const ≤ W1 := le_max_right 1 W_const
  let W_of (l : ℕ) : ℕ := Nat.ceil (4 * W_const * (l : ℝ) ^ (4 / 3 : ℝ))
  let B_short_of (l : ℕ) : ℝ := (l : ℝ) ^ 17 * ((1 + W_of l : ℕ) : ℝ) ^ 2 + 2
  have hCR_pos : 0 < segRadiusConst 44 := by dsimp only [segRadiusConst]; norm_num
  -- Window size bound for all `l ≥ 1`
  have hW_bound : ∀ {l : ℕ}, 1 ≤ l →
      (W_of l : ℝ) ≤ 5 * W1 * (l : ℝ) ^ (4 / 3 : ℝ) ∧
      ((2 * W_of l + 1 : ℕ) : ℝ) ^ 2 ≤ 121 * W1 ^ 2 * (l : ℝ) ^ 3 := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hl43_ge1 : 1 ≤ (l : ℝ) ^ (4 / 3 : ℝ) :=
      Real.one_le_rpow hl1 (by norm_num)
    have hWl_lt : (W_of l : ℝ) < 4 * W_const * (l : ℝ) ^ (4 / 3 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hWl_le : (W_of l : ℝ) ≤ 5 * W1 * (l : ℝ) ^ (4 / 3 : ℝ) := by
      have hww : 4 * W_const * (l : ℝ) ^ (4 / 3 : ℝ) ≤ 4 * W1 * (l : ℝ) ^ (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hW_le_W1]) (by positivity)
      nlinarith only [hWl_lt, hww, hl43_ge1, hW1_ge1]
    refine ⟨hWl_le, ?_⟩
    have hl43_32 : (l : ℝ) ^ (4 / 3 : ℝ) ≤ (l : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
    have hl32_ge1 : 1 ≤ (l : ℝ) ^ (3 / 2 : ℝ) := le_trans hl43_ge1 hl43_32
    have h2W1 : ((2 * W_of l + 1 : ℕ) : ℝ) ≤ 11 * W1 * (l : ℝ) ^ (3 / 2 : ℝ) := by
      push_cast
      have hw32 : (W_of l : ℝ) ≤ 5 * W1 * (l : ℝ) ^ (3 / 2 : ℝ) :=
        hWl_le.trans (mul_le_mul_of_nonneg_left hl43_32 (by positivity))
      nlinarith only [hw32, hl32_ge1, hW1_ge1]
    calc ((2 * W_of l + 1 : ℕ) : ℝ) ^ 2
        ≤ (11 * W1 * (l : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2W1 2
      _ = 121 * W1 ^ 2 * ((l : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 121 * W1 ^ 2 * (l : ℝ) ^ 3 := by
          congr 1
          rw [← Real.rpow_natCast ((l : ℝ) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
  -- Opaque threshold `L₀ : ℕ` so downstream tactics never unfold `K₂, K₃, Nat.ceil`
  have hthresh_ex : ∃ L₀ : ℕ, 4 ≤ L₀ ∧
      (∀ {l : ℕ}, L₀ ≤ l → ∀ {N : ℕ}, 2 ≤ N → N ≤ 2 * W_of l →
        segRadiusConst 44 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (l : ℝ) ^ (9 / 10 : ℝ)) ∧
      (∀ {l : ℕ}, L₀ ≤ l → ∀ {N : ℕ}, N < max 2 (Nat.ceil (Real.sqrt (l : ℝ))) →
        80 * (B_short_of l) ^ 2 * (2 * B_short_of l) ^ (2 * N) ≤
          Real.exp ((l : ℝ) ^ (9 / 10 : ℝ))) := by
    let C_R : ℝ := segRadiusConst 44
    let K₂ : ℝ := C_R * (12 * W1) ^ (1 / 2 : ℝ) * (10 * (12 * W1) ^ (1 / 10 : ℝ))
    let K₃ : ℝ := 80 + 630 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ)
    let L₀_val : ℕ := max 4 (max (Nat.ceil ((max 1 K₂) ^ (10 : ℕ)))
      (Nat.ceil ((max 1 K₃) ^ (5 : ℕ))))
    have hL₀_ge4 : 4 ≤ L₀_val := le_max_left _ _
    refine ⟨L₀_val, hL₀_ge4, ?_, ?_⟩
    · intro l hl N hN2 hNW
      have hl_ge4 : 4 ≤ l := le_trans hL₀_ge4 hl
      have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hWl := (hW_bound (by omega : 1 ≤ l)).1
      let U : ℝ := 12 * W1 * (l : ℝ) ^ (4 / 3 : ℝ)
      have hU_pos : 0 < U := by dsimp only [U]; positivity
      have hN_le_U : (N : ℝ) ≤ U := by
        have hNW_r : (N : ℝ) ≤ 2 * (W_of l : ℝ) := by exact_mod_cast hNW
        have hl43_ge1 : 1 ≤ (l : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow hl1 (by norm_num)
        dsimp only [U]
        nlinarith only [hNW_r, hWl, hl43_ge1, hW1_ge1]
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (12 * W1) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) := by
        calc Real.sqrt (N : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt hN_le_U
          _ = U ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow U
          _ = (12 * W1) ^ (1 / 2 : ℝ) * ((l : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
              dsimp only [U]; rw [Real.mul_rpow (by positivity) (by positivity)]
          _ = (12 * W1) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_mul hl_pos.le]; norm_num
      have hlog_le : Real.log (N : ℝ) ≤
          10 * (12 * W1) ^ (1 / 10 : ℝ) * (l : ℝ) ^ (2 / 15 : ℝ) := by
        calc Real.log (N : ℝ) ≤ Real.log U := Real.log_le_log (by positivity) hN_le_U
          _ ≤ (1 / 10 : ℝ)⁻¹ * U ^ (1 / 10 : ℝ) :=
              log_le_inv_mul_rpow hU_pos (by norm_num)
          _ = 10 * ((12 * W1) ^ (1 / 10 : ℝ) * ((l : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
              dsimp only [U]
              rw [Real.mul_rpow (by positivity) (by positivity)]
              ring
          _ = 10 * (12 * W1) ^ (1 / 10 : ℝ) * (l : ℝ) ^ (2 / 15 : ℝ) := by
              rw [← Real.rpow_mul hl_pos.le]; norm_num; ring
      have hprod_le : C_R * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
          K₂ * (l : ℝ) ^ (4 / 5 : ℝ) := by
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        calc C_R * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
            ≤ C_R * ((12 * W1) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ)) *
                (10 * (12 * W1) ^ (1 / 10 : ℝ) * (l : ℝ) ^ (2 / 15 : ℝ)) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hsqrt_le hCR_pos.le
              · exact hlog_le
              · exact hlogN_nn
              · positivity
          _ = K₂ * ((l : ℝ) ^ (2 / 3 : ℝ) * (l : ℝ) ^ (2 / 15 : ℝ)) := by
              dsimp only [K₂]; ring
          _ = K₂ * (l : ℝ) ^ (4 / 5 : ℝ) := by
              rw [← Real.rpow_add hl_pos]; norm_num
      have hK₂_le : K₂ ≤ (l : ℝ) ^ (1 / 10 : ℝ) := by
        have hceil_le : Nat.ceil ((max 1 K₂) ^ (10 : ℕ)) ≤ l :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hl)
        have hpow10 : (max 1 K₂) ^ (10 : ℕ) ≤ (l : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
        have hrpow := Real.rpow_le_rpow (by positivity) hpow10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast (max 1 K₂) 10, ← Real.rpow_mul (by positivity)] at hrpow
        norm_num at hrpow
        exact hrpow.2
      calc C_R * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ K₂ * (l : ℝ) ^ (4 / 5 : ℝ) := hprod_le
        _ ≤ (l : ℝ) ^ (1 / 10 : ℝ) * (l : ℝ) ^ (4 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right hK₂_le (by positivity)
        _ = (l : ℝ) ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_add hl_pos]; norm_num
    · intro l hl N hN_lt
      have hl_ge4 : 4 ≤ l := le_trans hL₀_ge4 hl
      have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hsqrt_ge2 : 2 ≤ Nat.ceil (Real.sqrt (l : ℝ)) := by
        by_contra hlt2
        have hc_le1 : (Nat.ceil (Real.sqrt (l : ℝ)) : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : Nat.ceil (Real.sqrt (l : ℝ)) ≤ 1)
        have h2_le_s : (2 : ℝ) ≤ Real.sqrt (l : ℝ) := by
          have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
          rw [h4]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl_ge4)
        have hle_c := Nat.le_ceil (Real.sqrt (l : ℝ))
        linarith only [hc_le1, h2_le_s, hle_c]
      rw [Nat.max_eq_right hsqrt_ge2] at hN_lt
      have hN_le : N ≤ Nat.ceil (Real.sqrt (l : ℝ)) := hN_lt.le
      have hB_pos : 2 ≤ B_short_of l := by
        dsimp only [B_short_of]
        have hnn : 0 ≤ (l : ℝ) ^ 17 * ((1 + W_of l : ℕ) : ℝ) ^ 2 := by positivity
        linarith only [hnn]
      have h2B_pow : 2 * B_short_of l ≤ (80 * W1 ^ 2 * (l : ℝ)) ^ (21 : ℕ) := by
        have hWl := (hW_bound (by omega : 1 ≤ l)).1
        have hl43_2 : (l : ℝ) ^ (4 / 3 : ℝ) ≤ (l : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (l : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
        have h1W : ((1 + W_of l : ℕ) : ℝ) ≤ 6 * W1 * (l : ℝ) ^ 2 := by
          push_cast
          have h1 : (W_of l : ℝ) ≤ 5 * W1 * (l : ℝ) ^ 2 :=
            hWl.trans (mul_le_mul_of_nonneg_left hl43_2 (by positivity))
          have hl2_ge1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
          nlinarith only [h1, hl2_ge1, hW1_ge1]
        have h1W_sq : ((1 + W_of l : ℕ) : ℝ) ^ 2 ≤ 36 * W1 ^ 2 * (l : ℝ) ^ 4 := by
          calc ((1 + W_of l : ℕ) : ℝ) ^ 2
              ≤ (6 * W1 * (l : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1W 2
            _ = 36 * W1 ^ 2 * (l : ℝ) ^ 4 := by ring
        have hl21_ge1 : 1 ≤ (l : ℝ) ^ 21 := one_le_pow₀ hl1
        have h2B_le : 2 * B_short_of l ≤ (80 * W1 ^ 2) * (l : ℝ) ^ 21 := by
          dsimp only [B_short_of]
          have hterm : (l : ℝ) ^ 17 * ((1 + W_of l : ℕ) : ℝ) ^ 2 ≤
              36 * W1 ^ 2 * (l : ℝ) ^ 21 := by
            calc (l : ℝ) ^ 17 * ((1 + W_of l : ℕ) : ℝ) ^ 2
                ≤ (l : ℝ) ^ 17 * (36 * W1 ^ 2 * (l : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_left h1W_sq (by positivity)
              _ = 36 * W1 ^ 2 * (l : ℝ) ^ 21 := by ring
          have hW1_sq_ge1 : 1 ≤ W1 ^ 2 := one_le_pow₀ hW1_ge1
          nlinarith only [hterm, hW1_sq_ge1, hl21_ge1]
        have h80_ge1 : 1 ≤ 80 * W1 ^ 2 := by
          have hW1_sq_ge1 : 1 ≤ W1 ^ 2 := one_le_pow₀ hW1_ge1
          linarith only [hW1_sq_ge1]
        have h80_pow : (80 * W1 ^ 2) ≤ (80 * W1 ^ 2) ^ (21 : ℕ) :=
          le_self_pow₀ h80_ge1 (by omega)
        calc 2 * B_short_of l
            ≤ (80 * W1 ^ 2) * (l : ℝ) ^ 21 := h2B_le
          _ ≤ (80 * W1 ^ 2) ^ 21 * (l : ℝ) ^ 21 :=
              mul_le_mul_of_nonneg_right h80_pow (by positivity)
          _ = (80 * W1 ^ 2 * (l : ℝ)) ^ 21 := (mul_pow _ _ 21).symm
      have hlog_2B : Real.log (2 * B_short_of l) ≤
          105 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (1 / 5 : ℝ) := by
        calc Real.log (2 * B_short_of l)
            ≤ Real.log ((80 * W1 ^ 2 * (l : ℝ)) ^ (21 : ℕ)) :=
              Real.log_le_log (by linarith only [hB_pos]) h2B_pow
          _ = 21 * Real.log (80 * W1 ^ 2 * (l : ℝ)) := by rw [Real.log_pow]; push_cast; rfl
          _ ≤ 21 * ((1 / 5 : ℝ)⁻¹ * (80 * W1 ^ 2 * (l : ℝ)) ^ (1 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (log_le_inv_mul_rpow (by positivity) (by norm_num)) (by norm_num)
          _ = 105 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (1 / 5 : ℝ) := by
              rw [Real.mul_rpow (by positivity) hl_pos.le]; ring
      have h2N2_le : ((2 + 2 * N : ℕ) : ℝ) ≤ 6 * (l : ℝ) ^ (1 / 2 : ℝ) := by
        have hceil_lt : (Nat.ceil (Real.sqrt (l : ℝ)) : ℝ) < Real.sqrt (l : ℝ) + 1 :=
          Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
        have hN_r : (N : ℝ) ≤ (Nat.ceil (Real.sqrt (l : ℝ)) : ℝ) := by exact_mod_cast hN_le
        rw [← Real.sqrt_eq_rpow]
        have hsqrt_ge1 : 1 ≤ Real.sqrt (l : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hl1
        push_cast
        linarith only [hceil_lt, hN_r, hsqrt_ge1]
      have hl710_ge1 : 1 ≤ (l : ℝ) ^ (7 / 10 : ℝ) := Real.one_le_rpow hl1 (by norm_num)
      have hlog80_le : Real.log 80 ≤ 80 * (l : ℝ) ^ (7 / 10 : ℝ) := by
        have h80 : Real.log 80 ≤ 80 := by
          have hexp := Real.add_one_le_exp (Real.log 80)
          rw [Real.exp_log (by norm_num)] at hexp
          linarith only [hexp]
        nlinarith only [h80, hl710_ge1]
      have hsum_log : Real.log 80 + ((2 + 2 * N : ℕ) : ℝ) * Real.log (2 * B_short_of l) ≤
          K₃ * (l : ℝ) ^ (7 / 10 : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (2 * B_short_of l) :=
          Real.log_nonneg (by linarith only [hB_pos])
        have hterm2 : ((2 + 2 * N : ℕ) : ℝ) * Real.log (2 * B_short_of l) ≤
            630 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (7 / 10 : ℝ) := by
          calc ((2 + 2 * N : ℕ) : ℝ) * Real.log (2 * B_short_of l)
              ≤ (6 * (l : ℝ) ^ (1 / 2 : ℝ)) *
                  (105 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (1 / 5 : ℝ)) :=
                mul_le_mul h2N2_le hlog_2B hlog_nn (by positivity)
            _ = 630 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) *
                  ((l : ℝ) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (1 / 5 : ℝ)) := by ring
            _ = 630 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (7 / 10 : ℝ) := by
                rw [← Real.rpow_add hl_pos]; norm_num
        calc Real.log 80 + ((2 + 2 * N : ℕ) : ℝ) * Real.log (2 * B_short_of l)
            ≤ 80 * (l : ℝ) ^ (7 / 10 : ℝ) +
                630 * (80 * W1 ^ 2) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (7 / 10 : ℝ) :=
              add_le_add hlog80_le hterm2
          _ = K₃ * (l : ℝ) ^ (7 / 10 : ℝ) := by dsimp only [K₃]; ring
      have hK₃_le : K₃ ≤ (l : ℝ) ^ (1 / 5 : ℝ) := by
        have hceil_le : Nat.ceil ((max 1 K₃) ^ (5 : ℕ)) ≤ l :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hl)
        have hpow5 : (max 1 K₃) ^ (5 : ℕ) ≤ (l : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
        have hrpow := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_natCast (max 1 K₃) 5, ← Real.rpow_mul (by positivity)] at hrpow
        norm_num at hrpow
        exact hrpow.2
      have hlog_lhs_le : Real.log (80 * (B_short_of l) ^ 2 * (2 * B_short_of l) ^ (2 * N)) ≤
          (l : ℝ) ^ (9 / 10 : ℝ) := by
        have hprod_le : 80 * (B_short_of l) ^ 2 * (2 * B_short_of l) ^ (2 * N) ≤
            80 * (2 * B_short_of l) ^ (2 + 2 * N) := by
          rw [pow_add]
          have hBsq : (B_short_of l) ^ 2 ≤ (2 * B_short_of l) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hB_pos]) (by linarith only [hB_pos]) 2
          have hp_nn : 0 ≤ (2 * B_short_of l) ^ (2 * N) :=
            pow_nonneg (by linarith only [hB_pos]) (2 * N)
          nlinarith only [hBsq, hp_nn]
        calc Real.log (80 * (B_short_of l) ^ 2 * (2 * B_short_of l) ^ (2 * N))
            ≤ Real.log (80 * (2 * B_short_of l) ^ (2 + 2 * N)) :=
              Real.log_le_log (by positivity) hprod_le
          _ = Real.log 80 + ((2 + 2 * N : ℕ) : ℝ) * Real.log (2 * B_short_of l) := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          _ ≤ K₃ * (l : ℝ) ^ (7 / 10 : ℝ) := hsum_log
          _ ≤ (l : ℝ) ^ (1 / 5 : ℝ) * (l : ℝ) ^ (7 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right hK₃_le (by positivity)
          _ = (l : ℝ) ^ (9 / 10 : ℝ) := by
              rw [← Real.rpow_add hl_pos]; norm_num
      rw [← Real.exp_log (show 0 < 80 * (B_short_of l) ^ 2 * (2 * B_short_of l) ^ (2 * N) by
        positivity)]
      exact Real.exp_le_exp.mpr hlog_lhs_le
  obtain ⟨L₀, _hL₀_ge4, hlong_thresh, hshort_thresh⟩ := hthresh_ex
  -- Choose uniform `C_tail`
  let C_sum : ℝ := 4 * C₂ + 242 * W1 ^ 2 * segProbConst C₂ 44
  let C_tail : ℝ := max C_sum ((L₀ : ℝ) ^ (15 : ℕ))
  have hCsum_pos : 0 < C_sum := by
    dsimp only [C_sum, segProbConst]; positivity
  have hCtail_pos : 0 < C_tail := lt_of_lt_of_le hCsum_pos (le_max_left _ _)
  refine ⟨C_tail, hCtail_pos, fun {k} S L_cut hL_cut => ?_⟩
  -- Case 1: `L_cut < L₀` — take `GoodDisk = ∅`
  by_cases hL_ge : L₀ ≤ L_cut
  swap
  · refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, ?_, fun _ hz => hz.elim⟩
    have hprob_univ : ((F.sec k).prob ∅ᶜ).toReal ≤ 1 := by
      rw [Set.compl_empty]
      have hlt : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
        unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
      have hu1 : (F.sec k).prob Set.univ = 1 := by
        dsimp only [ReturnSection.prob]
        rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
        exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt.ne
      rw [hu1, ENNReal.toReal_one]
    refine hprob_univ.trans ?_
    have hL_le_L0 : (L_cut : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (by omega : L_cut ≤ L₀)
    have hL_pos : (0 : ℝ) < (L_cut : ℝ) := by positivity
    have h15_eq : (L_cut : ℝ) ^ (-15 : ℝ) = ((L_cut : ℝ) ^ (15 : ℕ))⁻¹ := by
      rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    rw [h15_eq]
    have hpow_le : (L_cut : ℝ) ^ (15 : ℕ) ≤ (L₀ : ℝ) ^ (15 : ℕ) :=
      pow_le_pow_left₀ hL_pos.le hL_le_L0 15
    calc (1 : ℝ) = (L_cut : ℝ) ^ (15 : ℕ) * ((L_cut : ℝ) ^ (15 : ℕ))⁻¹ :=
          (mul_inv_cancel₀ (pow_pos hL_pos 15).ne').symm
      _ ≤ (L₀ : ℝ) ^ (15 : ℕ) * ((L_cut : ℝ) ^ (15 : ℕ))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ ≤ C_tail * ((L_cut : ℝ) ^ (15 : ℕ))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- Case 2: `L₀ ≤ L_cut` — intersect `F.goodCarrier k` with `StepBadAllᶜ` and `(⋃ d, LongBadD d)ᶜ`
  have hL_pos : (0 : ℝ) < (L_cut : ℝ) := by positivity
  have hL_ge1 : (1 : ℝ) ≤ (L_cut : ℝ) := by exact_mod_cast hL_cut
  have hL_rpow15 : ((L_cut : ℝ) ^ (15 : ℕ))⁻¹ = (L_cut : ℝ) ^ (-15 : ℝ) := by
    rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
  -- Sub-event A: Global polynomial step-bound envelope `StepBadAll`
  let StepCut (t : ℤ) : ℝ := (L_cut : ℝ) ^ 17 * ((1 + t.natAbs : ℕ) : ℝ) ^ 2
  let StepBadAt (t : ℤ) : Set Torus :=
    F.goodCarrier k ∩ { z : Torus | StepCut t < (F.sec k).stepBound (goodOrb F k z t) }
  let StepBadN (n : ℕ) : Set Torus := StepBadAt (n : ℤ) ∪ StepBadAt (-(n : ℤ))
  let StepBadAll : Set Torus := ⋃ n : ℕ, StepBadN n
  have hStepBadAt_meas : ∀ t : ℤ, MeasurableSet (StepBadAt t) := fun t =>
    (F.measurable_goodCarrier k).inter
      (measurableSet_lt measurable_const
        ((F.sec k).measurable_stepBound.comp (S.mp_goodOrb t).measurable))
  have hStepBadAll_meas : MeasurableSet StepBadAll :=
    MeasurableSet.iUnion (fun n => (hStepBadAt_meas (n : ℤ)).union (hStepBadAt_meas (-(n : ℤ))))
  have hStepBadAt_prob : ∀ t : ℤ,
      (F.sec k).prob (StepBadAt t) ≤
        ENNReal.ofReal (C₂ * (L_cut : ℝ) ^ (-15 : ℝ) * (((t.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro t
    let RawT : Set Torus := { w : Torus | StepCut t < (F.sec k).stepBound w }
    have hRaw_meas : MeasurableSet RawT :=
      measurableSet_lt measurable_const (F.sec k).measurable_stepBound
    have hpre_le : (F.sec k).prob (StepBadAt t) ≤ (F.sec k).prob RawT := by
      calc (F.sec k).prob (StepBadAt t)
          ≤ (F.sec k).prob ((fun z => goodOrb F k z t) ⁻¹' RawT) :=
            measure_mono (fun _ hz => hz.2)
        _ = (F.sec k).prob RawT :=
            (S.mp_goodOrb t).measure_preimage hRaw_meas.nullMeasurableSet
    have hCut_ge1 : 1 ≤ StepCut t := by
      dsimp only [StepCut]
      have h1 : (1 : ℝ) ≤ (L_cut : ℝ) ^ 17 := one_le_pow₀ hL_ge1
      have h2 : (1 : ℝ) ≤ ((1 + t.natAbs : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 1 + t.natAbs))
      nlinarith
    let u_t : ℝ := Real.log (StepCut t)
    have hu_nn : 0 ≤ u_t := Real.log_nonneg hCut_ge1
    have hRaw_sub : RawT ⊆ { w : Torus | u_t < Real.log ((F.sec k).stepBound w) } := by
      intro w hw
      exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one hCut_ge1) hw
    have htail := S.stepBound_log_tail u_t hu_nn
    have hexp_ut : Real.exp (-u_t) = (StepCut t)⁻¹ := by
      dsimp only [u_t]
      rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hCut_ge1)]
    rw [hexp_ut] at htail
    have hCut_inv_le : (StepCut t)⁻¹ ≤
        (L_cut : ℝ) ^ (-15 : ℝ) * (((t.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      dsimp only [StepCut]
      rw [mul_inv, ← hL_rpow15, show 1 + t.natAbs = t.natAbs + 1 by omega]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact inv_anti₀ (pow_pos hL_pos 15) (pow_le_pow_right₀ hL_ge1 (by omega))
    have hreal_le : ((F.sec k).prob (StepBadAt t)).toReal ≤
        C₂ * (L_cut : ℝ) ^ (-15 : ℝ) * (((t.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      calc ((F.sec k).prob (StepBadAt t)).toReal
          ≤ ((F.sec k).prob RawT).toReal := ENNReal.toReal_mono (S.prob_ne_top _) hpre_le
        _ ≤ ((F.sec k).prob { w : Torus | u_t < Real.log ((F.sec k).stepBound w) }).toReal :=
            ENNReal.toReal_mono (S.prob_ne_top _) (measure_mono hRaw_sub)
        _ ≤ C₂ * (StepCut t)⁻¹ := htail
        _ ≤ C₂ * ((L_cut : ℝ) ^ (-15 : ℝ) * (((t.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hCut_inv_le hC₂.le
        _ = C₂ * (L_cut : ℝ) ^ (-15 : ℝ) * (((t.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    rw [← ENNReal.ofReal_toReal (S.prob_ne_top (StepBadAt t))]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hStepBadAll_enn :
      (F.sec k).prob StepBadAll ≤ ENNReal.ofReal (4 * C₂ * (L_cut : ℝ) ^ (-15 : ℝ)) := by
    calc (F.sec k).prob StepBadAll
        ≤ ∑' n : ℕ, (F.sec k).prob (StepBadN n) := measure_iUnion_le StepBadN
      _ ≤ ∑' n : ℕ, ENNReal.ofReal
            ((2 * C₂ * (L_cut : ℝ) ^ (-15 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          have h1 := hStepBadAt_prob (n : ℤ)
          have h2 := hStepBadAt_prob (-(n : ℤ))
          simp only [Int.natAbs_natCast, Int.natAbs_neg] at h1 h2
          calc (F.sec k).prob (StepBadN n)
              ≤ (F.sec k).prob (StepBadAt (n : ℤ)) + (F.sec k).prob (StepBadAt (-(n : ℤ))) :=
                measure_union_le _ _
            _ ≤ ENNReal.ofReal (C₂ * (L_cut : ℝ) ^ (-15 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
                  ENNReal.ofReal (C₂ * (L_cut : ℝ) ^ (-15 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
                add_le_add h1 h2
            _ = ENNReal.ofReal ((2 * C₂ * (L_cut : ℝ) ^ (-15 : ℝ)) *
                  (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
      _ ≤ ENNReal.ofReal (2 * (2 * C₂ * (L_cut : ℝ) ^ (-15 : ℝ))) :=
          tsum_ofReal_inv_succ_sq_le (by positivity)
      _ = ENNReal.ofReal (4 * C₂ * (L_cut : ℝ) ^ (-15 : ℝ)) := by congr 1; ring
  -- Sub-event B: Countable union of long-segment bad sets `LongBadD d` (`l = L_cut + d`)
  let PairBad (t₁ t₂ : ℤ) : Set Torus :=
    if h2 : 2 ≤ (t₂ - t₁).toNat then
      Classical.choose (S.exists_measurable_segment_transfer_disk 44 h2)
    else ∅
  have hPairBad_meas : ∀ t₁ t₂ : ℤ, MeasurableSet (PairBad t₁ t₂) := by
    intro t₁ t₂
    dsimp only [PairBad]
    split_ifs with h2
    · exact (Classical.choose_spec (S.exists_measurable_segment_transfer_disk 44 h2)).1
    · exact MeasurableSet.empty
  let LongPairs (l : ℕ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(W_of l : ℤ)) (W_of l : ℤ)) ×ˢ
      (Finset.Icc (-(W_of l : ℤ)) (W_of l : ℤ))).filter
      (fun p : ℤ × ℤ => max 2 (Nat.ceil (Real.sqrt (l : ℝ))) ≤ (p.2 - p.1).toNat)
  let LongBadD (d : ℕ) : Set Torus :=
    ⋃ p ∈ LongPairs (L_cut + d), PairBad p.1 p.2
  let LongBadAll : Set Torus := ⋃ d : ℕ, LongBadD d
  have hLongBadAll_meas : MeasurableSet LongBadAll :=
    MeasurableSet.iUnion (fun d =>
      Finset.measurableSet_biUnion (LongPairs (L_cut + d)) (fun p _ => hPairBad_meas p.1 p.2))
  have hLongBadD_enn : ∀ d : ℕ,
      (F.sec k).prob (LongBadD d) ≤
        ENNReal.ofReal ((121 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) *
          (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro d
    let l : ℕ := L_cut + d
    have hl_ge1 : 1 ≤ l := by dsimp only [l]; omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
    have hsum_enn : (F.sec k).prob (LongBadD d) ≤
        ∑ p ∈ LongPairs l, (F.sec k).prob (PairBad p.1 p.2) :=
      measure_biUnion_finset_le (LongPairs l) _
    have hfin_sum : (∑ p ∈ LongPairs l, (F.sec k).prob (PairBad p.1 p.2)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun p _ => S.prob_ne_top _)
    have hp_prob : ∀ p ∈ LongPairs l,
        ((F.sec k).prob (PairBad p.1 p.2)).toReal ≤
          segProbConst C₂ 44 * ((l : ℝ) ^ 22)⁻¹ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have h2 : 2 ≤ (p.2 - p.1).toNat := (le_max_left 2 _).trans hp.2
      have hsqrt_le : Real.sqrt (l : ℝ) ≤ ((p.2 - p.1).toNat : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 2 _).trans hp.2))
      have hl_le_sq : (l : ℝ) ≤ ((p.2 - p.1).toNat : ℝ) ^ 2 := by
        calc (l : ℝ) = (Real.sqrt (l : ℝ)) ^ 2 := (Real.sq_sqrt hl_pos.le).symm
          _ ≤ ((p.2 - p.1).toNat : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have hl22_le : (l : ℝ) ^ 22 ≤ ((p.2 - p.1).toNat : ℝ) ^ 44 := by
        calc (l : ℝ) ^ 22 ≤ (((p.2 - p.1).toNat : ℝ) ^ 2) ^ 22 :=
              pow_le_pow_left₀ hl_pos.le hl_le_sq 22
          _ = ((p.2 - p.1).toNat : ℝ) ^ 44 := (pow_mul _ 2 22).symm
      have hPair_eq : PairBad p.1 p.2 =
          Classical.choose (S.exists_measurable_segment_transfer_disk 44 h2) := by
        dsimp only [PairBad]; split_ifs; rfl
      rw [hPair_eq]
      have hsp := (Classical.choose_spec (S.exists_measurable_segment_transfer_disk 44 h2)).2.2.1
      have hseg_nn : 0 ≤ segProbConst C₂ 44 := by
        dsimp only [segProbConst]; positivity
      exact hsp.trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hl_pos 22) hl22_le) hseg_nn)
    have hcard_le : ((LongPairs l).card : ℝ) ≤ 121 * W1 ^ 2 * (l : ℝ) ^ 3 := by
      have hsub_card : (LongPairs l).card ≤
          ((Finset.Icc (-(W_of l : ℤ)) (W_of l : ℤ)) ×ˢ
            (Finset.Icc (-(W_of l : ℤ)) (W_of l : ℤ))).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_product, Int.card_Icc] at hsub_card
      have hto : ((W_of l : ℤ) + 1 - -(W_of l : ℤ)).toNat = 2 * W_of l + 1 := by omega
      rw [hto, ← sq] at hsub_card
      exact (show ((LongPairs l).card : ℝ) ≤ ((2 * W_of l + 1 : ℕ) : ℝ) ^ 2 by
        exact_mod_cast hsub_card).trans (hW_bound hl_ge1).2
    have hseg_nn : 0 ≤ segProbConst C₂ 44 := by dsimp only [segProbConst]; positivity
    have hreal_d : ((F.sec k).prob (LongBadD d)).toReal ≤
        (121 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) *
          (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      calc ((F.sec k).prob (LongBadD d)).toReal
          ≤ (∑ p ∈ LongPairs l, (F.sec k).prob (PairBad p.1 p.2)).toReal :=
            ENNReal.toReal_mono hfin_sum hsum_enn
        _ = ∑ p ∈ LongPairs l, ((F.sec k).prob (PairBad p.1 p.2)).toReal :=
            ENNReal.toReal_sum (fun p _ => S.prob_ne_top _)
        _ ≤ ∑ _p ∈ LongPairs l, (segProbConst C₂ 44 * ((l : ℝ) ^ 22)⁻¹) :=
            Finset.sum_le_sum hp_prob
        _ = ((LongPairs l).card : ℝ) * (segProbConst C₂ 44 * ((l : ℝ) ^ 22)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (121 * W1 ^ 2 * (l : ℝ) ^ 3) * (segProbConst C₂ 44 * ((l : ℝ) ^ 22)⁻¹) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 121 * W1 ^ 2 * segProbConst C₂ 44 * ((l : ℝ) ^ 19)⁻¹ := by
            have hsplit22 : (l : ℝ) ^ 22 = (l : ℝ) ^ 19 * (l : ℝ) ^ 3 := by ring
            rw [hsplit22]
            have hl3_ne : (l : ℝ) ^ 3 ≠ 0 := (pow_pos hl_pos 3).ne'
            have hl19_ne : (l : ℝ) ^ 19 ≠ 0 := (pow_pos hl_pos 19).ne'
            field_simp [hl3_ne, hl19_ne]
        _ ≤ (121 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) *
              (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            have hl19_ge : (L_cut : ℝ) ^ 15 * ((d + 1 : ℕ) : ℝ) ^ 2 ≤ (l : ℝ) ^ 19 := by
              have hLl : (L_cut : ℝ) ≤ (l : ℝ) := by
                exact_mod_cast (Nat.le_add_right L_cut d)
              have hdl : ((d + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by
                exact_mod_cast (by dsimp only [l]; omega : d + 1 ≤ l)
              calc (L_cut : ℝ) ^ 15 * ((d + 1 : ℕ) : ℝ) ^ 2
                  ≤ (l : ℝ) ^ 15 * (l : ℝ) ^ 2 :=
                    mul_le_mul (pow_le_pow_left₀ hL_pos.le hLl 15)
                      (pow_le_pow_left₀ (by positivity) hdl 2) (by positivity) (by positivity)
                _ = (l : ℝ) ^ 17 := (pow_add (l : ℝ) 15 2).symm
                _ ≤ (l : ℝ) ^ 19 := pow_le_pow_right₀ (by exact_mod_cast hl_ge1) (by omega)
            have hinv19 : ((l : ℝ) ^ 19)⁻¹ ≤
                (L_cut : ℝ) ^ (-15 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              rw [← hL_rpow15, ← mul_inv]
              exact inv_anti₀ (by positivity) hl19_ge
            calc 121 * W1 ^ 2 * segProbConst C₂ 44 * ((l : ℝ) ^ 19)⁻¹
                ≤ 121 * W1 ^ 2 * segProbConst C₂ 44 *
                    ((L_cut : ℝ) ^ (-15 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left hinv19 (by positivity)
              _ = (121 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) *
                    (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    rw [← ENNReal.ofReal_toReal (S.prob_ne_top (LongBadD d))]
    exact ENNReal.ofReal_le_ofReal hreal_d
  have hLongBadAll_enn :
      (F.sec k).prob LongBadAll ≤
        ENNReal.ofReal (242 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) := by
    calc (F.sec k).prob LongBadAll
        ≤ ∑' d : ℕ, (F.sec k).prob (LongBadD d) := measure_iUnion_le LongBadD
      _ ≤ ∑' d : ℕ, ENNReal.ofReal
            ((121 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) *
              (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          ENNReal.tsum_le_tsum hLongBadD_enn
      _ ≤ ENNReal.ofReal
            (2 * (121 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ))) :=
          tsum_ofReal_inv_succ_sq_le (by dsimp only [segProbConst]; positivity)
      _ = ENNReal.ofReal (242 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) := by
          congr 1; ring
  -- Assemble `GoodDisk := F.goodCarrier k \ (StepBadAll ∪ LongBadAll)`
  let GoodDisk : Set Torus := F.goodCarrier k \ (StepBadAll ∪ LongBadAll)
  have hGood_meas : MeasurableSet GoodDisk :=
    (F.measurable_goodCarrier k).diff (hStepBadAll_meas.union hLongBadAll_meas)
  have hGood_sub : GoodDisk ⊆ F.goodCarrier k := Set.sdiff_subset
  have hGood_compl_prob : ((F.sec k).prob GoodDiskᶜ).toReal ≤
      C_tail * (L_cut : ℝ) ^ (-15 : ℝ) := by
    have hlt_carr : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by
      unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
    have hu1 : (F.sec k).prob Set.univ = 1 := by
      dsimp only [ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt_carr.ne
    have hgc_compl0 : (F.sec k).prob (F.goodCarrier k)ᶜ = 0 := by
      have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.measurable_goodCarrier k)
      rw [S.prob_goodCarrier, hu1] at hadd
      have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.goodCarrier k)ᶜ = 1 + 0 := by
        rw [add_zero]; exact hadd
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
    have hcompl_sub : GoodDiskᶜ ⊆ (F.goodCarrier k)ᶜ ∪ (StepBadAll ∪ LongBadAll) := by
      intro z hz
      by_cases hzg : z ∈ F.goodCarrier k
      · right
        by_contra hnb
        exact hz ⟨hzg, hnb⟩
      · exact Or.inl hzg
    have henn : (F.sec k).prob GoodDiskᶜ ≤
        ENNReal.ofReal (C_sum * (L_cut : ℝ) ^ (-15 : ℝ)) := by
      calc (F.sec k).prob GoodDiskᶜ
          ≤ (F.sec k).prob ((F.goodCarrier k)ᶜ ∪ (StepBadAll ∪ LongBadAll)) :=
            measure_mono hcompl_sub
        _ ≤ (F.sec k).prob (F.goodCarrier k)ᶜ +
              ((F.sec k).prob StepBadAll + (F.sec k).prob LongBadAll) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ = (F.sec k).prob StepBadAll + (F.sec k).prob LongBadAll := by
            rw [hgc_compl0, zero_add]
        _ ≤ ENNReal.ofReal (4 * C₂ * (L_cut : ℝ) ^ (-15 : ℝ)) +
              ENNReal.ofReal (242 * W1 ^ 2 * segProbConst C₂ 44 * (L_cut : ℝ) ^ (-15 : ℝ)) :=
            add_le_add hStepBadAll_enn hLongBadAll_enn
        _ = ENNReal.ofReal (C_sum * (L_cut : ℝ) ^ (-15 : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity)
              (by dsimp only [segProbConst]; positivity)]
            dsimp only [C_sum]; congr 1; ring
    calc ((F.sec k).prob GoodDiskᶜ).toReal
        ≤ (ENNReal.ofReal (C_sum * (L_cut : ℝ) ^ (-15 : ℝ))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
      _ = C_sum * (L_cut : ℝ) ^ (-15 : ℝ) :=
          ENNReal.toReal_ofReal (by positivity)
      _ ≤ C_tail * (L_cut : ℝ) ^ (-15 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨GoodDisk, hGood_meas, hGood_sub, hGood_compl_prob, ?_⟩
  -- Verify `HasScaleTransferDisks F k (goodOrb F k z₀) 0 W_const (L_cut : ℝ)` for `z₀ ∈ GoodDisk`
  intro z₀ hz₀ m hm t₁ t₂ a h₁ h₂ ht₁ ht₂
  have hz₀_good : z₀ ∈ F.goodCarrier k := hz₀.1
  have hz₀_not_step : z₀ ∉ StepBadAll := fun hs => hz₀.2 (Or.inl hs)
  have hz₀_not_long : z₀ ∉ LongBadAll := fun hl => hz₀.2 (Or.inr hl)
  let l : ℕ := Nat.floor m
  have hm_nn : 0 ≤ m := le_trans (by positivity) hm
  have hL_le_l : L_cut ≤ l := Nat.le_floor hm
  have hl_ge_L₀ : L₀ ≤ l := le_trans hL_ge hL_le_l
  have hl_ge1 : 1 ≤ l := le_trans hL_cut hL_le_l
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hl_le_m : (l : ℝ) ≤ m := Nat.floor_le hm_nn
  have hm_lt_2l : m ≤ 2 * (l : ℝ) := by
    have hlt1 : m < (l : ℝ) + 1 := Nat.lt_floor_add_one m
    have hl1_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge1
    linarith only [hlt1, hl1_r]
  have hm43_le : W_const * m ^ (4 / 3 : ℝ) ≤ 4 * W_const * (l : ℝ) ^ (4 / 3 : ℝ) := by
    have h1 : m ^ (4 / 3 : ℝ) ≤ (2 * (l : ℝ)) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow hm_nn hm_lt_2l (by norm_num)
    have h2 : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 4 := by norm_num
    rw [Real.mul_rpow zero_le_two hl_pos.le] at h1
    have h3 : (2 : ℝ) ^ (4 / 3 : ℝ) * (l : ℝ) ^ (4 / 3 : ℝ) ≤ 4 * (l : ℝ) ^ (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    exact (mul_le_mul_of_nonneg_left (h1.trans h3) hW.le).trans_eq (by ring)
  have ht₁_abs : t₁.natAbs ≤ W_of l := by
    have h1 : (t₁.natAbs : ℝ) ≤ (W_of l : ℝ) := by
      simpa only [sub_zero] using (ht₁.trans hm43_le).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have ht₂_abs : t₂.natAbs ≤ W_of l := by
    have h1 : (t₂.natAbs : ℝ) ≤ (W_of l : ℝ) := by
      simpa only [sub_zero] using (ht₂.trans hm43_le).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have ht₁_Icc : t₁ ∈ Finset.Icc (-(W_of l : ℤ)) (W_of l : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have ht₂_Icc : t₂ ∈ Finset.Icc (-(W_of l : ℤ)) (W_of l : ℤ) := by
    rw [Finset.mem_Icc]; omega
  let N : ℕ := (t₂ - t₁).toNat
  have hN_le_2W : N ≤ 2 * W_of l := by
    rw [Finset.mem_Icc] at ht₁_Icc ht₂_Icc
    dsimp only [N]; omega
  let I_seg : Finset ℤ := Finset.Icc t₁ t₂
  let h_ne : I_seg.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩
  let M_max : ℝ := Finset.sup' I_seg h_ne
    (fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z₀) a i))
  let rad : ℝ := Real.exp (-(m ^ (9 / 10 : ℝ))) / M_max
  have hl910_le_m : (l : ℝ) ^ (9 / 10 : ℝ) ≤ m ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow hl_pos.le hl_le_m (by norm_num)
  -- Dichotomy: long segments (`N ≥ max 2 ⌈√l⌉`) vs short segments (`N < max 2 ⌈√l⌉`)
  by_cases hN_long : max 2 (Nat.ceil (Real.sqrt (l : ℝ))) ≤ N
  · have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN_long
    let d : ℕ := l - L_cut
    have hld : L_cut + d = l := Nat.add_sub_of_le hL_le_l
    have hp_in : (t₁, t₂) ∈ LongPairs (L_cut + d) := by
      rw [hld]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁_Icc, ht₂_Icc⟩, hN_long⟩
    have hz₀_not_pair : z₀ ∉ PairBad t₁ t₂ := fun hp =>
      hz₀_not_long (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion₂.mpr ⟨(t₁, t₂), hp_in, hp⟩⟩)
    have hPair_eq : PairBad t₁ t₂ =
        Classical.choose (S.exists_measurable_segment_transfer_disk 44 hN2) := by
      dsimp only [PairBad]; split_ifs with h
      · rfl
      · exact (h hN2).elim
    rw [hPair_eq] at hz₀_not_pair
    have hseg_spec := (Classical.choose_spec
      (S.exists_measurable_segment_transfer_disk 44 hN2)).2.2.2
      z₀ ⟨hz₀_good, hz₀_not_pair⟩ a (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
    obtain ⟨hv_seg, hder_seg⟩ := hseg_spec
    let r_seg : ℝ := Real.exp (-segRadiusConst 44 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
    have hexp_le : segRadiusConst 44 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ m ^ (9 / 10 : ℝ) :=
      (hlong_thresh hl_ge_L₀ hN2 hN_le_2W).trans hl910_le_m
    have hMa_ge1 : 1 ≤ M_max := by
      have h1 : 1 ≤ eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z₀) a a) := by
        apply one_le_eucOpNorm_of_det_abs_ge_one
        rw [transferMat_det_eq_one (fun t => (S.good_germs _ (S.orb_mem hz₀_good t)).2.2.2.2.1),
          abs_one]
      exact h1.trans (Finset.le_sup'
        (f := fun i => eucOpNorm (transferMat ((F.sec k).returnDeriv) (goodOrb F k z₀) a i))
        (Finset.mem_Icc.mpr ⟨h₁, h₂⟩))
    have hrad_le_rseg : rad ≤ r_seg / M_max := by
      dsimp only [rad, r_seg]
      apply div_le_div_of_nonneg_right _ (le_trans zero_le_one hMa_ge1)
      exact Real.exp_le_exp.mpr (by linarith only [hexp_le])
    have hrad_pos : 0 < rad :=
      div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hMa_ge1)
    have hv_rad : S.HasValidContinuation z₀ a t₁ t₂ rad := by
      obtain ⟨hz_g, ha1, ha2, _, hmarg⟩ := hv_seg
      exact ⟨hz_g, ha1, ha2, hrad_pos,
        fun i hi1 hi2 ζ hζ => hmarg i hi1 hi2 ζ (cBall_mono hrad_pos.le hrad_le_rseg hζ)⟩
    refine S.pack_scaleTransferDisk_witness hv_rad fun i hi ζ hζ => ?_
    intro T_ai p q
    have hd := hder_seg i hi ζ (cBall_mono hrad_pos.le hrad_le_rseg hζ) p q
    have hrseg_inv_le : r_seg⁻¹ ≤ Real.exp (m ^ (9 / 10 : ℝ)) := by
      dsimp only [r_seg]
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hexp_le])
    have hT_nn : 0 ≤ eucOpNorm T_ai := norm_nonneg _
    have hMa_nn : 0 ≤ M_max := le_trans zero_le_one hMa_ge1
    refine hd.trans ?_
    calc (1 / 10 : ℝ) * eucOpNorm T_ai * (M_max * cNorm ζ / r_seg)
        = (1 / 10 : ℝ) * r_seg⁻¹ * (eucOpNorm T_ai * (M_max * cNorm ζ)) := by ring
      _ ≤ 1 * Real.exp (m ^ (9 / 10 : ℝ)) * (eucOpNorm T_ai * (M_max * cNorm ζ)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hT_nn (mul_nonneg hMa_nn (cNorm_nonneg ζ)))
          exact mul_le_mul (by norm_num) hrseg_inv_le (inv_nonneg.mpr (Real.exp_pos _).le) zero_le_one
      _ = eucOpNorm T_ai * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * cNorm ζ) := by ring
  · push Not at hN_long
    have hB_short2 : 2 ≤ B_short_of l := by
      dsimp only [B_short_of]
      have hnn : 0 ≤ (l : ℝ) ^ 17 * ((1 + W_of l : ℕ) : ℝ) ^ 2 := by positivity
      linarith only [hnn]
    have hB_z₀ : ∀ j : ℤ, t₁ ≤ j → j < t₂ →
        (F.sec k).stepBound (goodOrb F k z₀ j) ≤ B_short_of l := by
      intro j hj1 hj2
      have hj_le_Cut : (F.sec k).stepBound (goodOrb F k z₀ j) ≤ StepCut j := by
        by_contra hgt
        push Not at hgt
        apply hz₀_not_step
        refine Set.mem_iUnion.mpr ⟨j.natAbs, ?_⟩
        rcases Int.natAbs_eq j with hj_eq | hj_eq
        · left; rw [← hj_eq]; exact ⟨hz₀_good, hgt⟩
        · right; rw [← hj_eq]; exact ⟨hz₀_good, hgt⟩
      refine hj_le_Cut.trans ?_
      dsimp only [StepCut, B_short_of]
      rw [Finset.mem_Icc] at ht₁_Icc ht₂_Icc
      have hj_abs : j.natAbs ≤ W_of l := by omega
      have hLl : (L_cut : ℝ) ≤ (l : ℝ) := by exact_mod_cast hL_le_l
      have h1j : ((1 + j.natAbs : ℕ) : ℝ) ≤ ((1 + W_of l : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 + j.natAbs ≤ 1 + W_of l)
      have hmul : (L_cut : ℝ) ^ 17 * ((1 + j.natAbs : ℕ) : ℝ) ^ 2 ≤
          (l : ℝ) ^ 17 * ((1 + W_of l : ℕ) : ℝ) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hL_pos.le hLl 17)
          (pow_le_pow_left₀ (by positivity) h1j 2) (by positivity) (by positivity)
      linarith only [hmul]
    have hsmall_m : 80 * (B_short_of l) ^ 2 * (2 * B_short_of l) ^ (2 * N) ≤
        Real.exp (m ^ (9 / 10 : ℝ)) :=
      (hshort_thresh hl_ge_L₀ hN_long).trans (Real.exp_le_exp.mpr hl910_le_m)
    obtain ⟨hv_sh, hder_sh⟩ :=
      S.short_segment_transfer_disk hz₀_good h₁ h₂ hB_short2 hB_z₀ hsmall_m
    exact S.pack_scaleTransferDisk_witness hv_sh hder_sh

/-- Any valid two-sided orbit `orb : ℤ → Torus` in `F.goodCarrier k` whose exterior point
`orb e_ext` satisfies `HasScaleTransferDisks F k (goodOrb F k (orb e_ext)) 0 W_const m_cut`
satisfies `HasScaleTransferDisks F k orb e_ext W_const m_cut`. -/
lemma SectionStageData.hasScaleTransferDisks_at_ext
    {k : ℝ} (S : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {orb : ℤ → Torus}
    (hmem : ∀ t : ℤ, orb t ∈ F.goodCarrier k)
    (hstep : ∀ t : ℤ, orb (t + 1) = (F.sec k).returnMap (orb t))
    {e_ext : ℤ} {W_const m_cut : ℝ}
    (h0 : HasScaleTransferDisks F k (goodOrb F k (orb e_ext)) 0 W_const m_cut) :
    HasScaleTransferDisks F k orb e_ext W_const m_cut := by
  apply hasScaleTransferDisks_of_centered F
  have horb_eq : (fun s : ℤ => orb (e_ext + s)) = goodOrb F k (orb e_ext) := by
    funext s
    have heq := eq_goodOrb_sub_of_step F
      (fun w hw => (S.good_germs w hw).1)
      (fun w hw => (S.good_germs w hw).2.1)
      (fun w hw => (S.good_germs w hw).2.2.1)
      (fun w hw => (S.good_germs w hw).2.2.2.1)
      hmem hstep e_ext (e_ext + s)
    simpa only [add_sub_cancel_left] using heq
  rwa [horb_eq]

end ScaleTransferDisks

end SmallParameterStandardMap.Excursions
