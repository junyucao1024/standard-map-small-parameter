module

public import SmallParameterStandardMap.Convergence.R27.Step7a2_LusinProfileEval

@[expose] public section

/-!
# R27 Step 7a3 (`R26` Grid Profile Data, Polynomial Cancellation `(7)`, & Base Covariance)

Provides the two structural identities entering `R26` eq. `(8)` (`R26` L176–205):
1. `GoodCurveCode` & `borelProfileCode_recenterCode_covariant`: outside a Lebesgue-null set `N`,
   recentering `c` by `a ∉ N` shifts `borelProfileCode γ` by a degree-`≤ 4` polynomial.
2. `R26GridProfileData`: bundles degree-`≤ q` (`4 ≤ q`) single-pair tensor separation (`Step3`)
   and canonical profile covariance modulo degree-`≤ 4` polynomials on an `R26SamplingBridge`.
3. `tendsto_prob_shifted_grid_diff_zero`: equation `(7)` — the mixed `(q + 1) × (q + 1)`
   binomial difference `shiftedGridDiff` of shifted row/column profiles vanishes with probability `→ 1`.
4. `ae_base_recentered_grid_diff_eq`: the mixed `(q + 1) × (q + 1)` binomial difference
   `recenteredBaseGridDiff` of recentered base profiles equals `gridDiffDiscrepancy` a.s.
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2
  SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5 SmallParameterStandardMap.R27.Step6

/-! ## 1. `CrossingCode`-level recentering covariance for `borelProfileCode` -/

/-- A `CrossingCode` `c` comes from a regular `BorelGoodCurve` crossing representative `X`. -/
def GoodCurveCode (γ : ℝ) (c : CrossingCode) : Prop :=
  ∃ (X : LabeledCrossing γ) (χ : ℝ), X.encode = c ∧
    IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ ∧
    BorelGoodCurve (diagFrameMat X.label.multiplier) X.label.scale X.label.schedule X.point X.Y

/-- Outside a measurable Lebesgue-null set `N`, recentering `c` by `a ∉ N` shifts `borelProfileCode γ`
by a degree-`≤ 4` polynomial at every `x` with `a + x ∉ N`. -/
lemma borelProfileCode_recenterCode_covariant {γ : ℝ} (hR23 : RegularProfilesProp)
    {c : CrossingCode} (hgood : GoodCurveCode γ c) :
    ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧
      ∀ a : ℝ, a ∉ N → ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
        ∀ x : ℝ, a + x ∉ N →
          borelProfileCode γ (borelRecenterCode γ c a) x =
            borelProfileCode γ c (a + x) + P.eval x := by
  rcases hgood with ⟨X, χ, rfl, hreg, hbg⟩
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagFrameMat X.label.multiplier
  have hBdet : B.det = X.label.multiplier := diagFrameMat_det X.label.multiplier
  have hBne : B.det ≠ 0 := by rw [hBdet]; exact X.label.multiplier_ne_zero
  obtain ⟨⟨C, _, _⟩, _, _, _⟩ :=
    (hR23.1 X.label.schedule X.label.scale B X.label.scale_pos hBne).1
      X.point (canonicalRadianLift X.point.2) X.E X.Y χ
      (radianLiftProj_canonicalRadianLift X.point.2) hreg (by rw [hBdet]; exact X.bracket_one)
  have hΓ_eq : borelGamma X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.Y 0 = C.Γ 0 :=
    funext fun t => (borelGamma_eq_of_regular hR23 X.label.scale_pos hBne
      (by rw [hBdet]; exact X.bracket_one) (by simpa using hreg)).2 C 0 t
  have hdΓ_eq : borelGammaDeriv X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.Y 0 = deriv (C.Γ 0) :=
    funext fun t => (borelShearSeries_eq_of_regular hR23 X.label.scale_pos hBne
      (by rw [hBdet]; exact X.bracket_one) (by simpa using hreg) C).1 0 t
  have hae_reg : ∀ᵐ t ∂(volume : Measure ℝ),
      B.det * det2 (borelCurveE B X.label.scale X.label.schedule X.point.1
        (canonicalRadianLift X.point.2) X.Y t) (deriv (C.Γ 0) t) = 1 ∧
      ∃ χ_t : ℝ, IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj (C.Γ 0 t))
        (borelCurveE B X.label.scale X.label.schedule X.point.1 (canonicalRadianLift X.point.2) X.Y t)
        (deriv (C.Γ 0) t) χ_t := by
    filter_upwards [hbg.2.1] with t ht
    rwa [hΓ_eq, hdΓ_eq] at ht
  obtain ⟨N, hN_sub, hN_m, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_reg)
  refine ⟨N, hN_m, hN_zero, fun a ha => ?_⟩
  have ha_reg : B.det * det2 (borelCurveE B X.label.scale X.label.schedule X.point.1
      (canonicalRadianLift X.point.2) X.Y a) (deriv (C.Γ 0) a) = 1 ∧
      ∃ χ_a : ℝ, IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj (C.Γ 0 a))
        (borelCurveE B X.label.scale X.label.schedule X.point.1 (canonicalRadianLift X.point.2) X.Y a)
        (deriv (C.Γ 0) a) χ_a := by
    by_contra hnot; exact ha (hN_sub hnot)
  rcases ha_reg with ⟨hbr_a, χ_a, hreg_a⟩
  set E_a := borelCurveE B X.label.scale X.label.schedule X.point.1 (canonicalRadianLift X.point.2) X.Y a
  let C_cast : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.E X.Y X.label.multiplier :=
    { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
      transport := C.transport, decay := C.decay,
      normalization := fun t => by simpa [hBdet] using C.normalization t }
  have hbr_a' : X.label.multiplier * det2 E_a (deriv (C_cast.Γ 0) a) = 1 := by
    change X.label.multiplier * det2 E_a (deriv (C.Γ 0) a) = 1
    rw [← hBdet]; exact hbr_a
  have hspec := borelRecenter_spec hR23 hreg (t := a) C_cast hbr_a' hreg_a
  let W_a : LabeledCrossing γ :=
    LabeledCrossing.mk X.label (X.point.1, radianLiftProj (C.Γ 0 a)) E_a (deriv (C.Γ 0) a)
      (by rw [← hBdet]; exact hbr_a)
  let m_a : ℤ := lastGeOneDateCode γ W_a.encode
  have hW_ab_eq : (LabeledCrossing.mk X.label (X.point.1, radianLiftProj (C.Γ 0 a))
      ((1 : ℝ)⁻¹ • E_a) ((1 : ℝ) • deriv (C.Γ 0) a)
      (by simpa [← hBdet] using hbr_a)).shiftDate m_a =
      toLastGeOneSection W_a := by
    unfold toLastGeOneSection; congr 1
    dsimp only [W_a]; congr 1 <;> simp only [inv_one, one_smul]
  obtain ⟨P, hP_deg, hP_eq⟩ := profile_affine_covariant hR23 hBdet hreg C (a := a) (b := 1)
    zero_lt_one hbr_a hreg_a m_a
  refine ⟨P, hP_deg, fun x hax => ?_⟩
  have hax_reg : B.det * det2 (borelCurveE B X.label.scale X.label.schedule X.point.1
      (canonicalRadianLift X.point.2) X.Y (a + x)) (deriv (C.Γ 0) (a + x)) = 1 ∧
      ∃ χ_x : ℝ, IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj (C.Γ 0 (a + x)))
        (borelCurveE B X.label.scale X.label.schedule X.point.1 (canonicalRadianLift X.point.2) X.Y (a + x))
        (deriv (C.Γ 0) (a + x)) χ_x := by
    by_contra hnot; exact hax (hN_sub hnot)
  rcases hax_reg with ⟨hbr_x, χ_x, hreg_x⟩
  have hrec_code : borelRecenterCode γ X.encode a = (toLastGeOneSection W_a).encode := by
    dsimp only at hspec
    rw [← hspec.2.1, hspec.1]
  rw [hrec_code, borelProfileCode_encode, borelProfileCode_encode]
  have hmul_eq : (toLastGeOneSection W_a).label.multiplier = X.label.multiplier := by
    have hlab : ∀ (m : ℤ) (W : LabeledCrossing γ), (W.shiftDate m).label = W.label := fun m W =>
      Int.induction_on m rfl
        (fun k ih => by rw [shiftDate_succ]; exact ih)
        (fun k ih => by rw [shiftDate_pred]; exact ih)
    exact congrArg (fun L => L.multiplier) (hlab _ W_a)
  rw [hmul_eq, ← hW_ab_eq]
  have hcov := hP_eq x _ χ_x (by simpa [one_mul] using hbr_x) (by simpa [one_mul] using hreg_x)
  simpa [B, one_pow, inv_one, one_mul] using hcov

/-- Degree bound for polynomial composition with a linear polynomial `C a + C b * X`. -/
lemma natDegree_comp_affine_le (P : Polynomial ℝ) (a b : ℝ) :
    (P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree ≤ P.natDegree := by
  have hlin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  exact Polynomial.natDegree_comp_le.trans (by nlinarith)

/-! ## 2. Grid profile data & mixed binomial difference definitions -/

/-- Bundles the degree-`≤ q` (`4 ≤ q`) single-pair tensor separation (`Step3`) and canonical
profile covariance modulo degree-`≤ 4` polynomials on an `R26SamplingBridge`. -/
structure R26GridProfileData {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (q : ℕ) where
  hq_ge : 4 ≤ q
  F_L : α₁ → ℝ → ℝ
  F_R : α₂ → ℝ → ℝ
  p_row : H → (ℝ × α₁) → Polynomial ℝ
  q_col : H → (ℝ × α₂) → Polynomial ℝ
  hp_deg : ∀ h r, (p_row h r).natDegree ≤ q
  hq_deg : ∀ h b, (q_col h b).natDegree ≤ q
  SepPair : Set (H × (ℝ × α₁) × (ℝ × α₂))
  meas_SepPair : MeasurableSet SepPair
  ae_SepPair : ∀ᵐ z ∂B.μ_base, z ∈ SepPair
  sep_eq : ∀ z ∈ SepPair,
    F_L z.2.1.2 z.2.2.1 + (p_row z.1 z.2.1).eval z.2.2.1 =
      F_R z.2.2.2 z.2.1.1 + (q_col z.1 z.2.2).eval z.2.1.1
  GoodRow : Set (H × (ℝ × α₁) × (ℝ × α₂))
  GoodCol : Set (H × (ℝ × α₁) × (ℝ × α₂))
  meas_GoodRow : MeasurableSet GoodRow
  meas_GoodCol : MeasurableSet GoodCol
  ae_GoodRow : ∀ᵐ z ∂B.μ_base, z ∈ GoodRow
  ae_GoodCol : ∀ᵐ z ∂B.μ_base, z ∈ GoodCol
  row_prof_cov : ∀ h r b₀, (h, (r, b₀)) ∈ GoodRow → ∀ δ : ℝ, 0 < δ →
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ b : ℝ × α₂, (h, (r, b)) ∈ GoodRow →
        borelProfileCode γ (toLastGeOneSection ((B.evalRow r.2 b₀.1).heightShift (Real.log δ))).encode
          ((b.1 - b₀.1) / δ) = (δ ^ 2)⁻¹ * F_L r.2 b.1 + P.eval ((b.1 - b₀.1) / δ)
  col_prof_cov : ∀ h b r₀, (h, (r₀, b)) ∈ GoodCol → ∀ δ : ℝ, 0 < δ →
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 4 ∧
      ∀ r : ℝ × α₁, (h, (r, b)) ∈ GoodCol →
        borelProfileCode γ (toLastGeOneSection ((B.evalCol b.2 r₀.1).heightShift (Real.log δ))).encode
          ((r.1 - r₀.1) / δ) = (δ ^ 2)⁻¹ * F_R b.2 r.1 + Q.eval ((r.1 - r₀.1) / δ)
  good_pair_ae : ∀ᵐ p ∂B.μ_pair, GoodCurveCode γ p.1 ∧ GoodCurveCode γ p.2

/-- Base row magnification coefficient `α(z) = borelAlpha γ (evalRow ...) (Γ_dot ...) (k_dot ...)`. -/
noncomputable def baseAlpha {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (z : H × (ℝ × α₁) × (ℝ × α₂)) : ℝ :=
  borelAlpha γ (B.evalRow z.2.1.2 z.2.2.1).encode (B.P_row.Γ_dot (z.1, z.2.1) z.2.2.1) (B.P_row.k_dot (z.1, z.2.1))

lemma measurable_baseAlpha {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) : Measurable (baseAlpha B) :=
  (measurable_borelAlpha γ).comp (B.measurable_baseRow.prodMk
    ((B.measurable_row_Γ_dot.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
     (B.P_row.meas_k_dot.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))

/-- Mixed `(q + 1) × (q + 1)` binomial difference of the shifted grid profiles `(R_i, C_j)`. -/
noncomputable def shiftedGridDiff {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (q : ℕ) (h M δ : ℝ)
    (w : ShiftedGridSpace H (ℝ × ℝ × ℝ × ℝ) α₁ α₂ (q + 3) (q + 3)) : ℝ :=
  ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
    binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
      (if hi : i < q + 2 then if hj : j < q + 2 then
        borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 (Fin.succ ⟨i, hi⟩)).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
          (gridShiftV q h M w.1.2 (Fin.succ ⟨j, hj⟩) - gridShiftV q h M w.1.2 0) -
        borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 (Fin.succ ⟨j, hj⟩)).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
          (gridShiftU q h M w.1.2 (Fin.succ ⟨i, hi⟩) - gridShiftU q h M w.1.2 0)
      else 0 else 0)

/-- Mixed `(q + 1) × (q + 1)` binomial difference of the recentered base profiles
`(S_{b + α u_i} X_sec, S_{a + v_j} Z_sec)`. -/
noncomputable def recenteredBaseGridDiff {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (q : ℕ) (h M δ : ℝ)
    (p : (H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
    binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
      (if hi : i < q + 2 then if hj : j < q + 2 then
        borelProfileCode γ (borelRecenterCode γ
          (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
          (gridShiftV q h M p.2 0 + baseAlpha B p.1 * gridShiftU q h M p.2 (Fin.succ ⟨i, hi⟩)))
          (gridShiftV q h M p.2 (Fin.succ ⟨j, hj⟩) - gridShiftV q h M p.2 0) -
        borelProfileCode γ (borelRecenterCode γ
          (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
          (gridShiftU q h M p.2 0 + gridShiftV q h M p.2 (Fin.succ ⟨j, hj⟩)))
          (gridShiftU q h M p.2 (Fin.succ ⟨i, hi⟩) - gridShiftU q h M p.2 0)
      else 0 else 0)

/-! ## 3. Equation `(7)`: `shiftedGridDiff = 0` with probability `→ 1` -/

theorem tendsto_prob_shifted_grid_diff_zero {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) {q : ℕ} (G : R26GridProfileData B q)
    {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (S : TranslatedGridSampling B.P_H (unif4Measure M) B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part
      (gridShiftU q h M) (gridShiftV q h M)) :
    Tendsto (fun δ => (S.μ_samp δ { w | shiftedGridDiff B q h M δ w ≠ 0 }).toReal) (𝓝[>] 0) (𝓝 0) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := S.prob_samp; have := isProbabilityMeasure_unif4Measure hM
  let GoodAll : Set (H × (ℝ × α₁) × (ℝ × α₂)) := G.SepPair ∩ G.GoodRow ∩ G.GoodCol
  have hGA_m : MeasurableSet GoodAll := (G.meas_SepPair.inter G.meas_GoodRow).inter G.meas_GoodCol
  have hGA_zero : B.μ_base GoodAllᶜ = 0 := by
    have hae : ∀ᵐ z ∂B.μ_base, z ∈ GoodAll := by
      filter_upwards [G.ae_SepPair, G.ae_GoodRow, G.ae_GoodCol] with z h1 h2 h3; exact ⟨⟨h1, h2⟩, h3⟩
    change B.μ_base { z | ¬ z ∈ GoodAll } = 0; exact ae_iff.mp hae
  have hpair_tend : ∀ (a_idx b_idx : Fin (q + 3)),
      Tendsto (fun δ => (S.μ_samp δ { w | (w.1.1, (w.2.2.2.1 a_idx, w.2.2.2.2 b_idx)) ∉ GoodAll }).toReal)
        (𝓝[>] 0) (𝓝 0) := fun a_idx b_idx => by
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_)
      (S.tendsto_tvErr.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    have htv := B.tv_bound_with_uv S δ a_idx b_idx (hGA_m.compl.prod MeasurableSet.univ)
    have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 a_idx, w.2.2.2.2 b_idx)), w.1.2))
        (GoodAllᶜ ×ˢ Set.univ) = S.μ_samp δ { w | (w.1.1, (w.2.2.2.1 a_idx, w.2.2.2.2 b_idx)) ∉ GoodAll } := by
      rw [Measure.map_apply (R26SamplingBridge.measurable_projShiftUV a_idx b_idx) (hGA_m.compl.prod MeasurableSet.univ)]
      congr 1; ext w; simp
    have h2 : (B.μ_base.prod (unif4Measure M)) (GoodAllᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hGA_zero, zero_mul]
    rw [h1, h2, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at htv
    exact htv
  have hsum_tend : Tendsto (fun δ => ∑ p : Fin (q + 3) × Fin (q + 3),
      (S.μ_samp δ { w | (w.1.1, (w.2.2.2.1 p.1, w.2.2.2.2 p.2)) ∉ GoodAll }).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (q + 3) × Fin (q + 3))) fun p _ => hpair_tend p.1 p.2
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum_tend
  filter_upwards [self_mem_nhdsWithin] with δ hδpos
  have hbox_zero : S.μ_samp δ { w | w.1.2 ∉ unif4Box M } = 0 := by
    have hpre : { w : ShiftedGridSpace H (ℝ × ℝ × ℝ × ℝ) α₁ α₂ (q + 3) (q + 3) | w.1.2 ∉ unif4Box M } =
        (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) ⁻¹' (Set.univ ×ˢ (unif4Box M)ᶜ) := by ext w; simp
    rw [hpre, ← Measure.map_apply R26SamplingBridge.measurable_projBaseUV
      (MeasurableSet.univ.prod (measurableSet_unif4Box M).compl),
      B.base_marginal_prod_eq S δ, Measure.prod_prod,
      show unif4Measure M (unif4Box M)ᶜ = 0 from ae_iff.mp (unif4Measure_box_ae hM), mul_zero]
  have hex_zero : S.μ_samp δ { w | ¬((∀ k, (w.2.2.2.1 k).1 = w.2.1.1 + δ * gridShiftU q h M w.1.2 k) ∧
      (∀ k, (w.2.2.2.2 k).1 = w.2.2.1.1 + δ * gridShiftV q h M w.1.2 k)) } = 0 := by
    rw [← ae_iff]; filter_upwards [S.ae_exact δ] with w hw; exact ⟨hw.1, hw.2.1⟩
  have hsub : { w | shiftedGridDiff B q h M δ w ≠ 0 } ⊆
      { w | w.1.2 ∉ unif4Box M } ∪
      { w | ¬((∀ k, (w.2.2.2.1 k).1 = w.2.1.1 + δ * gridShiftU q h M w.1.2 k) ∧
        (∀ k, (w.2.2.2.2 k).1 = w.2.2.1.1 + δ * gridShiftV q h M w.1.2 k)) } ∪
      ⋃ p : Fin (q + 3) × Fin (q + 3), { w | (w.1.1, (w.2.2.2.1 p.1, w.2.2.2.2 p.2)) ∉ GoodAll } := by
    intro w hw; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hnot
    rcases hnot with ⟨⟨hbox, ⟨hexU, hexV⟩⟩, hGA⟩
    have hunc := gridShift_unclamped_of_mem_box (q := q) hh hM hbox
    have hP_ex : ∀ i : Fin (q + 2), ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
        ∀ j : Fin (q + 2),
          borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 i.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
            (gridShiftV q h M w.1.2 j.succ - gridShiftV q h M w.1.2 0) =
          (δ ^ 2)⁻¹ * G.F_L (w.2.2.2.1 i.succ).2 (w.2.2.2.2 j.succ).1 +
            P.eval (gridShiftV q h M w.1.2 j.succ - gridShiftV q h M w.1.2 0) := fun i => by
      obtain ⟨P, hP_deg, hP⟩ := G.row_prof_cov w.1.1 (w.2.2.2.1 i.succ) (w.2.2.2.2 0) (hGA (i.succ, 0)).1.2 δ hδpos
      refine ⟨P, hP_deg, fun j => ?_⟩
      have hdiv : ((w.2.2.2.2 j.succ).1 - (w.2.2.2.2 0).1) / δ =
          gridShiftV q h M w.1.2 j.succ - gridShiftV q h M w.1.2 0 := by
        have hδne : δ ≠ 0 := ne_of_gt hδpos
        rw [hexV j.succ, hexV 0]; field_simp [hδne]; ring
      simpa only [hdiv] using hP (w.2.2.2.2 j.succ) (hGA (i.succ, j.succ)).1.2
    have hQ_ex : ∀ j : Fin (q + 2), ∃ Q : Polynomial ℝ, Q.natDegree ≤ 4 ∧
        ∀ i : Fin (q + 2),
          borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 j.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
            (gridShiftU q h M w.1.2 i.succ - gridShiftU q h M w.1.2 0) =
          (δ ^ 2)⁻¹ * G.F_R (w.2.2.2.2 j.succ).2 (w.2.2.2.1 i.succ).1 +
            Q.eval (gridShiftU q h M w.1.2 i.succ - gridShiftU q h M w.1.2 0) := fun j => by
      obtain ⟨Q, hQ_deg, hQ⟩ := G.col_prof_cov w.1.1 (w.2.2.2.2 j.succ) (w.2.2.2.1 0) (hGA (0, j.succ)).2 δ hδpos
      refine ⟨Q, hQ_deg, fun i => ?_⟩
      have hdiv : ((w.2.2.2.1 i.succ).1 - (w.2.2.2.1 0).1) / δ =
          gridShiftU q h M w.1.2 i.succ - gridShiftU q h M w.1.2 0 := by
        have hδne : δ ≠ 0 := ne_of_gt hδpos
        rw [hexU i.succ, hexU 0]; field_simp [hδne]; ring
      simpa only [hdiv] using hQ (w.2.2.2.1 i.succ) (hGA (i.succ, j.succ)).2
    choose P_r hPr_deg hPr_eq using hP_ex
    choose Q_c hQc_deg hQc_eq using hQ_ex
    let F_R_fn : ℕ → ℝ → ℝ := fun i x =>
      if hi : i < q + 2 then
        borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 (Fin.succ ⟨i, hi⟩)).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode x
      else 0
    let F_C_fn : ℕ → ℝ → ℝ := fun j x =>
      if hj : j < q + 2 then
        borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 (Fin.succ ⟨j, hj⟩)).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode x
      else 0
    let p_nat : ℕ → Polynomial ℝ := fun i =>
      if hi : i < q + 2 then
        Polynomial.C (-(δ ^ 2)⁻¹) * (G.p_row w.1.1 (w.2.2.2.1 (Fin.succ ⟨i, hi⟩))).comp
            (Polynomial.C w.2.2.1.1 + Polynomial.C δ * Polynomial.X) +
          (P_r ⟨i, hi⟩).comp (Polynomial.C (-w.1.2.2.2.2) + Polynomial.C 1 * Polynomial.X)
      else 0
    let Q_nat : ℕ → Polynomial ℝ := fun j =>
      if hj : j < q + 2 then
        Polynomial.C (-(δ ^ 2)⁻¹) * (G.q_col w.1.1 (w.2.2.2.2 (Fin.succ ⟨j, hj⟩))).comp
            (Polynomial.C w.2.1.1 + Polynomial.C δ * Polynomial.X) +
          (Q_c ⟨j, hj⟩).comp (Polynomial.C (-w.1.2.2.2.1) + Polynomial.C 1 * Polynomial.X)
      else 0
    have hzero_grid := mixed_binomDiff_grid_eq_zero q w.1.2.1 w.1.2.2.1 w.1.2.2.2.1 w.1.2.2.2.2 h
      F_R_fn F_C_fn p_nat Q_nat
      (fun i hi => by
        have hi' : i < q + 2 := Nat.lt_succ_of_le hi
        simp only [p_nat, hi', ↓reduceDIte]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((natDegree_comp_affine_le _ _ _).trans (G.hp_deg _ _))
        · exact (natDegree_comp_affine_le _ _ _).trans ((hPr_deg ⟨i, hi'⟩).trans G.hq_ge))
      (fun j hj => by
        have hj' : j < q + 2 := Nat.lt_succ_of_le hj
        simp only [Q_nat, hj', ↓reduceDIte]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((natDegree_comp_affine_le _ _ _).trans (G.hq_deg _ _))
        · exact (natDegree_comp_affine_le _ _ _).trans ((hQc_deg ⟨j, hj'⟩).trans G.hq_ge))
      (fun i hi j hj => by
        have hi' : i < q + 2 := Nat.lt_succ_of_le hi
        have hj' : j < q + 2 := Nat.lt_succ_of_le hj
        simp only [F_R_fn, F_C_fn, p_nat, Q_nat, hi', hj', ↓reduceDIte]
        have hvi : gridShiftV q h M w.1.2 (Fin.succ ⟨j, hj'⟩) - gridShiftV q h M w.1.2 0 =
            (w.1.2.2.1 + (j : ℝ) * h) - w.1.2.2.2.2 := by
          rw [hunc.2.2.2 ⟨j, hj'⟩, hunc.2.1]
        have hui : gridShiftU q h M w.1.2 (Fin.succ ⟨i, hi'⟩) - gridShiftU q h M w.1.2 0 =
            (w.1.2.1 + (i : ℝ) * h) - w.1.2.2.2.1 := by
          rw [hunc.2.2.1 ⟨i, hi'⟩, hunc.1]
        rw [← hvi, ← hui, hPr_eq ⟨i, hi'⟩ ⟨j, hj'⟩, hQc_eq ⟨j, hj'⟩ ⟨i, hi'⟩, hvi, hui]
        have hsep := G.sep_eq _ (hGA (Fin.succ ⟨i, hi'⟩, Fin.succ ⟨j, hj'⟩)).1.1
        have ht_eq : (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).1 = w.2.2.1.1 + δ * (w.1.2.2.1 + (j : ℝ) * h) := by
          rw [hexV, hunc.2.2.2 ⟨j, hj'⟩]
        have hs_eq : (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).1 = w.2.1.1 + δ * (w.1.2.1 + (i : ℝ) * h) := by
          rw [hexU, hunc.2.2.1 ⟨i, hi'⟩]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_X, one_mul, ← ht_eq, ← hs_eq]
        have hsub1 : -w.1.2.2.2.2 + (w.1.2.2.1 + (j : ℝ) * h) = (w.1.2.2.1 + (j : ℝ) * h) - w.1.2.2.2.2 := by ring
        have hsub2 : -w.1.2.2.2.1 + (w.1.2.1 + (i : ℝ) * h) = (w.1.2.1 + (i : ℝ) * h) - w.1.2.2.2.1 := by ring
        rw [hsub1, hsub2]
        have hdiff : G.F_L (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).2 (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).1 -
            G.F_R (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).2 (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).1 =
            (G.q_col w.1.1 (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩))).eval (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).1 -
            (G.p_row w.1.1 (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩))).eval (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).1 := by linarith
        calc (δ ^ 2)⁻¹ * G.F_L (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).2 (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).1 +
              (P_r ⟨i, hi'⟩).eval (w.1.2.2.1 + (j : ℝ) * h - w.1.2.2.2.2) -
              ((δ ^ 2)⁻¹ * G.F_R (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).2 (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).1 +
                (Q_c ⟨j, hj'⟩).eval (w.1.2.1 + (i : ℝ) * h - w.1.2.2.2.1))
            = (δ ^ 2)⁻¹ * (G.F_L (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).2 (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).1 -
                G.F_R (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).2 (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).1) +
              (P_r ⟨i, hi'⟩).eval (w.1.2.2.1 + (j : ℝ) * h - w.1.2.2.2.2) -
              (Q_c ⟨j, hj'⟩).eval (w.1.2.1 + (i : ℝ) * h - w.1.2.2.2.1) := by ring
          _ = _ := by rw [hdiff]; ring)
    apply hw
    dsimp only [shiftedGridDiff]
    convert hzero_grid using 2 with i hi
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i < q + 2 := Finset.mem_range.mp hi
    have hj' : j < q + 2 := Finset.mem_range.mp hj
    simp only [F_R_fn, F_C_fn, hi', hj', ↓reduceDIte]
    rw [hunc.2.2.2 ⟨j, hj'⟩, hunc.2.1, hunc.2.2.1 ⟨i, hi'⟩, hunc.1]
  have hle := (measure_mono (μ := S.μ_samp δ) hsub).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le _ _)))
  rw [hbox_zero, hex_zero, zero_add, zero_add] at hle
  have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hle
  rwa [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htr

/-! ## 4. Base recentering identity: `recenteredBaseGridDiff = gridDiffDiscrepancy` a.s. -/

private lemma measurable_recentered_grid_core {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (q : ℕ) (F_prof : CrossingCode → ℝ → ℝ) (F_rec : CrossingCode → ℝ → CrossingCode)
    (hF_prof : Measurable (Function.uncurry F_prof))
    (hF_rec : Measurable (Function.uncurry F_rec))
    (c_row c_col : Z → CrossingCode) (hc_row : Measurable c_row) (hc_col : Measurable c_col)
    (α : Z → ℝ) (hα : Measurable α)
    (u_sh v_sh : Ω → Fin (q + 3) → ℝ) (hu : Measurable u_sh) (hv : Measurable v_sh) :
    Measurable (fun p : Z × Ω =>
      ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
        binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
          (if hi : i < q + 2 then if hj : j < q + 2 then
            F_prof (F_rec (c_row p.1) (v_sh p.2 0 + α p.1 * u_sh p.2 (Fin.succ ⟨i, hi⟩)))
              (v_sh p.2 (Fin.succ ⟨j, hj⟩) - v_sh p.2 0) -
            F_prof (F_rec (c_col p.1) (u_sh p.2 0 + v_sh p.2 (Fin.succ ⟨j, hj⟩)))
              (u_sh p.2 (Fin.succ ⟨i, hi⟩) - u_sh p.2 0)
          else 0 else 0)) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  by_cases hi : i < q + 2
  · by_cases hj : j < q + 2
    · simp only [hi, hj, ↓reduceDIte]
      have h1 : Measurable (fun p : Z × Ω => F_rec (c_row p.1) (v_sh p.2 0 + α p.1 * u_sh p.2 (Fin.succ ⟨i, hi⟩))) :=
        hF_rec.comp ((hc_row.comp measurable_fst).prodMk
          ((((measurable_pi_apply 0).comp hv).comp measurable_snd).add
            ((hα.comp measurable_fst).mul (((measurable_pi_apply (Fin.succ ⟨i, hi⟩)).comp hu).comp measurable_snd))))
      have h2 : Measurable (fun p : Z × Ω => F_rec (c_col p.1) (u_sh p.2 0 + v_sh p.2 (Fin.succ ⟨j, hj⟩))) :=
        hF_rec.comp ((hc_col.comp measurable_fst).prodMk
          ((((measurable_pi_apply 0).comp hu).comp measurable_snd).add
            (((measurable_pi_apply (Fin.succ ⟨j, hj⟩)).comp hv).comp measurable_snd)))
      exact (hF_prof.comp (h1.prodMk
          ((((measurable_pi_apply (Fin.succ ⟨j, hj⟩)).comp hv).comp measurable_snd).sub
            (((measurable_pi_apply 0).comp hv).comp measurable_snd)))).sub
        (hF_prof.comp (h2.prodMk
          ((((measurable_pi_apply (Fin.succ ⟨i, hi⟩)).comp hu).comp measurable_snd).sub
            (((measurable_pi_apply 0).comp hu).comp measurable_snd))))
    · simp only [hi, hj, ↓reduceDIte]; exact measurable_const
  · simp only [hi, ↓reduceDIte]; exact measurable_const

lemma measurable_gridDiffDiscrepancy_core {Z : Type*} [MeasurableSpace Z]
    (q : ℕ) (h : ℝ) (F_prof : CrossingCode → ℝ → ℝ)
    (hF_prof : Measurable (Function.uncurry F_prof))
    (c_row c_col : Z → CrossingCode) (hc_row : Measurable c_row) (hc_col : Measurable c_col)
    (α : Z → ℝ) (hα : Measurable α) :
    Measurable (fun p : Z × (ℝ × ℝ × ℝ × ℝ) =>
      ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
        binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
          (F_prof (c_row p.1) ((p.2.2.1 + (j : ℝ) * h) + α p.1 * (p.2.1 + (i : ℝ) * h)) -
           F_prof (c_col p.1) ((p.2.1 + (i : ℝ) * h) + (p.2.2.1 + (j : ℝ) * h)))) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  have hu_p : Measurable (fun p : Z × (ℝ × ℝ × ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
  have hv_p : Measurable (fun p : Z × (ℝ × ℝ × ℝ × ℝ) => p.2.2.1) :=
    (measurable_fst.comp measurable_snd).comp measurable_snd
  exact (hF_prof.comp ((hc_row.comp measurable_fst).prodMk
      ((hv_p.add measurable_const).add ((hα.comp measurable_fst).mul (hu_p.add measurable_const))))).sub
    (hF_prof.comp ((hc_col.comp measurable_fst).prodMk
      ((hu_p.add measurable_const).add (hv_p.add measurable_const))))

theorem ae_base_recentered_grid_diff_eq {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (hR23 : RegularProfilesProp)
    {q : ℕ} (G : R26GridProfileData B q) {h M δ : ℝ} (hh : 0 < h) (hM : 0 < M) (hδpos : 0 < δ) :
    (B.μ_base.prod (unif4Measure M)) { p | recenteredBaseGridDiff B q h M δ p ≠
      gridDiffDiscrepancy γ (q + 1) h
        (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B p.1) p.2.1 p.2.2.1 } = 0 := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := isProbabilityMeasure_unif4Measure hM
  have hu_m : Measurable (gridShiftU q h M) := measurable_gridShiftU q h M
  have hv_m : Measurable (gridShiftV q h M) := measurable_gridShiftV q h M
  have hα_m : Measurable (baseAlpha B) := measurable_baseAlpha B
  let S_bad : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ)) :=
    { p | recenteredBaseGridDiff B q h M δ p ≠ gridDiffDiscrepancy γ (q + 1) h
      (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B p.1) p.2.1 p.2.2.1 }
  have hDiff_m : Measurable (recenteredBaseGridDiff B q h M δ) :=
    measurable_recentered_grid_core q (borelProfileCode γ) (borelRecenterCode γ)
      (measurable_borelProfileCode γ) (measurable_borelRecenterCode γ)
      _ _ (B.measurable_secHeightShift_row δ) (B.measurable_secHeightShift_col δ)
      (baseAlpha B) hα_m (gridShiftU q h M) (gridShiftV q h M) hu_m hv_m
  have hGrid_m : Measurable (fun p : (H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ) =>
      gridDiffDiscrepancy γ (q + 1) h
        (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B p.1) p.2.1 p.2.2.1) :=
    measurable_gridDiffDiscrepancy_core q h (borelProfileCode γ) (measurable_borelProfileCode γ)
      _ _ (B.measurable_secHeightShift_row δ) (B.measurable_secHeightShift_col δ) (baseAlpha B) hα_m
  have hSbad_m : MeasurableSet S_bad := (measurableSet_eq_fun hDiff_m hGrid_m).compl
  rw [Measure.prod_apply hSbad_m]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hSbad_m)).mpr ?_
  have hgood_z : ∀ᵐ z ∂B.μ_base,
      GoodCurveCode γ (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode ∧
      GoodCurveCode γ (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode :=
    ae_of_ae_map ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ)).aemeasurable
      (by rw [B.μ_pair_eq_heightShift δ hδpos]; exact G.good_pair_ae)
  filter_upwards [hgood_z] with z ⟨hg₁, hg₂⟩
  dsimp only [Pi.zero_apply]
  obtain ⟨N₁, hN₁_m, hN₁_0, hcov₁⟩ := borelProfileCode_recenterCode_covariant hR23 hg₁
  obtain ⟨N₂, hN₂_m, hN₂_0, hcov₂⟩ := borelProfileCode_recenterCode_covariant hR23 hg₂
  have hnull_1 : ∀ i : Fin (q + 2), unif4Measure M { ω | gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω i.succ ∈ N₁ } = 0 := fun i => by
    obtain ⟨R_K, M_K, _, _, hdom⟩ := unif4_dom_b_add_mul_u (q := q) hh hM i (max 1 |baseAlpha B z|) (by positivity)
    have hle := hdom (baseAlpha B z) (le_max_right _ _) N₁ hN₁_m
    have h0 : volume.restrict (Icc (-R_K) R_K) N₁ = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hN₁_0)) bot_le
    rw [h0, mul_zero] at hle; exact le_antisymm hle bot_le
  have hnull_2 : ∀ j : Fin (q + 2), unif4Measure M { ω | gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ ∈ N₂ } = 0 := fun j => by
    obtain ⟨R_K, M_K, _, _, hdom⟩ := unif4_dom_a_add_v (q := q) hh hM j 1 zero_lt_one
    have hle := hdom 1 (by simp) N₂ hN₂_m
    have h0 : volume.restrict (Icc (-R_K) R_K) N₂ = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hN₂_0)) bot_le
    rw [h0, mul_zero] at hle
    simpa only [one_mul, add_comm] using le_antisymm hle bot_le
  have hnull_3 : ∀ i j : Fin (q + 2), unif4Measure M { ω | gridShiftV q h M ω j.succ + baseAlpha B z * gridShiftU q h M ω i.succ ∈ N₁ } = 0 :=
    fun i j => unif4_null_of_volume_null_v_add_mul_u hh hM i j (baseAlpha B z) hN₁_m hN₁_0
  have hnull_4 : ∀ i j : Fin (q + 2), unif4Measure M { ω | gridShiftU q h M ω i.succ + gridShiftV q h M ω j.succ ∈ N₂ } = 0 := fun i j => by
    simpa only [one_mul, add_comm] using unif4_null_of_volume_null_v_add_mul_u hh hM i j 1 hN₂_m hN₂_0
  have hae_good_ω : ∀ᵐ ω ∂(unif4Measure M), ω ∈ unif4Box M ∧
      (∀ i : Fin (q + 2), gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω i.succ ∉ N₁) ∧
      (∀ j : Fin (q + 2), gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ ∉ N₂) ∧
      (∀ i j : Fin (q + 2), gridShiftV q h M ω j.succ + baseAlpha B z * gridShiftU q h M ω i.succ ∉ N₁) ∧
      (∀ i j : Fin (q + 2), gridShiftU q h M ω i.succ + gridShiftV q h M ω j.succ ∉ N₂) := by
    have h1 : ∀ᵐ ω ∂(unif4Measure M), ∀ i : Fin (q + 2), gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω i.succ ∉ N₁ :=
      ae_all_iff.mpr fun i => ae_iff.mpr (by simpa using hnull_1 i)
    have h2 : ∀ᵐ ω ∂(unif4Measure M), ∀ j : Fin (q + 2), gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ ∉ N₂ :=
      ae_all_iff.mpr fun j => ae_iff.mpr (by simpa using hnull_2 j)
    have h3 : ∀ᵐ ω ∂(unif4Measure M), ∀ i j : Fin (q + 2), gridShiftV q h M ω j.succ + baseAlpha B z * gridShiftU q h M ω i.succ ∉ N₁ :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_iff.mpr (by simpa using hnull_3 i j)
    have h4 : ∀ᵐ ω ∂(unif4Measure M), ∀ i j : Fin (q + 2), gridShiftU q h M ω i.succ + gridShiftV q h M ω j.succ ∉ N₂ :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_iff.mpr (by simpa using hnull_4 i j)
    filter_upwards [unif4Measure_box_ae hM, h1, h2, h3, h4] with ω hb h1' h2' h3' h4'
    exact ⟨hb, h1', h2', h3', h4'⟩
  have hsub_z : Prod.mk z ⁻¹' S_bad ⊆ { ω | ¬(ω ∈ unif4Box M ∧
      (∀ i : Fin (q + 2), gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω i.succ ∉ N₁) ∧
      (∀ j : Fin (q + 2), gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ ∉ N₂) ∧
      (∀ i j : Fin (q + 2), gridShiftV q h M ω j.succ + baseAlpha B z * gridShiftU q h M ω i.succ ∉ N₁) ∧
      (∀ i j : Fin (q + 2), gridShiftU q h M ω i.succ + gridShiftV q h M ω j.succ ∉ N₂)) } := by
    intro ω hω hgood_ω
    rcases hgood_ω with ⟨hbox, hn1, hn2, hn3, hn4⟩
    have hunc := gridShift_unclamped_of_mem_box (q := q) hh hM hbox
    choose P₁ hP₁_deg hP₁_eq using fun i : Fin (q + 2) => hcov₁ (gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω i.succ) (hn1 i)
    choose P₂ hP₂_deg hP₂_eq using fun j : Fin (q + 2) => hcov₂ (gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ) (hn2 j)
    have hkill := mixed_binomDiff_grid_eq_zero q ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 h
      (fun i x => if hi : i < q + 2 then (P₁ ⟨i, hi⟩).eval x else 0)
      (fun j x => if hj : j < q + 2 then (P₂ ⟨j, hj⟩).eval x else 0)
      (fun i => if hi : i < q + 2 then (P₁ ⟨i, hi⟩).comp (Polynomial.C (-ω.2.2.2) + Polynomial.C 1 * Polynomial.X) else 0)
      (fun j => if hj : j < q + 2 then (P₂ ⟨j, hj⟩).comp (Polynomial.C (-ω.2.2.1) + Polynomial.C 1 * Polynomial.X) else 0)
      (fun i hi => by
        have hi' : i < q + 2 := Nat.lt_succ_of_le hi
        simp only [hi', ↓reduceDIte]
        exact (natDegree_comp_affine_le _ _ _).trans ((hP₁_deg ⟨i, hi'⟩).trans G.hq_ge))
      (fun j hj => by
        have hj' : j < q + 2 := Nat.lt_succ_of_le hj
        simp only [hj', ↓reduceDIte]
        exact (natDegree_comp_affine_le _ _ _).trans ((hP₂_deg ⟨j, hj'⟩).trans G.hq_ge))
      (fun i hi j hj => by
        have hi' : i < q + 2 := Nat.lt_succ_of_le hi
        have hj' : j < q + 2 := Nat.lt_succ_of_le hj
        simp only [hi', hj', ↓reduceDIte, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, one_mul]
        congr 2 <;> ring)
    apply hω
    have hterm : ∀ i ∈ Finset.range (q + 2), ∀ j ∈ Finset.range (q + 2),
        binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
          (if hi : i < q + 2 then if hj : j < q + 2 then
            borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
              (gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω (Fin.succ ⟨i, hi⟩)))
              (gridShiftV q h M ω (Fin.succ ⟨j, hj⟩) - gridShiftV q h M ω 0) -
            borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
              (gridShiftU q h M ω 0 + gridShiftV q h M ω (Fin.succ ⟨j, hj⟩)))
              (gridShiftU q h M ω (Fin.succ ⟨i, hi⟩) - gridShiftU q h M ω 0)
          else 0 else 0) =
        binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
          (borelProfileCode γ (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
            ((ω.2.1 + (j : ℝ) * h) + baseAlpha B z * (ω.1 + (i : ℝ) * h)) -
           borelProfileCode γ (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
            ((ω.1 + (i : ℝ) * h) + (ω.2.1 + (j : ℝ) * h))) +
        binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
          ((if hi : i < q + 2 then (P₁ ⟨i, hi⟩).eval ((ω.2.1 + (j : ℝ) * h) - ω.2.2.2) else 0) -
           (if hj : j < q + 2 then (P₂ ⟨j, hj⟩).eval ((ω.1 + (i : ℝ) * h) - ω.2.2.1) else 0)) := by
      intro i hi j hj
      have hi' : i < q + 2 := Finset.mem_range.mp hi
      have hj' : j < q + 2 := Finset.mem_range.mp hj
      simp only [hi', hj', ↓reduceDIte]
      have hadd1 : (gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω (Fin.succ ⟨i, hi'⟩)) +
          (gridShiftV q h M ω (Fin.succ ⟨j, hj'⟩) - gridShiftV q h M ω 0) =
          gridShiftV q h M ω (Fin.succ ⟨j, hj'⟩) + baseAlpha B z * gridShiftU q h M ω (Fin.succ ⟨i, hi'⟩) := by ring
      have hadd2 : (gridShiftU q h M ω 0 + gridShiftV q h M ω (Fin.succ ⟨j, hj'⟩)) +
          (gridShiftU q h M ω (Fin.succ ⟨i, hi'⟩) - gridShiftU q h M ω 0) =
          gridShiftU q h M ω (Fin.succ ⟨i, hi'⟩) + gridShiftV q h M ω (Fin.succ ⟨j, hj'⟩) := by ring
      have h1 := hP₁_eq ⟨i, hi'⟩ (gridShiftV q h M ω (Fin.succ ⟨j, hj'⟩) - gridShiftV q h M ω 0) (by rw [hadd1]; exact hn3 ⟨i, hi'⟩ ⟨j, hj'⟩)
      have h2 := hP₂_eq ⟨j, hj'⟩ (gridShiftU q h M ω (Fin.succ ⟨i, hi'⟩) - gridShiftU q h M ω 0) (by rw [hadd2]; exact hn4 ⟨i, hi'⟩ ⟨j, hj'⟩)
      rw [h1, h2, hadd1, hadd2, hunc.1, hunc.2.1, hunc.2.2.1 ⟨i, hi'⟩, hunc.2.2.2 ⟨j, hj'⟩]
      ring
    dsimp only [recenteredBaseGridDiff, gridDiffDiscrepancy]
    have hsum_eq : ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
          binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
            (if hi : i < q + 2 then if hj : j < q + 2 then
              borelProfileCode γ (borelRecenterCode γ
                (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
                (gridShiftV q h M ω 0 + baseAlpha B z * gridShiftU q h M ω (Fin.succ ⟨i, hi⟩)))
                (gridShiftV q h M ω (Fin.succ ⟨j, hj⟩) - gridShiftV q h M ω 0) -
              borelProfileCode γ (borelRecenterCode γ
                (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
                (gridShiftU q h M ω 0 + gridShiftV q h M ω (Fin.succ ⟨j, hj⟩)))
                (gridShiftU q h M ω (Fin.succ ⟨i, hi⟩) - gridShiftU q h M ω 0)
            else 0 else 0) =
        (∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
          binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
            (borelProfileCode γ (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
              ((ω.2.1 + (j : ℝ) * h) + baseAlpha B z * (ω.1 + (i : ℝ) * h)) -
             borelProfileCode γ (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
              ((ω.1 + (i : ℝ) * h) + (ω.2.1 + (j : ℝ) * h)))) +
        (∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
          binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
            ((if hi : i < q + 2 then (P₁ ⟨i, hi⟩).eval ((ω.2.1 + (j : ℝ) * h) - ω.2.2.2) else 0) -
             (if hj : j < q + 2 then (P₂ ⟨j, hj⟩).eval ((ω.1 + (i : ℝ) * h) - ω.2.2.1) else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => hterm i hi j hj
    rw [hsum_eq, hkill, add_zero]
  exact le_antisymm ((measure_mono hsub_z).trans (le_of_eq (ae_iff.mp hae_good_ω))) bot_le

end SmallParameterStandardMap.R27.Step7
