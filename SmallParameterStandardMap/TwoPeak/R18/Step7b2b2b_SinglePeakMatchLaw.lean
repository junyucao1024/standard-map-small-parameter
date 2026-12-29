module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b2a3_SinglePeakGermMatch

@[expose] public section

/-!
# `R18` Step 7b2b2b: Single-Peak `CrossingMatchLaw` Assembly & Contradiction (`R07` L39, L159; `R18` L111)

Completes the single-peak exclusion engine by assembling `CrossingMatchLaw (D_minus / D_plus) D_exc`
on the `GermIndSpace` selection limit `CS` for any `H : SinglePeakArmHyp L sub' J_seq Sel`:
1. Applies Fubini (`Measure.ae_ae_comm`) on `Ω_good k × Ioo (-r_k) r_k`, countable rational
   density + continuity of `evalGerm` for `∀ t ∈ Ioo (-δ) δ, a₂ * (L t).det = a₁`, and `τ = 0`
   matching (`canonRecenter 0 X = X`) to establish `CrossingMatchLaw.analytic_match`.
2. Combines `coupledSelectionLimit_crossings`, `coupledSelectionLimit_height_inv`, and
   `singlePeak_stable_inv_all` to construct `M : CrossingMatchLaw (D_minus / D_plus) D_exc`.
3. Applies `VariableLabelRigidityProp` and `opposite_sign_multiplier_label_contradiction` (`R07`)
   to export `singlePeak_armHyp_contradiction : False`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma canonRecenter_zero_E_Y {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.E X.Y X.label.multiplier) :
    (canonRecenter 0 X).E = X.E ∧ (canonRecenter 0 X).Y = X.Y := by
  obtain ⟨hpt, hder⟩ := canonLiftPoint_and_deriv_eq_of_curve hreg C 0
  have hpt0 : radianLiftProj (canonLiftPoint X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.Y 0) = X.point.2 := by
    rw [hpt, C.base, radianLiftProj_radianTorusLift]
  have hder0 : canonLiftDeriv X.label.scale X.label.schedule X.point.1.val
      (radianTorusLift X.point.2) X.Y 0 = X.Y := by
    rw [hder, C.vel0]
  have hE0 : unstableFromStable X.label.scale X.label.schedule X.label.multiplier
      (X.point.1, radianLiftProj (canonLiftPoint X.label.scale X.label.schedule X.point.1.val
        (radianTorusLift X.point.2) X.Y 0))
      (canonLiftDeriv X.label.scale X.label.schedule X.point.1.val
        (radianTorusLift X.point.2) X.Y 0) = X.E := by
    rw [hpt0, hder0]; exact unstableFromStable_eq_of_regular hreg X.bracket_one
  unfold canonRecenter; dsimp only
  rw [hE0, hder0, X.bracket_one]; simp only [↓reduceIte, and_self]

private lemma analyticAt_conj_evalGerm (A B : Matrix (Fin 2) (Fin 2) ℝ) {g : GermSpace}
    (hg : 0 < (g.1 : ℝ)) (i j : Fin 2) :
    AnalyticAt ℝ (fun t => (A * evalGerm g t * B) i j) 0 := by
  have heq : (fun t => (A * evalGerm g t * B) i j) =
      fun t => ((A i 0 * evalGerm g t 0 0 + A i 1 * evalGerm g t 1 0) * B 0 j) +
        ((A i 0 * evalGerm g t 0 1 + A i 1 * evalGerm g t 1 1) * B 1 j) := funext fun t => by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  have han := fun a b : Fin 2 => analyticAt_evalGermEntry g hg a b
  exact (((analyticAt_const.mul (han 0 0)).add (analyticAt_const.mul (han 1 0))).mul analyticAt_const).add
    (((analyticAt_const.mul (han 0 1)).add (analyticAt_const.mul (han 1 1))).mul analyticAt_const)

private lemma evalGerm_det_eq_one_of_rat {g : GermSpace} {r_k : ℝ}
    (hg : 0 < (g.1 : ℝ))
    (hrat : ∀ q : ℚ, |(q : ℝ)| < r_k → |(q : ℝ)| < (g.1 : ℝ) → (evalGerm g (q : ℝ)).det = 1)
    {t : ℝ} (ht : t ∈ Ioo (-(min r_k (g.1 : ℝ))) (min r_k (g.1 : ℝ))) :
    (evalGerm g t).det = 1 := by
  have ht_abs : |t| < min r_k (g.1 : ℝ) := abs_lt.mpr ht
  have ht_g : |t| < (g.1 : ℝ) := lt_of_lt_of_le ht_abs (min_le_right _ _)
  have hex_q : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n + 1 : ℕ) : ℝ) := fun n =>
    exists_rat_btwn (lt_add_of_pos_right t (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ)))
  choose q_seq hq_gt hq_lt using hex_q
  have hq_lim : Tendsto (fun n => (q_seq n : ℝ)) atTop (𝓝 t) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [hinv.eventually (Iio_mem_nhds hε)] with n hn
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hq_gt n))]
    linarith [hq_lt n]
  have hq_ev : ∀ᶠ n in atTop, |(q_seq n : ℝ)| < min r_k (g.1 : ℝ) :=
    ((continuous_abs.tendsto t).comp hq_lim).eventually (Iio_mem_nhds ht_abs)
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
    rw [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) = fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 from funext Matrix.det_fin_two]
    fun_prop
  have hdet_lim : Tendsto (fun n => (evalGerm g (q_seq n : ℝ)).det) atTop (𝓝 (evalGerm g t).det) :=
    (hdet_cont.tendsto _).comp (tendsto_evalGerm_of_tendsto hg ht_g tendsto_const_nhds hq_lim)
  have hconst_ev : ∀ᶠ n in atTop, (evalGerm g (q_seq n : ℝ)).det = 1 :=
    hq_ev.mono fun n hn => hrat (q_seq n) (lt_of_lt_of_le hn (min_le_left _ _)) (lt_of_lt_of_le hn (min_le_right _ _))
  exact tendsto_nhds_unique hdet_lim (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm))

private lemma measurableSet_goodGermPair {Ω : Type*} [MeasurableSpace Ω]
    {D_plus D_minus C : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {wL wR : Ω → KLimPath} {uL uR : Ω → ℝ} {g : Ω → GermSpace}
    (hwL : Measurable wL) (huL : Measurable uL) (hwR : Measurable wR) (huR : Measurable uR) (hg : Measurable g) :
    let X_L : Ω → LabeledCrossing (D_minus / D_plus) := fun ω => limInwardCrossing hDp hDm hC true (wL ω) (uL ω)
    let X_R : Ω → LabeledCrossing (D_minus / D_plus) := fun ω => limInwardCrossing hDp hDm hC false (wR ω) (uR ω)
    MeasurableSet { p : Ω × ℝ |
      CanonRecenterValid (X_L p.1) p.2 ∧ CanonRecenterValid (X_R p.1) p.2 ∧
      (|p.2| < ((g p.1).1 : ℝ) →
        let L_mat := limInwardFrameInv false (limX (wR p.1) 0).1 * evalGerm (g p.1) p.2 *
          limInwardFrame true (limX (wL p.1) 0).1
        (evalGerm (g p.1) p.2).det = 1 ∧
        matApp L_mat (canonRecenter p.2 (X_L p.1)).E = (canonRecenter p.2 (X_R p.1)).E ∧
        matApp L_mat (canonRecenter p.2 (X_L p.1)).Y = (canonRecenter p.2 (X_R p.1)).Y) } := by
  intro X_L X_R
  have hXL_m : MeasurableCrossingRV X_L := measurableCrossingRV_limInwardCrossing hDp hDm hC true hwL huL
  have hXR_m : MeasurableCrossingRV X_R := measurableCrossingRV_limInwardCrossing hDp hDm hC false hwR huR
  have hrecL_m : MeasurableCrossingRV (fun p : Ω × ℝ => canonRecenter p.2 (X_L p.1)) :=
    measurable_canonRecenter_uncurry hXL_m
  have hrecR_m : MeasurableCrossingRV (fun p : Ω × ℝ => canonRecenter p.2 (X_R p.1)) :=
    measurable_canonRecenter_uncurry hXR_m
  have hg1_m : Measurable (fun p : Ω × ℝ => ((g p.1).1 : ℝ)) :=
    measurable_subtypeVal.comp (measurable_fst.comp (hg.comp measurable_fst))
  have hev_m : Measurable (fun p : Ω × ℝ => evalGerm (g p.1) p.2) :=
    measurable_evalGerm.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hdet_m : Measurable (fun p : Ω × ℝ => (evalGerm (g p.1) p.2).det) := by
    have heq : (fun p : Ω × ℝ => (evalGerm (g p.1) p.2).det) =
        fun p => evalGerm (g p.1) p.2 0 0 * evalGerm (g p.1) p.2 1 1 -
          evalGerm (g p.1) p.2 0 1 * evalGerm (g p.1) p.2 1 0 := funext fun p => Matrix.det_fin_two _
    rw [heq]
    exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hev_m)).mul
      (measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hev_m))).sub
      ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hev_m)).mul
      (measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hev_m))))
  have hFR_m : Measurable (fun p : Ω × ℝ => limInwardFrameInv false (limX (wR p.1) 0).1) := by
    have hsR : Measurable (fun p : Ω × ℝ => (limX (wR p.1) 0).1) :=
      measurable_fst.comp ((measurable_limX 0).comp (hwR.comp measurable_fst))
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [limInwardFrameInv, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte]
    · exact measurable_const.add (measurable_const.mul measurable_const)
    · exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_const.div hsR))
    · exact (measurable_const.mul measurable_const).add (measurable_const.mul measurable_const)
    · exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_const.div hsR))
  have hFL_m : Measurable (fun p : Ω × ℝ => limInwardFrame true (limX (wL p.1) 0).1) := by
    have hsL : Measurable (fun p : Ω × ℝ => (limX (wL p.1) 0).1) :=
      measurable_fst.comp ((measurable_limX 0).comp (hwL.comp measurable_fst))
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [limInwardFrame, actionFrame, ↓reduceIte, Matrix.of_apply]
    · exact measurable_const
    · exact measurable_const
    · exact hsL.div measurable_const
    · exact (hsL.neg).div measurable_const
  have hmul : ∀ {A B : Ω × ℝ → Matrix (Fin 2) (Fin 2) ℝ}, Measurable A → Measurable B →
      Measurable (fun p => A p * B p) := fun {A B} hA hB =>
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => by
      have : (fun p => (A p * B p) i j) = fun p => A p i 0 * B p 0 j + A p i 1 * B p 1 j := funext fun p => by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this]
      exact (((measurable_pi_apply 0 |>.comp (measurable_pi_apply i |>.comp hA)).mul
        (measurable_pi_apply j |>.comp (measurable_pi_apply 0 |>.comp hB))).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply i |>.comp hA)).mul
        (measurable_pi_apply j |>.comp (measurable_pi_apply 1 |>.comp hB))))
  have hL_m := hmul (hmul hFR_m hev_m) hFL_m
  have hEq : { p : Ω × ℝ |
      CanonRecenterValid (X_L p.1) p.2 ∧ CanonRecenterValid (X_R p.1) p.2 ∧
      (|p.2| < ((g p.1).1 : ℝ) →
        let L_mat := limInwardFrameInv false (limX (wR p.1) 0).1 * evalGerm (g p.1) p.2 *
          limInwardFrame true (limX (wL p.1) 0).1
        (evalGerm (g p.1) p.2).det = 1 ∧
        matApp L_mat (canonRecenter p.2 (X_L p.1)).E = (canonRecenter p.2 (X_R p.1)).E ∧
        matApp L_mat (canonRecenter p.2 (X_L p.1)).Y = (canonRecenter p.2 (X_R p.1)).Y) } =
      { p : Ω × ℝ | CanonRecenterValid (X_L p.1) p.2 } ∩
      { p : Ω × ℝ | CanonRecenterValid (X_R p.1) p.2 } ∩
      ({ p : Ω × ℝ | |p.2| < ((g p.1).1 : ℝ) }ᶜ ∪
        ({ p : Ω × ℝ | (evalGerm (g p.1) p.2).det = 1 } ∩
         { p : Ω × ℝ | matApp (limInwardFrameInv false (limX (wR p.1) 0).1 * evalGerm (g p.1) p.2 *
            limInwardFrame true (limX (wL p.1) 0).1) (canonRecenter p.2 (X_L p.1)).E = (canonRecenter p.2 (X_R p.1)).E } ∩
         { p : Ω × ℝ | matApp (limInwardFrameInv false (limX (wR p.1) 0).1 * evalGerm (g p.1) p.2 *
            limInwardFrame true (limX (wL p.1) 0).1) (canonRecenter p.2 (X_L p.1)).Y = (canonRecenter p.2 (X_R p.1)).Y })) := by
    ext p; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩
      rcases h3 with h | ⟨a, b, c⟩; exact Or.inl h; exact Or.inr ⟨⟨a, b⟩, c⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩
      rcases h3 with h | ⟨⟨a, b⟩, c⟩; exact Or.inl h; exact Or.inr ⟨a, b, c⟩
  rw [hEq]
  exact ((measurableSet_canonRecenterValid hXL_m).inter (measurableSet_canonRecenterValid hXR_m)).inter
    ((measurableSet_lt measurable_snd.abs hg1_m).compl.union
      (((hdet_m (measurableSet_singleton 1)).inter
        (measurableSet_eq_fun (measurable_matApp_rv hL_m (measurable_crossing_E hrecL_m)) (measurable_crossing_E hrecR_m))).inter
        (measurableSet_eq_fun (measurable_matApp_rv hL_m (measurable_crossing_Y hrecL_m)) (measurable_crossing_Y hrecR_m))))

/-- Master single-peak exclusion contradiction (`R07` L39 & L159, `R18` L111): under
`RegularProfilesProp` and `VariableLabelRigidityProp`, no positive-mass selection sequence with
strict exponent loss can satisfy `SinglePeakArmHyp`. -/
theorem singlePeak_armHyp_contradiction {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)}
    (H : SinglePeakArmHyp L sub' J_seq Sel) : False := by
  have hγ : 1 < D_minus / D_plus := (one_lt_div hDp).mpr hDm
  obtain ⟨D_exc, hD_cnt, _, hRig⟩ := hVLR (D_minus / D_plus) hγ
  let GF := H.toHighGoodFamily
  obtain ⟨CS, hΩ_good_m, _, hae_ex_k⟩ := exists_singlePeak_selectionLimit L H GF
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  let X_L : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
    limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)
  let X_R : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
    limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)
  obtain ⟨hmeasL, hmeasR, hreg_scale, hacL, hacR, hopp, _⟩ :=
    coupledSelectionLimit_crossings hDp hDm L hℓ_nn hℓ_lt CS hD_cnt
  have hheight_inv := coupledSelectionLimit_height_inv hDp hDm hks_pos hks_lim hDp_lim hDm_lim L
    hℓ_nn hℓ_lt H.strictMono_sub' H.hJ_pos H.hJ_top H.hSel_m H.hδ₀ H.hSel_mass H.hSel_levelVar CS
  have hstable_inv : ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ X₁_t X₂_t : CS.Ω_s → LabeledCrossing (D_minus / D_plus),
        MeasurableCrossingRV X₁_t ∧ MeasurableCrossingRV X₂_t ∧
        (∀ᵐ ω ∂CS.ℙ_s, IsCanonicalRecentering (X_L ω) (X₁_t ω) t ∧ IsCanonicalRecentering (X_R ω) (X₂_t ω) t) ∧
        ∀ S : Set (CrossingCode × CrossingCode), MeasurableSet S → IsDateInvariantPairSet (D_minus / D_plus) S →
          CS.ℙ_s { ω | ((X₁_t ω).encode, (X₂_t ω).encode) ∈ S } = CS.ℙ_s { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S } :=
    Eventually.of_forall fun τ => by
      obtain ⟨hrec_ae, hinv_S⟩ := singlePeak_stable_inv_all hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
        L hℓ_nn hℓ_lt hRP H CS τ
      exact ⟨fun ω => canonRecenter τ (X_L ω), fun ω => canonRecenter τ (X_R ω),
        measurableCrossingRV_canonRecenter_fixed hmeasL τ, measurableCrossingRV_canonRecenter_fixed hmeasR τ,
        hrec_ae, hinv_S⟩
  have hae_good_CS := ae_mem_GoodEndRecSet hDp hDm L hℓ_nn hℓ_lt CS
  let GoodPair : Set (CS.Ω_s × ℝ) := { p |
    CanonRecenterValid (X_L p.1) p.2 ∧ CanonRecenterValid (X_R p.1) p.2 ∧
    (|p.2| < ((CS.z_aux p.1).1.1 : ℝ) →
      let L_mat := limInwardFrameInv false (limX (CS.w_R p.1) 0).1 *
        evalGerm (CS.z_aux p.1).1 p.2 * limInwardFrame true (limX (CS.w_L p.1) 0).1
      (evalGerm (CS.z_aux p.1).1 p.2).det = 1 ∧
      matApp L_mat (canonRecenter p.2 (X_L p.1)).E = (canonRecenter p.2 (X_R p.1)).E ∧
      matApp L_mat (canonRecenter p.2 (X_L p.1)).Y = (canonRecenter p.2 (X_R p.1)).Y) }
  have hGP_m : MeasurableSet GoodPair := measurableSet_goodGermPair hDp hDm hC
    CS.measurable_w_L CS.measurable_u_L CS.measurable_w_R CS.measurable_u_R (measurable_fst.comp CS.measurable_z_aux)
  have hae_stratum : ∀ k : ℕ,
      let r_k := endTransferRadius (GF.C_T k) (1 / 2) (GF.B_term k) (GF.L_max k) (GF.M_end k)
      ∀ᵐ ω ∂CS.ℙ_s, ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 →
        0 < ((CS.z_aux ω).1.1 : ℝ) ∧
        (let L0 := limInwardFrameInv false (limX (CS.w_R ω) 0).1 * evalGerm (CS.z_aux ω).1 0 *
            limInwardFrame true (limX (CS.w_L ω) 0).1;
          matApp L0 (canonRecenter 0 (X_L ω)).E = (canonRecenter 0 (X_R ω)).E ∧
          matApp L0 (canonRecenter 0 (X_L ω)).Y = (canonRecenter 0 (X_R ω)).Y) ∧
        (∀ q : ℚ, |(q : ℝ)| < r_k → |(q : ℝ)| < ((CS.z_aux ω).1.1 : ℝ) →
          (evalGerm (CS.z_aux ω).1 (q : ℝ)).det = 1) ∧
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r_k) r_k)), (ω, t) ∈ GoodPair) := fun k => by
    intro r_k
    have hrk_pos : 0 < r_k := endTransferRadius_pos (GF.hCT k) (GF.hB2 k) (GF.hM_nn k)
    let Ω_k : Set CS.Ω_s := { ω | ((CS.z_aux ω).2 (k : ℤ) : ℝ) = 1 }
    have hΩk_m : MeasurableSet Ω_k := hΩ_good_m k
    have h0_ae := singlePeak_fixed_tau_germ_match hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hℓ_nn hℓ_lt hRP H CS k (τ := 0) (by simpa only [abs_zero] using hrk_pos)
    have hrat_ae : ∀ᵐ ω ∂(CS.ℙ_s.restrict Ω_k), ∀ q : ℚ, |(q : ℝ)| < r_k → |(q : ℝ)| < ((CS.z_aux ω).1.1 : ℝ) →
        (evalGerm (CS.z_aux ω).1 (q : ℝ)).det = 1 := by
      refine ae_all_iff.mpr fun q => ?_
      by_cases hq : |(q : ℝ)| < r_k
      · exact (singlePeak_fixed_tau_germ_match hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
          L hℓ_nn hℓ_lt hRP H CS k hq).mono fun ω hω _ hlt => (hω.2.2.2 hlt).1
      · exact Eventually.of_forall fun _ h => absurd h hq
    have hfub_in : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r_k) r_k)),
        ∀ᵐ ω ∂(CS.ℙ_s.restrict Ω_k), (ω, t) ∈ GoodPair := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht =>
        (singlePeak_fixed_tau_germ_match hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
          L hℓ_nn hℓ_lt hRP H CS k (abs_lt.mpr ht)).mono fun ω hω => ⟨hω.2.1, hω.2.2.1, hω.2.2.2⟩
    have hfub_out : ∀ᵐ ω ∂(CS.ℙ_s.restrict Ω_k),
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-r_k) r_k)), (ω, t) ∈ GoodPair :=
      (Measure.ae_ae_comm (μ := CS.ℙ_s.restrict Ω_k) (ν := (volume : Measure ℝ).restrict (Ioo (-r_k) r_k))
        (p := fun ω t => (ω, t) ∈ GoodPair) hGP_m).mpr hfub_in
    refine (ae_restrict_iff' hΩk_m).mp ?_
    filter_upwards [h0_ae, hrat_ae, hfub_out] with ω h0 hrat hfub
    have h0' := h0.2.2.2 (by simpa only [abs_zero] using h0.1)
    exact ⟨h0.1, ⟨h0'.2.1, h0'.2.2⟩, hrat, hfub⟩
  have hanalytic_match :
      ∀ᵐ ω ∂CS.ℙ_s,
        ∃ (z₁_lift z₂_lift : ℝ × ℝ)
          (C₁ : CanonicalStableCurve (X_L ω).label.scale (X_L ω).label.schedule
            (X_L ω).point.1.val z₁_lift (X_L ω).E (X_L ω).Y (X_L ω).label.multiplier)
          (C₂ : CanonicalStableCurve (X_R ω).label.scale (X_R ω).label.schedule
            (X_R ω).point.1.val z₂_lift (X_R ω).E (X_R ω).Y (X_R ω).label.multiplier)
          (δ : ℝ) (L_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
          radianLiftProj z₁_lift = (X_L ω).point.2 ∧
          radianLiftProj z₂_lift = (X_R ω).point.2 ∧
          0 < δ ∧
          (∀ i j : Fin 2, AnalyticAt ℝ (fun t => L_mat t i j) 0) ∧
          (∀ t ∈ Ioo (-δ) δ, (X_R ω).label.multiplier * (L_mat t).det = (X_L ω).label.multiplier) ∧
          matApp (L_mat 0) (X_L ω).E = (X_R ω).E ∧
          matApp (L_mat 0) (X_L ω).Y = (X_R ω).Y ∧
          ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
            ∃ (E₁_t E₂_t : ℝ × ℝ) (χ₁_t χ₂_t : ℝ),
              (X_L ω).label.multiplier * det2 E₁_t (deriv (C₁.Γ 0) t) = 1 ∧
              (X_R ω).label.multiplier * det2 E₂_t (deriv (C₂.Γ 0) t) = 1 ∧
              IsScheduleRegular (X_L ω).label.scale (X_L ω).label.schedule
                ((X_L ω).point.1, radianLiftProj (C₁.Γ 0 t)) E₁_t (deriv (C₁.Γ 0) t) χ₁_t ∧
              IsScheduleRegular (X_R ω).label.scale (X_R ω).label.schedule
                ((X_R ω).point.1, radianLiftProj (C₂.Γ 0 t)) E₂_t (deriv (C₂.Γ 0) t) χ₂_t ∧
              matApp (L_mat t) E₁_t = E₂_t ∧
              matApp (L_mat t) (deriv (C₁.Γ 0) t) = deriv (C₂.Γ 0) t := by
    filter_upwards [hae_good_CS, hae_ex_k, ae_all_iff.mpr hae_stratum] with ω hG ⟨k, hk1⟩ hstr
    obtain ⟨hg_pos, ⟨h0E, h0Y⟩, hrat, hfub⟩ := hstr k hk1
    let r_k : ℝ := endTransferRadius (GF.C_T k) (1 / 2) (GF.B_term k) (GF.L_max k) (GF.M_end k)
    have hrk_pos : 0 < r_k := endTransferRadius_pos (GF.hCT k) (GF.hB2 k) (GF.hM_nn k)
    let δ : ℝ := min r_k ((CS.z_aux ω).1.1 : ℝ)
    have hδ_pos : 0 < δ := lt_min hrk_pos hg_pos
    obtain ⟨⟨χL, hregL⟩, _, ⟨χR, hregR⟩, _, ⟨CL⟩, ⟨CR⟩⟩ := goodEndRec_crossing_props hDp hDm hC hRP hG
    have hXL_eq : endCrossing hDp hDm hC true ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω))) = X_L ω := by
      simp only [endCrossing, ↓reduceIte, unsquashReal_squashToI1, X_L]
    have hXR_eq : endCrossing hDp hDm hC false ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω))) = X_R ω := by
      simp only [endCrossing, Bool.false_eq_true, ↓reduceIte, unsquashReal_squashToI1, X_R]
    rw [hXL_eq] at hregL CL; rw [hXR_eq] at hregR CR
    have h0L := canonRecenter_zero_E_Y hregL CL
    have h0R := canonRecenter_zero_E_Y hregR CR
    rw [h0L.1, h0R.1] at h0E; rw [h0L.2, h0R.2] at h0Y
    let A_R := limInwardFrameInv false (limX (CS.w_R ω) 0).1
    let A_L := limInwardFrame true (limX (CS.w_L ω) 0).1
    let L_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => A_R * evalGerm (CS.z_aux ω).1 t * A_L
    have hsL : (limX (CS.w_L ω) 0).1 ≠ 0 := ((limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hG.2.2.1.1).1
    have hsR : (limX (CS.w_R ω) 0).1 ≠ 0 := ((limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hG.2.2.2.2.2.2.1.1).1
    have hdet_eq : ∀ t ∈ Ioo (-δ) δ, (X_R ω).label.multiplier * (L_mat t).det = (X_L ω).label.multiplier := fun t ht => by
      have hg1 : (evalGerm (CS.z_aux ω).1 t).det = 1 := evalGerm_det_eq_one_of_rat hg_pos hrat ht
      have hdetFL : A_L.det = -((limX (CS.w_L ω) 0).1) / (2 * Real.pi) ^ 2 := by
        dsimp only [A_L]; rw [limInwardFrame_det]; simp only [↓reduceIte]; ring
      have hdetFR : (limInwardFrame false (limX (CS.w_R ω) 0).1).det = (limX (CS.w_R ω) 0).1 / (2 * Real.pi) ^ 2 := by
        rw [limInwardFrame_det]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hdetAR : A_R.det = ((limX (CS.w_R ω) 0).1 / (2 * Real.pi) ^ 2)⁻¹ := by
        dsimp only [A_R]; rw [limInwardFrameInv_eq hsR, Matrix.det_nonsing_inv, hdetFR, Ring.inverse_eq_inv']
      have hmL : (X_L ω).label.multiplier = -((limX (CS.w_L ω) 0).1) / (2 * Real.pi) ^ 2 := by
        dsimp only [X_L, limInwardCrossing, mkLimitingCrossing, limLabel, limInwardState, limMult]
        simp only [↓reduceIte, hsL]; ring
      have hmR : (X_R ω).label.multiplier = (limX (CS.w_R ω) 0).1 / (2 * Real.pi) ^ 2 := by
        dsimp only [X_R, limInwardCrossing, mkLimitingCrossing, limLabel, limInwardState, limitingRightRev, limMult]
        simp only [Bool.false_eq_true, ↓reduceIte, hsR, one_mul]
      dsimp only [L_mat]
      rw [Matrix.det_mul, Matrix.det_mul, hg1, mul_one, hdetAR, hdetFL, hmL, hmR]
      have hne : (limX (CS.w_R ω) 0).1 / (2 * Real.pi) ^ 2 ≠ 0 := div_ne_zero hsR (pow_ne_zero 2 Real.two_pi_pos.ne')
      field_simp [hne]
    refine ⟨radianTorusLift (X_L ω).point.2, radianTorusLift (X_R ω).point.2, CL, CR, δ, L_mat,
      radianLiftProj_radianTorusLift _, radianLiftProj_radianTorusLift _, hδ_pos,
      fun i j => analyticAt_conj_evalGerm A_R A_L hg_pos i j, hdet_eq, h0E, h0Y, ?_⟩
    -- The two curves have now been fixed. Check their tangent identities
    -- independently of the choices made when constructing the curves.
    as_aux_lemma =>
      have hsub : Ioo (-δ) δ ⊆ Ioo (-r_k) r_k :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      have hpair := ae_restrict_of_ae_restrict_of_subset hsub hfub
      filter_upwards [hpair, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      obtain ⟨hvL, hvR, hmt⟩ := ht
      obtain ⟨_, hE, hY⟩ := hmt ((abs_lt.mpr ht_mem).trans_le (min_le_right _ _))
      obtain ⟨_, _, hYL, χL', hL⟩ := isCanonicalRecentering_of_canonRecenterValid hregL CL hvL
      obtain ⟨_, _, hYR, χR', hR⟩ := isCanonicalRecentering_of_canonRecenterValid hregR CR hvR
      exact ⟨(canonRecenter t (X_L ω)).E, (canonRecenter t (X_R ω)).E, χL', χR',
        by rw [← hYL]; exact (canonRecenter t (X_L ω)).bracket_one,
        by rw [← hYR]; exact (canonRecenter t (X_R ω)).bracket_one,
        hL, hR, hE, (congrArg (matApp (L_mat t)) hYL.symm).trans (hY.trans hYR)⟩
  let M : CrossingMatchLaw (D_minus / D_plus) D_exc :=
    { Ω := CS.Ω_s, mΩ := CS.mΩ_s, π := CS.ℙ_s, isProb := CS.isProb_s,
      X₁ := X_L, X₂ := X_R, meas₁ := hmeasL, meas₂ := hmeasR,
      regular_and_scale := hreg_scale, ac₁ := hacL, ac₂ := hacR,
      height_inv := hheight_inv, stable_inv := hstable_inv, analytic_match := hanalytic_match }
  exact opposite_sign_multiplier_label_contradiction hRig M
    (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 Real.two_pi_pos.ne'))) hopp

end

end SmallParameterStandardMap.TwoPeak.R18
