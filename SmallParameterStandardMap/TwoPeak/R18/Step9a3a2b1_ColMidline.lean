module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3a2a_RowFiberBounds
public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3a1_LocalGermSteps

@[expose] public section

/-!
# `R18` Step 9a3a2b1: Measurable `Q`-Midline Intercept & Orbit Matching (`R15` L129–152, L182)

1. `qArmRealPass`, `measurable_qArmRealPass`, and `qArmRealPass_eq_G_Q`: Borel-measurable real
   `Q`-to-`0` passage map iterating `germFwdReal` (`Q ≤ 0`) or `germInvReal` (`Q > 0`), agreeing
   identically with `G_Q y = Re (Φ_Q 0 (y.1, y.2))` on `norm2 y ≤ 50 * d_tile * exp (-b₀)`.
2. `r15MidlineS`, `r15MidlineH`, `r15ColLabelOf`, and their Borel measurability via countable
   rational supremum in `ℝ≥0∞`.
3. `r15ColDepthThresh`, `r15ColTileCover`, and `r15_midline_spec_and_range`: proves exact midline
   crossing, `|s_*| ≤ 2 * d_tile`, `|h_mid - u.1| ≤ (1 / 2) * d_tile`, and the explicit tile range
   cover `card ≤ ⌊3 * d_tile * exp (200 * D_band)⌋ + 3` (`H(C' | T) ≤ (200 - a₀) D_band + O(1)`).
4. `r15_col_fiber_slope_and_Q_lift` (`R15` L147–161): for any two entries sharing `(D_band, θ, T, C')`,
   proves `Q' = Q`, column slope `|u'.1 - u.1| ≤ 2 * ζ_D * |u'.2 - u.2| + 2 * exp (-200 * D_band)`,
   vertical `Q`-parameter `|(u'.2 - u.2) - s_Q| ≤ ζ_D * |s_Q|`, and `Q`-cylinder error
   `≤ exp (-196 * D_band)`.
5. `r15FinePCellCover` (`card ≤ 43`) and `r15_fineP_fiber_bound` (`R15` L163): given `(D_band, θ, R, C', T)`,
   the fine `P`-cell `F_P` takes at most `43` values.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Measurable `Q`-to-`0` Real Passage & Exact Agreement with `G_Q` -/

/-- Forward real germ iteration from `Q` to `Q + n` (used when `Q ≤ 0`). -/
def qArmRealPassFwd {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (orb : ℤ → Torus) (Q : ℤ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, y => y
  | n + 1, y => germFwdReal SD (orb (Q + (n : ℤ))) (qArmRealPassFwd SD orb Q n y)

/-- Backward real germ iteration from `Q` to `Q - n` (used when `Q > 0`). -/
def qArmRealPassBwd {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (orb : ℤ → Torus) (Q : ℤ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, y => y
  | n + 1, y => germInvReal SD (orb (Q - ((n + 1 : ℕ) : ℤ))) (qArmRealPassBwd SD orb Q n y)

/-- Borel-measurable real `Q`-to-`0` passage map along orbit `orb`. -/
def qArmRealPass {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (orb : ℤ → Torus) (Q : ℤ) (y : ℝ × ℝ) : ℝ × ℝ :=
  if Q ≤ 0 then qArmRealPassFwd SD orb Q (-Q).toNat y
  else qArmRealPassBwd SD orb Q Q.toNat y

lemma measurable_qArmRealPass {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (Q : ℤ) :
    Measurable fun q : LiftState Torus × (ℝ × ℝ) => qArmRealPass SD q.1.1 Q q.2 := by
  have hm_orb : ∀ t : ℤ, Measurable fun q : LiftState Torus × (ℝ × ℝ) => q.1.1 t := fun t =>
    ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst).comp measurable_fst
  have hm_fwd : ∀ n : ℕ, Measurable fun q : LiftState Torus × (ℝ × ℝ) => qArmRealPassFwd SD q.1.1 Q n q.2 := fun n => by
    induction n with
    | zero => exact measurable_snd
    | succ r ih =>
      have hp : Measurable fun q : LiftState Torus × (ℝ × ℝ) => (q.1.1 (Q + (r : ℤ)), qArmRealPassFwd SD q.1.1 Q r q.2) :=
        (hm_orb (Q + (r : ℤ))).prodMk ih
      intro s hs; exact hp ((measurable_germFwdReal SD) hs)
  have hm_bwd : ∀ n : ℕ, Measurable fun q : LiftState Torus × (ℝ × ℝ) => qArmRealPassBwd SD q.1.1 Q n q.2 := fun n => by
    induction n with
    | zero => exact measurable_snd
    | succ r ih =>
      have hp : Measurable fun q : LiftState Torus × (ℝ × ℝ) => (q.1.1 (Q - ((r + 1 : ℕ) : ℤ)), qArmRealPassBwd SD q.1.1 Q r q.2) :=
        (hm_orb (Q - ((r + 1 : ℕ) : ℤ))).prodMk ih
      intro s hs; exact hp ((measurable_germInvReal SD) hs)
  unfold qArmRealPass; split_ifs
  · exact hm_fwd (-Q).toNat
  · exact hm_bwd Q.toNat

/-- Helper: `exp (-(5/10000) D_band) ≤ (1024 * stepBound^4)⁻¹` whenever `D_band ≥ 100000` and
`stepBound ≤ exp ((1/10000) D_band)`. -/
lemma exp_neg5_le_inv_1024_stepBound4 {D_band B : ℝ} (hDb : 100000 ≤ D_band) (hB2 : 2 ≤ B)
    (hB_le : B ≤ Real.exp ((1 / 10000 : ℝ) * D_band)) :
    Real.exp (-(5 / 10000 : ℝ) * D_band) ≤ (1024 * B ^ 4)⁻¹ := by
  have he7 : (1024 : ℝ) ≤ Real.exp 7 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith only [he]
    have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by nlinarith only [h2]
    have h6 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by nlinarith only [h2, h4]
    rw [h7]; nlinarith only [he, h6]
  have hpow : B ^ 4 ≤ Real.exp ((4 / 10000 : ℝ) * D_band) :=
    (pow_le_pow_left₀ (by linarith only [hB2]) hB_le 4).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hden : 1024 * B ^ 4 ≤ Real.exp ((5 / 10000 : ℝ) * D_band) := by
    calc 1024 * B ^ 4 ≤ Real.exp 7 * Real.exp ((4 / 10000 : ℝ) * D_band) :=
          mul_le_mul he7 hpow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (7 + (4 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]
      _ ≤ Real.exp ((5 / 10000 : ℝ) * D_band) := Real.exp_le_exp.mpr (by linarith only [hDb])
  rw [show -(5 / 10000 : ℝ) * D_band = -((5 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]
  exact inv_anti₀ (by positivity) hden

/-- Exact equality `qArmRealPass SD orb Q y = Re (Φ_Q 0 (y.1, y.2))` from the 5th conjunct of
`r15_Q_disk_and_column_lift`. -/
lemma qArmRealPass_eq_G_Q {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} (horb : ∀ i, orb i ∈ F.goodCarrier k_s)
    {Q : ℤ} {D_band : ℝ} (hDb : 100000 ≤ D_band)
    {Φ_Q : ℤ → ℂ × ℂ → ℂ × ℂ} {y : ℝ × ℝ}
    (hQ_id : Φ_Q Q ((y.1 : ℂ), (y.2 : ℂ)) = ((y.1 : ℂ), (y.2 : ℂ)))
    (hrec : ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
      (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).1.im = 0 ∧ (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).2.im = 0 ∧
      cNorm (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
      (F.sec k_s).stepBound (orb i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
      (i < max Q 0 → Φ_Q (i + 1) ((y.1 : ℂ), (y.2 : ℂ)) = SD.germFwd (orb i) (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))))) :
    qArmRealPass SD orb Q y = ((Φ_Q 0 ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ_Q 0 ((y.1 : ℂ), (y.2 : ℂ))).2.re) := by
  let reP : ℤ → ℝ × ℝ := fun i => ((Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))).2.re)
  have hofR : ∀ i, min Q 0 ≤ i → i ≤ max Q 0 → (((reP i).1 : ℂ), ((reP i).2 : ℂ)) = Φ_Q i ((y.1 : ℂ), (y.2 : ℂ)) :=
    fun i hi1 hi2 => by
      have him := hrec i hi1 hi2
      ext <;> simp [reP, Complex.ext_iff, him.1, him.2.1]
  have hnorm_eq : ∀ i, min Q 0 ≤ i → i ≤ max Q 0 → norm2 (reP i) = cNorm (Φ_Q i ((y.1 : ℂ), (y.2 : ℂ))) :=
    fun i hi1 hi2 => by
      rw [← hofR i hi1 hi2]; unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]
  unfold qArmRealPass
  split_ifs with hQ
  · have hstep : ∀ n : ℕ, n ≤ (-Q).toNat → qArmRealPassFwd SD orb Q n y = reP (Q + (n : ℤ)) := fun n => by
      induction n with
      | zero => intro _; simp [qArmRealPassFwd, reP, hQ_id]
      | succ r ih =>
        intro hr
        have hi1 : min Q 0 ≤ Q + (r : ℤ) := by rw [min_eq_left hQ]; omega
        have hi2 : Q + (r : ℤ) ≤ max Q 0 := by rw [max_eq_right hQ]; omega
        have hlt : Q + (r : ℤ) < max Q 0 := by rw [max_eq_right hQ]; omega
        have hri := hrec (Q + (r : ℤ)) hi1 hi2
        have hB2 := (SD.germ_spec (horb (Q + (r : ℤ)))).1
        have hlt_inv : norm2 (reP (Q + (r : ℤ))) < ((F.sec k_s).stepBound (orb (Q + (r : ℤ))))⁻¹ := by
          rw [hnorm_eq _ hi1 hi2]
          exact hri.2.2.1.trans_lt ((Real.exp_lt_exp.mpr (show -(5 / 10000 : ℝ) * D_band < -(1 / 10000 : ℝ) * D_band by linarith only [hDb])).trans_le
            (by rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]; exact inv_anti₀ (by linarith only [hB2]) hri.2.2.2.1))
        have hsq : (reP (Q + (r : ℤ))).1 ^ 2 + (reP (Q + (r : ℤ))).2 ^ 2 <
            ((F.sec k_s).stepBound (orb (Q + (r : ℤ))))⁻¹ ^ 2 := by
          have h1 := pow_lt_pow_left₀ hlt_inv (norm2_nonneg' _) two_ne_zero
          rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at h1
        dsimp only [qArmRealPassFwd]; rw [ih (by omega), germFwdReal_eq_germFwd SD (horb _) hsq,
          hofR _ hi1 hi2, ← hri.2.2.2.2 hlt, show Q + ((r + 1 : ℕ) : ℤ) = Q + (r : ℤ) + 1 by omega]
    have h0 := hstep (-Q).toNat le_rfl
    rwa [show Q + ((-Q).toNat : ℤ) = 0 by omega] at h0
  · push Not at hQ
    have hstep : ∀ n : ℕ, n ≤ Q.toNat → qArmRealPassBwd SD orb Q n y = reP (Q - (n : ℤ)) := fun n => by
      induction n with
      | zero => intro _; simp [qArmRealPassBwd, reP, hQ_id]
      | succ r ih =>
        intro hr
        set i : ℤ := Q - ((r + 1 : ℕ) : ℤ)
        have hi1 : min Q 0 ≤ i := by rw [min_eq_right hQ.le]; omega
        have hi2 : i ≤ max Q 0 := by rw [max_eq_left hQ.le]; omega
        have hi1' : min Q 0 ≤ i + 1 := by rw [min_eq_right hQ.le]; omega
        have hi2' : i + 1 ≤ max Q 0 := by rw [max_eq_left hQ.le]; omega
        have hlt : i < max Q 0 := by rw [max_eq_left hQ.le]; omega
        have hri := hrec i hi1 hi2
        have hri' := hrec (i + 1) hi1' hi2'
        have hB2 := (SD.germ_spec (horb i)).1
        have hle_1024 : norm2 (reP (i + 1)) ≤ (1024 * ((F.sec k_s).stepBound (orb i)) ^ 4)⁻¹ := by
          rw [hnorm_eq _ hi1' hi2']
          exact hri'.2.2.1.trans (exp_neg5_le_inv_1024_stepBound4 hDb hB2 hri.2.2.2.1)
        have hin_r2 : Φ_Q i ((y.1 : ℂ), (y.2 : ℂ)) ∈ cBall (2 * ((F.sec k_s).stepBound (orb i)) ^ 2)⁻¹ := by
          rw [mem_cBall_iff (by positivity)]
          have hle := hri.2.2.1.trans (exp_neg5_le_inv_1024_stepBound4 hDb hB2 hri.2.2.2.1)
          exact hle.trans_lt (inv_strictAnti₀ (by positivity) (by
            set B := (F.sec k_s).stepBound (orb i)
            have h1 : B ^ 2 ≤ B ^ 4 := by nlinarith only [hB2, show 4 ≤ B ^ 2 by nlinarith only [hB2]]
            nlinarith only [hB2, h1]))
        have hinv_eq : SD.germInv (orb i) (Φ_Q (i + 1) ((y.1 : ℂ), (y.2 : ℂ))) = Φ_Q i ((y.1 : ℂ), (y.2 : ℂ)) := by
          rw [hri.2.2.2.2 hlt]; exact ((SD.germ_spec (horb i)).2.2.2.2.2.2.1 _ hin_r2).2.1
        dsimp only [qArmRealPassBwd]
        rw [ih (by omega), show Q - (r : ℤ) = i + 1 by omega, germInvReal_eq_germInv SD (horb i) hle_1024,
          hofR _ hi1' hi2', hinv_eq]
    have h0 := hstep Q.toNat le_rfl
    rwa [show Q - (Q.toNat : ℤ) = 0 by omega] at h0

/-! ## 2. Measurable `Q`-Midline Parameter `r15MidlineS`, Intercept `r15MidlineH` & Column Label `C'` -/

/-- Scaled `Q`-peak axis vector `w_Q = (exp (-H(Q)) / det2(e_Q, v_Q)) • v_Q` at tag `θ`. -/
def r15QWVec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) (x : LiftState Torus) : ℝ × ℝ :=
  let v_Q := unitSectorAxis θ.s_Q
  let d_Q := det2 (x.2.1 θ.tQ) v_Q
  (Real.exp (-SL.H x θ.tQ) / d_Q) • v_Q

lemma measurable_r15QWVec {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (θ : R15Tag) :
    Measurable (r15QWVec SL θ) := by
  have hm_e : Measurable fun x : LiftState Torus => x.2.1 θ.tQ :=
    ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) θ.tQ).comp measurable_fst).comp measurable_snd
  have hm_d : Measurable fun x : LiftState Torus => det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) := by
    unfold det2; exact (hm_e.fst.mul measurable_const).sub (hm_e.snd.mul measurable_const)
  have hm_c : Measurable fun x : LiftState Torus => Real.exp (-SL.H x θ.tQ) / det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) :=
    (Real.measurable_exp.comp (SL.measurable_H θ.tQ).neg).div hm_d
  exact hm_c.smul measurable_const

/-- Vertical midline coordinate `v_mid = (T.2 + 1 / 2) * d_tile` of tile `T`. -/
def r15TileMidV (a₀ D_band : ℝ) (T : ℤ × ℤ) : ℝ :=
  ((T.2 : ℝ) + 1 / 2) * r15TileScale a₀ D_band

/-- Measurable `U⁻¹`-coordinate image of `s • w_Q` under `qArmRealPass`. -/
def r15QArmU {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) (s : ℝ) : ℝ × ℝ :=
  r15ValleyUCoord F k_s β D_band θ x +
    matApp (r15TagUInv β D_band θ) (qArmRealPass SD x.1 θ.tQ (s • r15QWVec SL θ x))

lemma measurable_r15QArmU {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β D_band : ℝ) (θ : R15Tag) :
    Measurable fun q : LiftState Torus × ℝ => r15QArmU SD SL β D_band θ q.1 q.2 := by
  have hm_u : Measurable fun q : LiftState Torus × ℝ => r15ValleyUCoord F k_s β D_band θ q.1 :=
    (measurable_r15ValleyUCoord F k_s β D_band θ).comp measurable_fst
  have hm_y : Measurable fun q : LiftState Torus × ℝ => q.2 • r15QWVec SL θ q.1 :=
    measurable_snd.smul ((measurable_r15QWVec SL θ).comp measurable_fst)
  have hm_p : Measurable fun q : LiftState Torus × ℝ => qArmRealPass SD q.1.1 θ.tQ (q.2 • r15QWVec SL θ q.1) :=
    (measurable_qArmRealPass SD θ.tQ).comp (measurable_fst.prodMk hm_y)
  have hm_m : Measurable fun q : LiftState Torus × ℝ => matApp (r15TagUInv β D_band θ) (qArmRealPass SD q.1.1 θ.tQ (q.2 • r15QWVec SL θ q.1)) := by
    unfold matApp
    exact ((measurable_const.mul hm_p.fst).add (measurable_const.mul hm_p.snd)).prodMk
      ((measurable_const.mul hm_p.fst).add (measurable_const.mul hm_p.snd))
  exact hm_u.add hm_m

/-- Borel-measurable `Q`-midline parameter `s_* ∈ [-4 d_tile, 4 d_tile]` via countable rational `iSup` in `ℝ≥0∞`. -/
def r15MidlineS {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℝ :=
  let d_tile := r15TileScale a₀ D_band
  let v_mid := r15TileMidV a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x)
  (⨆ q : ℚ,
    if (-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ (r15QArmU SD SL β D_band θ x (q : ℝ)).2 ≤ v_mid)
    then ENNReal.ofReal ((q : ℝ) + 4 * d_tile) else 0).toReal - 4 * d_tile

/-- Borel-measurable `Q`-midline horizontal intercept `h_mid(x)` in unscaled `U⁻¹`-coordinates. -/
def r15MidlineH {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℝ :=
  (r15QArmU SD SL β D_band θ x (r15MidlineS SD SL β a₀ D_band θ x)).1

/-- Rounded column label `C' = ⌊h_mid(x) * exp (200 * D_band)⌋ : ℤ` (`R15` L147 & L182). -/
def r15ColLabelOf {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : ℤ :=
  Int.floor (r15MidlineH SD SL β a₀ D_band θ x * Real.exp (200 * D_band))

lemma measurable_r15MidlineS {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β a₀ D_band : ℝ) (θ : R15Tag) :
    Measurable (r15MidlineS SD SL β a₀ D_band θ) := by
  have hm_vmid : Measurable fun x : LiftState Torus => r15TileMidV a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x) :=
    (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_r15TileIdx F k_s β a₀ D_band θ).snd).add
      measurable_const).mul measurable_const
  have hm_sup : Measurable fun x : LiftState Torus =>
      ⨆ q : ℚ, if (-4 * r15TileScale a₀ D_band ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * r15TileScale a₀ D_band ∧
          (r15QArmU SD SL β D_band θ x (q : ℝ)).2 ≤ r15TileMidV a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x))
        then ENNReal.ofReal ((q : ℝ) + 4 * r15TileScale a₀ D_band) else 0 := by
    refine Measurable.iSup fun q => ?_
    have hm_V : Measurable fun x : LiftState Torus => (r15QArmU SD SL β D_band θ x (q : ℝ)).2 :=
      measurable_snd.comp ((measurable_r15QArmU SD SL β D_band θ).comp (measurable_id.prodMk measurable_const))
    have hm_pred : MeasurableSet { x : LiftState Torus |
        -4 * r15TileScale a₀ D_band ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * r15TileScale a₀ D_band ∧
        (r15QArmU SD SL β D_band θ x (q : ℝ)).2 ≤ r15TileMidV a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x) } :=
      (measurableSet_le (f := fun _ : LiftState Torus => -4 * r15TileScale a₀ D_band) (g := fun _ => (q : ℝ))
          measurable_const measurable_const).inter
        ((measurableSet_le (f := fun _ : LiftState Torus => (q : ℝ)) (g := fun _ => 4 * r15TileScale a₀ D_band)
          measurable_const measurable_const).inter (measurableSet_le hm_V hm_vmid))
    exact Measurable.ite hm_pred measurable_const measurable_const
  exact (ENNReal.measurable_toReal.comp hm_sup).sub measurable_const

lemma measurable_r15MidlineH {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β a₀ D_band : ℝ) (θ : R15Tag) :
    Measurable (r15MidlineH SD SL β a₀ D_band θ) :=
  measurable_fst.comp ((measurable_r15QArmU SD SL β D_band θ).comp
    (measurable_id.prodMk (measurable_r15MidlineS SD SL β a₀ D_band θ)))

lemma measurable_r15ColLabelOf {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β a₀ D_band : ℝ) (θ : R15Tag) :
    Measurable (r15ColLabelOf SD SL β a₀ D_band θ) :=
  Int.measurable_floor.comp ((measurable_r15MidlineH SD SL β a₀ D_band θ).mul measurable_const)

/-- Explicit finite cover of all rounded column labels `C'` inside tile `T` (`R15` L182). -/
def r15ColTileCover (a₀ D_band : ℝ) (T : ℤ × ℤ) : Finset ℤ :=
  let d_tile := r15TileScale a₀ D_band
  let lo : ℤ := Int.floor (((T.1 : ℝ) - 1) * d_tile * Real.exp (200 * D_band))
  let hi : ℤ := Int.floor (((T.1 : ℝ) + 2) * d_tile * Real.exp (200 * D_band))
  Finset.Icc lo hi

lemma r15ColTileCover_card_le {a₀ D_band : ℝ} (ha₀ : 0 ≤ a₀) (hDb : 0 ≤ D_band) (T : ℤ × ℤ) :
    ((r15ColTileCover a₀ D_band T).card : ℝ) ≤ 3 * Real.exp ((200 - a₀) * D_band) + 2 := by
  unfold r15ColTileCover
  set d_tile := r15TileScale a₀ D_band
  set E := Real.exp (200 * D_band)
  set lo : ℤ := Int.floor (((T.1 : ℝ) - 1) * d_tile * E)
  set hi : ℤ := Int.floor (((T.1 : ℝ) + 2) * d_tile * E)
  have hlo_le : ((T.1 : ℝ) - 1) * d_tile * E - 1 < (lo : ℝ) := Int.sub_one_lt_floor _
  have hhi_le : (hi : ℝ) ≤ ((T.1 : ℝ) + 2) * d_tile * E := Int.floor_le _
  have hdiff : (hi : ℝ) + 1 - (lo : ℝ) ≤ 3 * d_tile * E + 2 := by linarith
  have hdt := (r15TileScale_bounds ha₀ hDb).2
  have h3E : 3 * d_tile * E ≤ 3 * Real.exp ((200 - a₀) * D_band) := by
    calc 3 * d_tile * E ≤ 3 * Real.exp (-a₀ * D_band) * Real.exp (200 * D_band) := by
          gcongr
      _ = 3 * Real.exp ((200 - a₀) * D_band) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [Int.card_Icc]
  have hge0 : 0 ≤ hi + 1 - lo := by
    have : (0 : ℝ) < (hi : ℝ) + 1 - (lo : ℝ) := by
      have : lo ≤ hi := Int.floor_mono (by nlinarith [r15TileScale_pos a₀ D_band, Real.exp_pos (200 * D_band)])
      exact_mod_cast (show (0 : ℤ) < hi + 1 - lo by omega)
    exact_mod_cast this.le
  have hcast : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hge0]; push_cast; ring
  rw [hcast]; linarith

/-! ## 3. Midline Existence, Exact Value of `r15MidlineS` & Tile Range Bound (`R15` L103, L182) -/

/-- Explicit stage-independent dyadic-band threshold for `R15` column midline & fiber bounds. -/
def r15ColDepthThresh (C_B C_T d_shape a_ref : ℝ) (L_cut : ℕ) : ℝ :=
  max (r15RowDepthThresh C_B C_T d_shape a_ref L_cut) (qDiskDepthThresh C_B C_T d_shape L_cut)

/-- Helper: rational `iSup` in `ℝ≥0∞` recovers the unique root `s_* ∈ (-4 d, 4 d)` of a continuous
strictly increasing function `V` on `[-4 d, 4 d]`. -/
private lemma rat_iSup_eq_root {V : ℝ → ℝ} {d v_mid s_star : ℝ} (_hd : 0 < d)
    (hs_lo : -4 * d < s_star) (hs_hi : s_star < 4 * d)
    (hV_mono : StrictMonoOn V (Icc (-4 * d) (4 * d))) (hV_root : V s_star = v_mid) :
    (⨆ q : ℚ, if (-4 * d ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d ∧ V (q : ℝ) ≤ v_mid)
      then ENNReal.ofReal ((q : ℝ) + 4 * d) else 0).toReal - 4 * d = s_star := by
  have hsup_eq : (⨆ q : ℚ, if (-4 * d ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d ∧ V (q : ℝ) ≤ v_mid)
      then ENNReal.ofReal ((q : ℝ) + 4 * d) else 0) = ENNReal.ofReal (s_star + 4 * d) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun q => ?_
      split_ifs with hq
      · refine ENNReal.ofReal_le_ofReal ?_
        have hq_le : (q : ℝ) ≤ s_star := by
          by_contra hgt; push Not at hgt
          have hlt := hV_mono ⟨hs_lo.le, hs_hi.le⟩ ⟨hq.1, hq.2.1⟩ hgt
          linarith [hV_root, hq.2.2]
        linarith
      · exact zero_le
    · have hfin : (⨆ q' : ℚ, if (-4 * d ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ 4 * d ∧ V (q' : ℝ) ≤ v_mid)
          then ENNReal.ofReal ((q' : ℝ) + 4 * d) else 0) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (iSup_le fun q' => by
          split_ifs with hq'
          · exact ENNReal.ofReal_le_ofReal (by linarith [hq'.2.1])
          · exact zero_le) (ENNReal.ofReal_lt_top (r := 8 * d)))
      refine (ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (-4 * d) (s_star - ε) < s_star from
        max_lt hs_lo (by linarith))
      have hq_lo : -4 * d ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
      have hq_hi : (q : ℝ) ≤ 4 * d := hq2.le.trans hs_hi.le
      have hq_V : V (q : ℝ) ≤ v_mid :=
        hV_root ▸ (hV_mono ⟨hq_lo, hq_hi⟩ ⟨hs_lo.le, hs_hi.le⟩ hq2).le
      have hle_sup : ENNReal.ofReal ((q : ℝ) + 4 * d) ≤ ⨆ q' : ℚ,
          if (-4 * d ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ 4 * d ∧ V (q' : ℝ) ≤ v_mid)
          then ENNReal.ofReal ((q' : ℝ) + 4 * d) else 0 :=
        le_iSup_of_le q (by simp [hq_hi, hq_V, show -(4 * d) ≤ (q : ℝ) by linarith])
      have htoR := ENNReal.toReal_mono hfin hle_sup
      rw [ENNReal.toReal_ofReal (by linarith)] at htoR
      have hq_eps : s_star - ε < (q : ℝ) := (le_max_right _ _).trans_lt hq1
      linarith
  rw [hsup_eq, ENNReal.toReal_ofReal (by linarith)]; ring

/-- Helper: `1D` MVT along `s ↦ U⁻¹ (G_Q (s • w_Q))` on `|s| ≤ 4 * d_tile`. -/
lemma qArm_uinv_vel_and_mvt {G_Q : ℝ × ℝ → ℝ × ℝ} {DG_Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U_inv : Matrix (Fin 2) (Fin 2) ℝ} {w_Q : ℝ × ℝ} {d_tile b₀ ζ : ℝ}
    (hd_pos : 0 < d_tile) (_hζ_nn : 0 ≤ ζ) (hζ_le : ζ ≤ 1 / 4)
    (hwQ_norm : norm2 w_Q ≤ 2 * Real.exp (-b₀)) (_hG0 : G_Q (0, 0) = (0, 0))
    (hG_fd : ∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      HasFDerivAt G_Q (matCLM (DG_Q y)) y ∧ norm2 (matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1)) ≤ ζ) :
    let F : ℝ → ℝ × ℝ := fun s => matApp U_inv (G_Q (s • w_Q))
    ContinuousOn F (Icc (-4 * d_tile) (4 * d_tile)) ∧
    StrictMonoOn (fun s => (F s).2) (Icc (-4 * d_tile) (4 * d_tile)) ∧
    (∀ s₁ s₂ : ℝ, |s₁| ≤ 4 * d_tile → |s₂| ≤ 4 * d_tile →
      |((F s₂).2 - (F s₁).2) - (s₂ - s₁)| ≤ ζ * |s₂ - s₁| ∧
      |(F s₂).1 - (F s₁).1| ≤ ζ * |s₂ - s₁|) := by
  intro F
  have hsm_in : ∀ s : ℝ, |s| ≤ 4 * d_tile → norm2 (s • w_Q) ≤ 50 * d_tile * Real.exp (-b₀) := fun s hs => by
    rw [norm2_smul_eq']
    calc |s| * norm2 w_Q ≤ (4 * d_tile) * (2 * Real.exp (-b₀)) := mul_le_mul hs hwQ_norm (norm2_nonneg' _) (by positivity)
      _ = 8 * d_tile * Real.exp (-b₀) := by ring
      _ ≤ 50 * d_tile * Real.exp (-b₀) := by nlinarith [Real.exp_pos (-b₀)]
  have hder : ∀ s : ℝ, |s| ≤ 4 * d_tile →
      HasDerivAt F (matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q)) s ∧
      |(matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q)).1| ≤ ζ ∧
      |(matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q)).2 - 1| ≤ ζ := fun s hs => by
    have hfd := hG_fd (s • w_Q) (hsm_in s hs)
    have hlin : HasDerivAt (fun t : ℝ => t • w_Q) w_Q s := by simpa using (hasDerivAt_id s).smul_const w_Q
    have hcomp : HasDerivAt (fun t : ℝ => G_Q (t • w_Q)) (matApp (DG_Q (s • w_Q)) w_Q) s := by
      simpa only [Function.comp_def, matCLM_apply] using hfd.1.comp_hasDerivAt s hlin
    have hU : HasDerivAt F (matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q)) s := by
      simpa only [F, Function.comp_def, matCLM_apply] using (matCLM U_inv).hasFDerivAt.comp_hasDerivAt s hcomp
    have h1 : |(matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q)).1| ≤ ζ := by
      have hle := (norm_fst_le (matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q) - (0, 1))).trans (norm_le_norm2' _)
      simp only [Prod.fst_sub, sub_zero, Real.norm_eq_abs] at hle; exact hle.trans hfd.2
    have h2 : |(matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q)).2 - 1| ≤ ζ := by
      have hle := (norm_snd_le (matApp U_inv (matApp (DG_Q (s • w_Q)) w_Q) - (0, 1))).trans (norm_le_norm2' _)
      simp only [Prod.snd_sub, Real.norm_eq_abs] at hle; exact hle.trans hfd.2
    exact ⟨hU, h1, h2⟩
  have hcont : ContinuousOn F (Icc (-4 * d_tile) (4 * d_tile)) := fun s hs =>
    (hder s (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)).1.continuousAt.continuousWithinAt
  have hmvt : ∀ s₁ s₂ : ℝ, |s₁| ≤ 4 * d_tile → |s₂| ≤ 4 * d_tile →
      |((F s₂).2 - (F s₁).2) - (s₂ - s₁)| ≤ ζ * |s₂ - s₁| ∧
      |(F s₂).1 - (F s₁).1| ≤ ζ * |s₂ - s₁| := fun s₁ s₂ hs1 hs2 => by
    have hseg : ∀ t ∈ Icc (min s₁ s₂) (max s₁ s₂), |t| ≤ 4 * d_tile := fun t ht => by
      have hlo : -(4 * d_tile) ≤ min s₁ s₂ := le_min (abs_le.mp hs1).1 (abs_le.mp hs2).1
      have hhi : max s₁ s₂ ≤ 4 * d_tile := max_le (abs_le.mp hs1).2 (abs_le.mp hs2).2
      exact abs_le.mpr ⟨by linarith [ht.1, hlo], by linarith [ht.2, hhi]⟩
    have hm1 := (convex_Icc (min s₁ s₂) (max s₁ s₂)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => (F t).2 - t) (C := ζ)
      (fun t ht => (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).sub (hasDerivAt_id t)).differentiableAt)
      (fun t ht => by
        have hd := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).sub (hasDerivAt_id t)).deriv
        change deriv (fun s => (F s).2 - s) t = (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).2 - 1 at hd
        rw [hd, Real.norm_eq_abs]; exact (hder t (hseg t ht)).2.2)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hm2 := (convex_Icc (min s₁ s₂) (max s₁ s₂)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => (F t).1) (C := ζ)
      (fun t ht => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).differentiableAt)
      (fun t ht => by
        have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).deriv
        change deriv (fun s => (F s).1) t = (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).1 at hd
        rw [hd, Real.norm_eq_abs]; exact (hder t (hseg t ht)).2.1)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    simp only [Real.norm_eq_abs] at hm1 hm2
    exact ⟨by rwa [show (F s₂).2 - s₂ - ((F s₁).2 - s₁) = ((F s₂).2 - (F s₁).2) - (s₂ - s₁) by ring] at hm1, hm2⟩
  have hmono : StrictMonoOn (fun s => (F s).2) (Icc (-4 * d_tile) (4 * d_tile)) := fun s₁ hs1 s₂ hs2 hlt => by
    have h1 := (hmvt s₁ s₂ (abs_le.mpr ⟨by linarith [hs1.1], hs1.2⟩) (abs_le.mpr ⟨by linarith [hs2.1], hs2.2⟩)).1
    rw [abs_of_pos (sub_pos.mpr hlt)] at h1
    have hlo := (abs_le.mp h1).1
    nlinarith only [hlo, hlt, hζ_le]
  exact ⟨hcont, hmono, hmvt⟩

/-- **Midline Existence, Exact Value & Tile Range Theorem (`R15` L103, L182)**:
For `x ∈ R15ValleySelection` at `(D_band, θ)` with `D_band ≥ r15ColDepthThresh`,
`r15MidlineS` hits the tile midline `v_mid` uniquely inside `|s_*| ≤ 2 * d_tile`,
`|r15MidlineH - u.1| ≤ (1 / 2) * d_tile`, and `r15ColLabelOf ∈ r15ColTileCover`. -/
theorem r15_midline_spec_and_range {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (ha₀_lo : 2 * ρ + 1 / 512 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_big : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    {θ : R15Tag} {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDbx : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hθx : r15TagOf SL β x = θ) :
    let d_tile := r15TileScale a₀ D_band
    let T := r15TileIdx F k_s β a₀ D_band θ x
    let u := r15ValleyUCoord F k_s β D_band θ x
    let s_mid := r15MidlineS SD SL β a₀ D_band θ x
    let h_mid := r15MidlineH SD SL β a₀ D_band θ x
    |s_mid| ≤ 2 * d_tile ∧
    r15QArmU SD SL β D_band θ x s_mid = (h_mid, r15TileMidV a₀ D_band T) ∧
    |h_mid - u.1| ≤ (1 / 2 : ℝ) * d_tile ∧
    r15ColLabelOf SD SL β a₀ D_band θ x ∈ r15ColTileCover a₀ D_band T := by
  intro d_tile T u s_mid h_mid
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hDb_q : qDiskDepthThresh C_B C_T d_shape L_cut ≤ D_band := (le_max_right _ _).trans hDb_big
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hU_spec := r15Tag_frame_U_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hW1 hGD htri_all hx (hDbx.symm ▸ hDb_frame)
  dsimp only at hU_spec; rw [hDbx, hθx] at hU_spec
  obtain ⟨_, hUU, hUU', hUn_pos, hUin_pos, hU_op, hUi_op, h2U_exp, hUi_exp, hη_le, _, hWQ_close⟩ := hU_spec
  -- Unpack `Q` peak & invoke `r15_Q_disk_and_column_lift`
  set dirQ := valleyQDir (SL.H x) x.2.2
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hQ_eq : sidePeakDate (SL.H x) x.2.2 dirQ = θ.tQ := by rw [← hθx]; rfl
  have hHQ_eq : SL.H x (sidePeakDate (SL.H x) x.2.2 dirQ) = (valleySmallerRise (SL.H x) x.2.2).toReal :=
    (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1 (lt_of_le_of_lt bot_le hx.1.2.1) hx.1.2.2.1).1
  have hcons_x := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have heQ_unit : normSq2 (x.2.1 θ.tQ) = 1 := by
    have hsq := congrArg (· ^ 2) (hcons_x.2 θ.tQ).2.2.2.2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hsecQ := signedPeakSector_spec heQ_unit
  have hsQ_eq : signedPeakSector (x.2.1 θ.tQ) = θ.s_Q := by rw [← hθx]; rfl
  rw [hsQ_eq] at hsecQ
  have hWQ_eq : matApp (transferMat (F.sec k_s).returnDeriv x.1 (sidePeakDate (SL.H x) x.2.2 dirQ) 0)
      ((Real.exp (-(valleySmallerRise (SL.H x) x.2.2).toReal) /
        det2 (x.2.1 (sidePeakDate (SL.H x) x.2.2 dirQ)) (unitSectorAxis θ.s_Q)) • unitSectorAxis θ.s_Q) =
      heightFrameVec SL x (valleyQDate (SL.H x) x.2.2) 0 := by
    have hhf := heightFrameVec_eq_signedPeakSector SL (J := θ.tQ) (i := 0) heQ_unit
    dsimp only at hhf; rw [hsQ_eq, ← hQ_eq, hHQ_eq] at hhf; exact hhf.symm
  have hqdisk := r15_Q_disk_and_column_lift hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all
    hx hdirQ hHQ_eq (norm2_unitSectorAxis θ.s_Q).le (by rw [hQ_eq]; exact hsecQ.2.1)
    ha₀_lo ha₀_hi hUn_pos hUin_pos hUU hUU' hU_op hUi_op (by rw [hDbx]; exact h2U_exp)
    (by rw [hDbx]; exact hUi_exp) (Real.exp_pos _).le hη_le (by dsimp only; rw [hWQ_eq]; exact hWQ_close) (hDbx.symm ▸ hDb_q)
  dsimp only at hqdisk; rw [hDbx, hQ_eq] at hqdisk
  obtain ⟨Φ_Q, DG_Q, hG0, hG_props, _, _, hgerm_rec⟩ := hqdisk
  set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
  set w_Q := r15QWVec SL θ x
  have hwQ_eq : (Real.exp (-b₀) / det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q)) • unitSectorAxis θ.s_Q = w_Q := by
    dsimp only [w_Q, r15QWVec]; rw [← hQ_eq, hHQ_eq]
  rw [hwQ_eq] at hG_props
  have hwQ_norm : norm2 w_Q ≤ 2 * Real.exp (-b₀) := by
    rw [← hwQ_eq]
    have hd_pos : 0 < det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) := lt_of_lt_of_le (by positivity) hsecQ.2.1
    rw [norm2_smul_eq', abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos, norm2_unitSectorAxis, mul_one, div_eq_mul_inv]
    have hd_inv : (det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q))⁻¹ ≤ 2 := by
      have h1 : (det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q))⁻¹ ≤ Real.sqrt 2 := by
        simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hsecQ.2.1
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      exact h1.trans h2
    nlinarith only [hd_inv, Real.exp_pos (-b₀)]
  set ζ_q : ℝ := Real.exp (-(1 / 2 : ℝ) * r15LD β D_band) + Real.exp (-(1 / 2000 : ℝ) * D_band)
  have hζq_le : ζ_q ≤ 1 / 4 := by
    have h16 : (16 : ℝ) ≤ Real.exp 16 := by have := Real.add_one_le_exp (16 : ℝ); linarith
    have he2 : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ 1 / 16 := by
      calc Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ Real.exp (-16 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hDb12])
        _ = (Real.exp 16)⁻¹ := Real.exp_neg 16
        _ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h16
    dsimp only [ζ_q]; linarith only [hη_le, he2]
  have hdt_pos : 0 < d_tile := r15TileScale_pos a₀ D_band
  -- Show `r15QArmU ... s = u + U⁻¹ (G_Q (s • w_Q))` for all `|s| ≤ 4 * d_tile`
  let G_Q : ℝ × ℝ → ℝ × ℝ := fun y => ((Φ_Q 0 ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ_Q 0 ((y.1 : ℂ), (y.2 : ℂ))).2.re)
  let F_arc : ℝ → ℝ × ℝ := fun s => matApp (r15TagUInv β D_band θ) (G_Q (s • w_Q))
  have hQArm_eq : ∀ s : ℝ, |s| ≤ 4 * d_tile → r15QArmU SD SL β D_band θ x s = u + F_arc s := fun s hs => by
    have hy_le : norm2 (s • w_Q) ≤ 50 * d_tile * Real.exp (-b₀) := by
      rw [norm2_smul_eq']
      calc |s| * norm2 w_Q ≤ (4 * d_tile) * (2 * Real.exp (-b₀)) := mul_le_mul hs hwQ_norm (norm2_nonneg' _) (by positivity)
        _ ≤ 50 * d_tile * Real.exp (-b₀) := by nlinarith [Real.exp_pos (-b₀)]
    have hrec := hgerm_rec (s • w_Q) hy_le
    dsimp only [r15QArmU, F_arc, G_Q, u]
    rw [qArmRealPass_eq_G_Q SD (fun i => (hcons_x.2 i).1) (by linarith only [hDb12]) hrec.1 hrec.2]
  -- Apply `qArm_uinv_vel_and_mvt` and IVT to find the unique root `s_* ∈ [-2 d_tile, 2 d_tile]`
  have hmvt_all := qArm_uinv_vel_and_mvt (G_Q := G_Q) (DG_Q := DG_Q) (U_inv := r15TagUInv β D_band θ)
    (w_Q := w_Q) hdt_pos (by dsimp only [ζ_q]; positivity) hζq_le hwQ_norm hG0
    (fun y hy => ⟨(hG_props y hy).1, (hG_props y hy).2.2.2.2⟩)
  change ContinuousOn F_arc (Icc (-4 * d_tile) (4 * d_tile)) ∧
    StrictMonoOn (fun s => (F_arc s).2) (Icc (-4 * d_tile) (4 * d_tile)) ∧
    (∀ s₁ s₂ : ℝ, |s₁| ≤ 4 * d_tile → |s₂| ≤ 4 * d_tile →
      |((F_arc s₂).2 - (F_arc s₁).2) - (s₂ - s₁)| ≤ ζ_q * |s₂ - s₁| ∧
      |(F_arc s₂).1 - (F_arc s₁).1| ≤ ζ_q * |s₂ - s₁|) at hmvt_all
  obtain ⟨hcont_F, hmono_F, hmvt_F⟩ := hmvt_all
  have hF0 : F_arc 0 = (0, 0) := by
    dsimp only [F_arc, G_Q]; rw [zero_smul, show (0 : ℝ × ℝ) = (0, 0) from rfl, hG0]; simp [matApp]
  set v_mid := r15TileMidV a₀ D_band T
  have hu2_in : |v_mid - u.2| ≤ (1 / 2 : ℝ) * d_tile := by
    have hfl1 := Int.floor_le (u.2 / d_tile); have hfl2 := Int.lt_floor_add_one (u.2 / d_tile)
    have h1 : (T.2 : ℝ) * d_tile ≤ u.2 := (le_div_iff₀ hdt_pos).mp hfl1
    have h2 : u.2 < ((T.2 : ℝ) + 1) * d_tile := (div_lt_iff₀ hdt_pos).mp hfl2
    dsimp only [v_mid, r15TileMidV]; rw [abs_le]; constructor <;> linarith
  have hV_lo : u.2 + (F_arc (-2 * d_tile)).2 ≤ v_mid := by
    have h1 := (hmvt_F 0 (-2 * d_tile) (by simp; linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)).1
    rw [hF0] at h1; dsimp only at h1; simp only [sub_zero] at h1
    rw [abs_of_nonpos (show -2 * d_tile ≤ 0 by linarith)] at h1
    have hhi := (abs_le.mp h1).2
    have hvu := (abs_le.mp hu2_in).1
    nlinarith only [hhi, hvu, hζq_le, hdt_pos]
  have hV_hi : v_mid ≤ u.2 + (F_arc (2 * d_tile)).2 := by
    have h1 := (hmvt_F 0 (2 * d_tile) (by simp; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)).1
    rw [hF0] at h1; dsimp only at h1; simp only [sub_zero] at h1
    rw [abs_of_nonneg (show 0 ≤ 2 * d_tile by linarith)] at h1
    have hlo := (abs_le.mp h1).1
    have hvu := (abs_le.mp hu2_in).2
    nlinarith only [hlo, hvu, hζq_le, hdt_pos]
  have hivt := intermediate_value_Icc (f := fun s : ℝ => u.2 + (F_arc s).2) (by linarith : -2 * d_tile ≤ 2 * d_tile)
    ((continuousOn_const.add (continuous_snd.comp_continuousOn hcont_F)).mono
      (Icc_subset_Icc (by linarith) (by linarith)))
  obtain ⟨s_star, hs_mem, hs_root⟩ := hivt ⟨hV_lo, hV_hi⟩
  -- Identify `s_mid = s_star` via `rat_iSup_eq_root`
  have hs_mid_eq : s_mid = s_star := by
    have heq_if : ∀ q : ℚ,
        (if (-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ (r15QArmU SD SL β D_band θ x (q : ℝ)).2 ≤ v_mid)
          then ENNReal.ofReal ((q : ℝ) + 4 * d_tile) else 0) =
        (if (-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ u.2 + (F_arc (q : ℝ)).2 ≤ v_mid)
          then ENNReal.ofReal ((q : ℝ) + 4 * d_tile) else 0) := fun q => by
      by_cases hq : -4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile
      · rw [hQArm_eq (q : ℝ) (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)]; rfl
      · have hno : ∀ P : Prop, ¬(-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ P) := fun _ h => hq ⟨h.1, h.2.1⟩
        simp only [hno, ↓reduceIte]
    have hsup_eq : (⨆ q : ℚ, if (-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ (r15QArmU SD SL β D_band θ x (q : ℝ)).2 ≤ v_mid)
          then ENNReal.ofReal ((q : ℝ) + 4 * d_tile) else 0) =
        (⨆ q : ℚ, if (-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ u.2 + (F_arc (q : ℝ)).2 ≤ v_mid)
          then ENNReal.ofReal ((q : ℝ) + 4 * d_tile) else 0) := iSup_congr heq_if
    have hsm : s_mid = (⨆ q : ℚ, if (-4 * d_tile ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * d_tile ∧ (r15QArmU SD SL β D_band θ x (q : ℝ)).2 ≤ v_mid)
          then ENNReal.ofReal ((q : ℝ) + 4 * d_tile) else 0).toReal - 4 * d_tile := rfl
    rw [hsm, hsup_eq]
    exact rat_iSup_eq_root (V := fun s => u.2 + (F_arc s).2) hdt_pos (by linarith [hs_mem.1]) (by linarith [hs_mem.2])
      (fun a ha b hb hlt => add_lt_add_of_le_of_lt le_rfl (hmono_F ha hb hlt)) hs_root
  have hs_abs : |s_mid| ≤ 2 * d_tile := by rw [hs_mid_eq]; exact abs_le.mpr ⟨by linarith [hs_mem.1], hs_mem.2⟩
  have hQ_mid_eq : r15QArmU SD SL β D_band θ x s_mid = (h_mid, v_mid) := by
    ext
    · rfl
    · rw [hQArm_eq s_mid (by linarith [hs_abs]), hs_mid_eq]; exact hs_root
  have hh_diff : |h_mid - u.1| ≤ (1 / 2 : ℝ) * d_tile := by
    have h1 := (hmvt_F 0 s_mid (by simp; linarith) (by linarith [hs_abs])).2
    rw [hF0] at h1; dsimp only at h1; simp only [sub_zero] at h1
    have hheq : h_mid - u.1 = (F_arc s_mid).1 := by
      dsimp only [h_mid, r15MidlineH]; rw [hQArm_eq s_mid (by linarith [hs_abs])]; simp
    rw [hheq]; nlinarith only [h1, hζq_le, hs_abs, hdt_pos, abs_nonneg s_mid]
  have hC_mem : r15ColLabelOf SD SL β a₀ D_band θ x ∈ r15ColTileCover a₀ D_band T := by
    have hu1_lo : (T.1 : ℝ) * d_tile ≤ u.1 := (le_div_iff₀ hdt_pos).mp (Int.floor_le (u.1 / d_tile))
    have hu1_hi : u.1 < ((T.1 : ℝ) + 1) * d_tile := (div_lt_iff₀ hdt_pos).mp (Int.lt_floor_add_one (u.1 / d_tile))
    have hh_bds := abs_le.mp hh_diff
    unfold r15ColTileCover r15ColLabelOf
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
  exact ⟨hs_abs, hQ_mid_eq, hh_diff, hC_mem⟩

/-! ## 4. Midline Orbit Identification (`0 → Q`) & Column Fiber Lift Theorem (`R15` L147–161) -/

/-- Identifies the `Q`-inputs `(x.1 Q + y, x'.1 Q + y')` when their `Φ_Q`/`Φ_Q'` paths agree at
time `0` (mod `ℤ` on phase) and share `sh_z`, in BOTH `Q ≥ 0` (forward) and `Q < 0` (backward) cases. -/
lemma r15_midline_orbit_match_at_Q {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {orb orb' : ℤ → Torus} {Q : ℤ} {D_band : ℝ} (hDb : 100000 ≤ D_band)
    (horb : ∀ i, orb i ∈ F.goodCarrier k_s ∧ orb (i + 1) = (F.sec k_s).returnMap (orb i))
    (horb' : ∀ i, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB' : ∀ i, orb' i ∉ B_torus)
    {Φ Φ' : ℤ → ℂ × ℂ → ℂ × ℂ} {y y' : ℝ × ℝ}
    (hQ : Φ Q ((y.1 : ℂ), (y.2 : ℂ)) = ((y.1 : ℂ), (y.2 : ℂ)))
    (hQ' : Φ' Q ((y'.1 : ℂ), (y'.2 : ℂ)) = ((y'.1 : ℂ), (y'.2 : ℂ)))
    (hrec : ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
      (Φ i ((y.1 : ℂ), (y.2 : ℂ))).1.im = 0 ∧ (Φ i ((y.1 : ℂ), (y.2 : ℂ))).2.im = 0 ∧
      cNorm (Φ i ((y.1 : ℂ), (y.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
      (F.sec k_s).stepBound (orb i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
      (i < max Q 0 → Φ (i + 1) ((y.1 : ℂ), (y.2 : ℂ)) = SD.germFwd (orb i) (Φ i ((y.1 : ℂ), (y.2 : ℂ)))))
    (hrec' : ∀ i : ℤ, min Q 0 ≤ i → i ≤ max Q 0 →
      (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))).1.im = 0 ∧ (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))).2.im = 0 ∧
      cNorm (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
      (F.sec k_s).stepBound (orb' i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
      (i < max Q 0 → Φ' (i + 1) ((y'.1 : ℂ), (y'.2 : ℂ)) = SD.germFwd (orb' i) (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ)))))
    (hsh0 : (F.sec k_s).sheet (orb' 0) = (F.sec k_s).sheet (orb 0))
    (hen0 : (F.sec k_s).energy (orb 0) + (Φ 0 ((y.1 : ℂ), (y.2 : ℂ))).2.re =
      (F.sec k_s).energy (orb' 0) + (Φ' 0 ((y'.1 : ℂ), (y'.2 : ℂ))).2.re)
    (hph0 : ∃ m : ℤ, F.phaseLift k_s (orb 0) + (Φ 0 ((y.1 : ℂ), (y.2 : ℂ))).1.re + (m : ℝ) =
      F.phaseLift k_s (orb' 0) + (Φ' 0 ((y'.1 : ℂ), (y'.2 : ℂ))).1.re) :
    (F.sec k_s).energy (orb' Q) - (F.sec k_s).energy (orb Q) = y.2 - y'.2 ∧
    ∃ m_Q : ℤ, F.phaseLift k_s (orb' Q) + (m_Q : ℝ) - F.phaseLift k_s (orb Q) = y.1 - y'.1 := by
  let P : ℤ → Prop := fun i =>
    (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (orb i) ∧
    (F.sec k_s).energy (orb i) + (Φ i ((y.1 : ℂ), (y.2 : ℂ))).2.re =
      (F.sec k_s).energy (orb' i) + (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))).2.re ∧
    ∃ m : ℤ, F.phaseLift k_s (orb i) + (Φ i ((y.1 : ℂ), (y.2 : ℂ))).1.re + (m : ℝ) =
      F.phaseLift k_s (orb' i) + (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))).1.re
  -- Helper: real lifted step evaluation `sectionLiftStep (sh (orb i)) (orb i + Φ i) = (orb (i+1) + Φ (i+1))` (mod `ℤ`)
  have hstep_lift : ∀ {o : ℤ → Torus} {Ψ : ℤ → ℂ × ℂ → ℂ × ℂ} {v : ℝ × ℝ} {i : ℤ},
      (∀ t, o t ∈ F.goodCarrier k_s ∧ o (t + 1) = (F.sec k_s).returnMap (o t)) →
      min Q 0 ≤ i → i < max Q 0 →
      (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.im = 0 → (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.im = 0 →
      cNorm (Ψ i ((v.1 : ℂ), (v.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) →
      (F.sec k_s).stepBound (o i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) →
      Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ)) = SD.germFwd (o i) (Ψ i ((v.1 : ℂ), (v.2 : ℂ))) →
      |h_mult k_s * ((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re)| < (3 / 2 : ℝ) * C ∧
      ((F.sectionLiftStep k_s ((F.sec k_s).sheet (o i))
        (((F.phaseLift k_s (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re : ℝ) : ℂ),
         (((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ))).2.re ≠ 0) ∧
      ∃ m_s : ℤ,
        F.sectionLiftStep k_s ((F.sec k_s).sheet (o i))
          (((F.phaseLift k_s (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re : ℝ) : ℂ),
           (((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ)) =
          (((F.phaseLift k_s (o (i + 1)) + (Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).1.re + (m_s : ℝ) : ℝ) : ℂ),
           (((F.sec k_s).energy (o (i + 1)) + (Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ)) := by
    intro o Ψ v i ho hi1 hilt him1 him2 hcN hsb hgf
    have hB2 := (SD.germ_spec (ho i).1).1
    have hlt_inv : cNorm (Ψ i ((v.1 : ℂ), (v.2 : ℂ))) < ((F.sec k_s).stepBound (o i))⁻¹ :=
      hcN.trans_lt ((Real.exp_lt_exp.mpr (show -(5 / 10000 : ℝ) * D_band < -(1 / 10000 : ℝ) * D_band by linarith only [hDb])).trans_le
        (by rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]; exact inv_anti₀ (by linarith only [hB2]) hsb))
    have hcEq : (((Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re : ℂ), ((Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℂ)) = Ψ i ((v.1 : ℂ), (v.2 : ℂ)) := by
      ext <;> simp [Complex.ext_iff, him1, him2]
    have hmemU : Ψ i ((v.1 : ℂ), (v.2 : ℂ)) ∈ cBall ((F.sec k_s).stepBound (o i))⁻¹ :=
      (mem_cBall_iff (inv_pos.mpr (by linarith only [hB2]))).mpr hlt_inv
    have hg_eq := (SD.germ_spec (ho i).1).2.2.2.1 _ hmemU
    obtain ⟨m_s, hm_s⟩ := (SD.good_germs (o i) (ho i).1).2.2.2.2.2.2.2.2.1
    rw [← (ho i).2] at hm_s
    have hre_next := (SD.germ_spec (ho i).1).2.2.2.2.2.2.2.1 (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re
      (by rwa [hcEq])
    rw [hcEq, ← hgf] at hre_next
    have hout_eq : F.sectionLiftStep k_s ((F.sec k_s).sheet (o i))
        (((F.phaseLift k_s (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re : ℝ) : ℂ),
         (((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ)) =
        (((F.phaseLift k_s (o (i + 1)) + (Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).1.re + (m_s : ℝ) : ℝ) : ℂ),
         (((F.sec k_s).energy (o (i + 1)) + (Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ)) := by
      have hc2 : (((F.phaseLift k_s (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re : ℝ) : ℂ),
          (((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ)) =
          ((F.phaseLift k_s (o i) : ℂ) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1,
           ((F.sec k_s).energy (o i) : ℂ) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2) := by
        ext <;> simp [Complex.ext_iff, him1, him2]
      rw [hc2]
      rw [← hgf, hm_s] at hg_eq
      ext
      · have h1 := congrArg (Complex.re ∘ Prod.fst) hg_eq; dsimp only [Function.comp_apply] at h1
        have h2 := congrArg (Complex.im ∘ Prod.fst) hg_eq; dsimp only [Function.comp_apply] at h2
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1 h2
        exact Complex.ext (by simp; linarith) (by simp; linarith [hre_next.1])
      · have h1 := congrArg (Complex.re ∘ Prod.snd) hg_eq; dsimp only [Function.comp_apply] at h1
        have h2 := congrArg (Complex.im ∘ Prod.snd) hg_eq; dsimp only [Function.comp_apply] at h2
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1 h2
        exact Complex.ext (by simp; linarith) (by simp; linarith [hre_next.2.1])
    have hcyl : |h_mult k_s * ((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re)| < (3 / 2 : ℝ) * C := by
      have he := (SD.emb_good (o i) (ho i).1).1
      have hdv : |(Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re| ≤ 1 / 2 := by
        have h1 : |(Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re| ≤ cNorm (Ψ i ((v.1 : ℂ), (v.2 : ℂ))) :=
          (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans (norm_le_cNorm _))
        have h2 : ((F.sec k_s).stepBound (o i))⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hB2
        linarith
      rw [abs_mul, abs_of_pos SD.hh_pos]
      have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt (abs_add_le _ _) (by linarith : |(F.sec k_s).energy (o i)| + |(Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re| < C / h_mult k_s + M₀ + 1)) SD.hh_pos
      rw [mul_add, mul_add, mul_div_cancel₀ _ SD.hh_pos.ne'] at hmul
      linarith [SD.hh_small_chart, SD.hC_pos, SD.hM₀_nn, SD.hh_pos]
    have hne0 : (F.sectionLiftStep k_s ((F.sec k_s).sheet (o i))
        (((F.phaseLift k_s (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).1.re : ℝ) : ℂ),
         (((F.sec k_s).energy (o i) + (Ψ i ((v.1 : ℂ), (v.2 : ℂ))).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      rw [hout_eq, Complex.ofReal_re]
      have hhalf := (SD.inv_stepBound_le_half_energy (ho i).1).2
      rw [← (ho i).2] at hhalf
      have hdv1 : |(Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).2.re| < ((F.sec k_s).stepBound (o i))⁻¹ := by
        have h1 : |(Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).2.re| ≤ cNorm (Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))) :=
          (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans (norm_le_cNorm _))
        have h2 : cNorm (Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))) ≤ 2 * (F.sec k_s).stepBound (o i) * cNorm (Ψ i ((v.1 : ℂ), (v.2 : ℂ))) := by
          rw [hgf]; exact ((SD.cNorm_germ_le (ho i).1).2 _ hmemU).1
        have h3 : 2 * (F.sec k_s).stepBound (o i) * cNorm (Ψ i ((v.1 : ℂ), (v.2 : ℂ))) < ((F.sec k_s).stepBound (o i))⁻¹ := by
          have h4 := hcN.trans (exp_neg5_le_inv_1024_stepBound4 hDb hB2 hsb)
          have h5 : 2 * (F.sec k_s).stepBound (o i) * (1024 * (F.sec k_s).stepBound (o i) ^ 4)⁻¹ < ((F.sec k_s).stepBound (o i))⁻¹ := by
            set B := (F.sec k_s).stepBound (o i); field_simp [show B ≠ 0 by linarith only [hB2]]
            have hB3 : 8 ≤ B ^ 3 := by nlinarith only [hB2, show 4 ≤ B ^ 2 by nlinarith only [hB2]]
            nlinarith only [hB2, hB3]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 (by positivity)) h5
        linarith
      have hBinv_pos : 0 < ((F.sec k_s).stepBound (o i))⁻¹ := inv_pos.mpr (by linarith only [hB2])
      intro h0
      have hge := abs_sub_abs_le_abs_sub ((F.sec k_s).energy (o (i + 1))) (-(Ψ (i + 1) ((v.1 : ℂ), (v.2 : ℂ))).2.re)
      rw [sub_neg_eq_add, h0, abs_zero, abs_neg] at hge; linarith only [hge, hhalf, hdv1, hBinv_pos]
    exact ⟨hcyl, hne0, m_s, hout_eq⟩
  -- Deduce `P Q` by forward (`Q ≥ 0`) or backward (`Q < 0`) induction from `P 0`
  have hPQ : P Q := by
    by_cases hQ0 : 0 ≤ Q
    · have hind : ∀ n : ℕ, (n : ℤ) ≤ Q → P (n : ℤ) := fun n => by
        induction n with
        | zero => intro _; exact ⟨hsh0, hen0, hph0⟩
        | succ r ih =>
          intro hr
          obtain ⟨hshr, henr, mr, hphr⟩ := ih (by omega)
          have hi1 : min Q 0 ≤ (r : ℤ) := by rw [min_eq_right hQ0]; omega
          have hilt : (r : ℤ) < max Q 0 := by rw [max_eq_left hQ0]; omega
          have hri := hrec (r : ℤ) hi1 hilt.le
          have hri' := hrec' (r : ℤ) hi1 hilt.le
          have hB2 := (SD.germ_spec (horb (r : ℤ)).1).1
          -- 1-step forward sheet match via `SD.good_germs` (`du^2 + dv^2 < B⁻¹^2`)
          have hduv : norm2 (F.phaseLift k_s (orb' (r : ℤ)) + ((-mr : ℤ) : ℝ) - F.phaseLift k_s (orb (r : ℤ)),
              (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (orb (r : ℤ))) ≤
              2 * Real.exp (-(5 / 10000 : ℝ) * D_band) := by
            have h1 : (F.phaseLift k_s (orb' (r : ℤ)) + ((-mr : ℤ) : ℝ) - F.phaseLift k_s (orb (r : ℤ)),
                (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (orb (r : ℤ))) =
                ((Φ (r : ℤ) ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ (r : ℤ) ((y.1 : ℂ), (y.2 : ℂ))).2.re) -
                ((Φ' (r : ℤ) ((y'.1 : ℂ), (y'.2 : ℂ))).1.re, (Φ' (r : ℤ) ((y'.1 : ℂ), (y'.2 : ℂ))).2.re) := by
              ext <;> [simp; simp] <;> [push_cast; skip] <;> linarith
            rw [h1, sub_eq_add_neg]
            refine (norm2_add_le' _ _).trans ?_; rw [norm2_neg']
            have ha : norm2 ((Φ (r : ℤ) ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ (r : ℤ) ((y.1 : ℂ), (y.2 : ℂ))).2.re) ≤
                Real.exp (-(5 / 10000 : ℝ) * D_band) := by
              have hle := hri.2.2.1; unfold cNorm cNormSq at hle; unfold norm2 normSq2
              rw [Complex.sq_norm, Complex.normSq_apply, hri.1, Complex.sq_norm, Complex.normSq_apply, hri.2.1] at hle
              simpa [sq] using hle
            have hb : norm2 ((Φ' (r : ℤ) ((y'.1 : ℂ), (y'.2 : ℂ))).1.re, (Φ' (r : ℤ) ((y'.1 : ℂ), (y'.2 : ℂ))).2.re) ≤
                Real.exp (-(5 / 10000 : ℝ) * D_band) := by
              have hle := hri'.2.2.1; unfold cNorm cNormSq at hle; unfold norm2 normSq2
              rw [Complex.sq_norm, Complex.normSq_apply, hri'.1, Complex.sq_norm, Complex.normSq_apply, hri'.2.1] at hle
              simpa [sq] using hle
            linarith
          have hsmall_r : norm2 (F.phaseLift k_s (orb' (r : ℤ)) + ((-mr : ℤ) : ℝ) - F.phaseLift k_s (orb (r : ℤ)),
              (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (orb (r : ℤ))) <
              ((F.sec k_s).stepBound (orb (r : ℤ)))⁻¹ := by
            have h2e : 2 * Real.exp (-(5 / 10000 : ℝ) * D_band) < Real.exp (-(1 / 10000 : ℝ) * D_band) := by
              have h4 : (2 : ℝ) < Real.exp ((4 / 10000 : ℝ) * D_band) := by
                have := Real.add_one_lt_exp (show (4 / 10000 : ℝ) * D_band ≠ 0 by linarith only [hDb])
                linarith only [this, hDb]
              calc 2 * Real.exp (-(5 / 10000 : ℝ) * D_band)
                  < Real.exp ((4 / 10000 : ℝ) * D_band) * Real.exp (-(5 / 10000 : ℝ) * D_band) :=
                    mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
                _ = Real.exp (-(1 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 1; ring
            exact hduv.trans_lt (h2e.trans_le (by
              rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]
              exact inv_anti₀ (by linarith only [hB2]) hri.2.2.2.1))
          -- Apply `real_branch_consistency_seg` on `[r, r + 1]` anchored at `r` to get `sheet (orb' (r+1)) = sheet (orb (r+1))`!
          let du_r := F.phaseLift k_s (orb' (r : ℤ)) + ((-mr : ℤ) : ℝ) - F.phaseLift k_s (orb (r : ℤ))
          let dv_r := (F.sec k_s).energy (orb' (r : ℤ)) - (F.sec k_s).energy (orb (r : ℤ))
          let Z1 : ℤ → ℂ × ℂ := fun t => if t = (r : ℤ) then ((du_r : ℂ), (dv_r : ℂ)) else SD.germFwd (orb (r : ℤ)) ((du_r : ℂ), (dv_r : ℂ))
          have hduv_cB : ((du_r : ℂ), (dv_r : ℂ)) ∈ cBall ((F.sec k_s).stepBound (orb (r : ℤ)))⁻¹ := by
            rw [mem_cBall_iff (inv_pos.mpr (by linarith only [hB2]))]
            rwa [show cNorm ((du_r : ℂ), (dv_r : ℂ)) = norm2 (du_r, dv_r) by unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]]
          have hbr1 := real_branch_consistency_seg SD hB0 hB_step hB_avoid (a := (r : ℤ)) (b_end := (r : ℤ) + 1) (s₀ := (r : ℤ))
            le_rfl (by omega) horb horb' (hnotB' (r : ℤ)) (Z := Z1)
            (fun t ht1 ht2 => by
              dsimp only [Z1]; split_ifs
              · simp
              · exact ⟨((SD.germ_spec (horb (r : ℤ)).1).2.2.2.2.2.2.2.1 du_r dv_r hduv_cB).1,
                  ((SD.germ_spec (horb (r : ℤ)).1).2.2.2.2.2.2.2.1 du_r dv_r hduv_cB).2.1⟩)
            (fun t ht1 ht2 => by
              dsimp only [Z1]; split_ifs with ht
              · subst ht; have hsq := pow_lt_pow_left₀ hsmall_r (norm2_nonneg' _) two_ne_zero
                rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at hsq
                unfold normSq2 at hsq; simpa only [du_r, dv_r, Complex.ofReal_re] using hsq
              · have ht1' : t = (r : ℤ) + 1 := by omega
                subst ht1'
                have hri1 := hrec ((r : ℤ) + 1) (by omega) (by omega)
                have hB2' := (SD.germ_spec (horb ((r : ℤ) + 1)).1).1
                have hc_le : cNorm (SD.germFwd (orb (r : ℤ)) ((du_r : ℂ), (dv_r : ℂ))) ≤
                    2 * Real.exp ((1 / 10000 : ℝ) * D_band) * (2 * Real.exp (-(5 / 10000 : ℝ) * D_band)) := by
                  have h1 := ((SD.cNorm_germ_le (horb (r : ℤ)).1).2 _ hduv_cB).1
                  have h2 : cNorm ((du_r : ℂ), (dv_r : ℂ)) = norm2 (du_r, dv_r) := by unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]
                  rw [h2] at h1
                  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hri.2.2.2.1 zero_le_two) hduv (norm2_nonneg' _) (by positivity))
                have hlt1 : cNorm (SD.germFwd (orb (r : ℤ)) ((du_r : ℂ), (dv_r : ℂ))) < ((F.sec k_s).stepBound (orb ((r : ℤ) + 1)))⁻¹ := by
                  have h4e : 4 * Real.exp (-(4 / 10000 : ℝ) * D_band) < Real.exp (-(1 / 10000 : ℝ) * D_band) := by
                    have h4 : (4 : ℝ) < Real.exp ((3 / 10000 : ℝ) * D_band) := by
                      have := Real.add_one_lt_exp (show (3 / 10000 : ℝ) * D_band ≠ 0 by linarith only [hDb])
                      linarith only [this, hDb]
                    calc 4 * Real.exp (-(4 / 10000 : ℝ) * D_band)
                        < Real.exp ((3 / 10000 : ℝ) * D_band) * Real.exp (-(4 / 10000 : ℝ) * D_band) :=
                          mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
                      _ = Real.exp (-(1 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 1; ring
                  have hrew : 2 * Real.exp ((1 / 10000 : ℝ) * D_band) * (2 * Real.exp (-(5 / 10000 : ℝ) * D_band)) =
                      4 * Real.exp (-(4 / 10000 : ℝ) * D_band) := by
                    calc _ = 4 * (Real.exp ((1 / 10000 : ℝ) * D_band) * Real.exp (-(5 / 10000 : ℝ) * D_band)) := by ring
                      _ = 4 * Real.exp (-(4 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 2; ring
                  rw [hrew] at hc_le
                  exact (hc_le.trans_lt h4e).trans_le (by
                    rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]
                    exact inv_anti₀ (by linarith only [hB2']) hri1.2.2.2.1)
                have hsq := pow_lt_pow_left₀ hlt1 (cNorm_nonneg _) two_ne_zero
                have him := (SD.germ_spec (horb (r : ℤ)).1).2.2.2.2.2.2.2.1 du_r dv_r hduv_cB
                rw [cNorm_sq] at hsq; unfold cNormSq at hsq
                rw [Complex.sq_norm, Complex.normSq_apply, him.1, Complex.sq_norm, Complex.normSq_apply, him.2.1] at hsq
                linarith only [hsq])
            (fun t ht1 ht2 => by
              have htr : t = (r : ℤ) := by omega
              subst htr; dsimp only [Z1]; simp only [show (r : ℤ) + 1 ≠ (r : ℤ) by omega, ↓reduceIte]
              exact (SD.germ_spec (horb (r : ℤ)).1).2.2.2.1 _ hduv_cB)
            ⟨hshr, by simp [Z1, dv_r], ⟨-mr, by simp [Z1, du_r]⟩⟩
          have hsh_next : (F.sec k_s).sheet (orb' ((r + 1 : ℕ) : ℤ)) = (F.sec k_s).sheet (orb ((r + 1 : ℕ) : ℤ)) := by
            have := (hbr1 ((r : ℤ) + 1) (by omega) le_rfl).1; simpa [Nat.cast_succ] using this
          -- Propagate midline equality forward by `SD.lift_per` + `hstep_lift`
          obtain ⟨hcyl1, hne1, ms1, hout1⟩ := hstep_lift horb hi1 hilt hri.1 hri.2.1 hri.2.2.1 hri.2.2.2.1 (hri.2.2.2.2 hilt)
          obtain ⟨hcyl2, hne2, ms2, hout2⟩ := hstep_lift horb' hi1 hilt hri'.1 hri'.2.1 hri'.2.2.1 hri'.2.2.2.1 (hri'.2.2.2.2 hilt)
          have hper := SD.sectionLiftStep_int_shift ((F.sec k_s).sheet (orb (r : ℤ))) hcyl1 mr hne1
            (by rw [hphr, henr, ← hshr]; exact hne2)
          rw [hout1] at hper
          rw [hphr, henr, ← hshr, hout2] at hper
          have h1 := congrArg (Complex.re ∘ Prod.fst) hper; have h2 := congrArg (Complex.re ∘ Prod.snd) hper
          simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.intCast_re] at h1 h2
          exact ⟨hsh_next, by simpa [Nat.cast_succ] using h2.symm,
            ⟨ms1 + mr - ms2, by simp only [Nat.cast_succ]; push_cast; linarith⟩⟩
      simpa [Int.toNat_of_nonneg hQ0] using hind Q.toNat (by omega)
    · push Not at hQ0
      have hind : ∀ n : ℕ, (n : ℤ) ≤ -Q → P (-(n : ℤ)) := fun n => by
        induction n with
        | zero => intro _; simpa using ⟨hsh0, hen0, hph0⟩
        | succ r ih =>
          intro hr
          obtain ⟨hshr, henr, mr, hphr⟩ := ih (by omega)
          set i : ℤ := -((r + 1 : ℕ) : ℤ)
          have hi_next : -(r : ℤ) = i + 1 := by omega
          rw [hi_next] at hshr henr hphr
          have hi1 : min Q 0 ≤ i := by rw [min_eq_left hQ0.le]; omega
          have hilt : i < max Q 0 := by rw [max_eq_right hQ0.le]; omega
          have hri := hrec i hi1 hilt.le
          have hri1 := hrec (i + 1) (by omega) (by omega)
          have hri' := hrec' i hi1 hilt.le
          have hri1' := hrec' (i + 1) (by omega) (by omega)
          have hB2 := (SD.germ_spec (horb i).1).1
          -- 1-step backward sheet match via `real_branch_consistency_seg` on `[i, i + 1]` anchored at `i + 1`!
          let dui := F.phaseLift k_s (orb' (i + 1)) + ((-mr : ℤ) : ℝ) - F.phaseLift k_s (orb (i + 1))
          let dvi := (F.sec k_s).energy (orb' (i + 1)) - (F.sec k_s).energy (orb (i + 1))
          have hdui_le : norm2 (dui, dvi) ≤ 2 * Real.exp (-(5 / 10000 : ℝ) * D_band) := by
            have h1 : (dui, dvi) =
                ((Φ (i + 1) ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ (i + 1) ((y.1 : ℂ), (y.2 : ℂ))).2.re) -
                ((Φ' (i + 1) ((y'.1 : ℂ), (y'.2 : ℂ))).1.re, (Φ' (i + 1) ((y'.1 : ℂ), (y'.2 : ℂ))).2.re) := by
              ext <;> [simp [dui]; simp [dvi]] <;> [push_cast; skip] <;> linarith
            rw [h1, sub_eq_add_neg]; refine (norm2_add_le' _ _).trans ?_; rw [norm2_neg']
            have ha : norm2 ((Φ (i + 1) ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ (i + 1) ((y.1 : ℂ), (y.2 : ℂ))).2.re) ≤
                Real.exp (-(5 / 10000 : ℝ) * D_band) := by
              have hle := hri1.2.2.1; unfold cNorm cNormSq at hle; unfold norm2 normSq2
              rw [Complex.sq_norm, Complex.normSq_apply, hri1.1, Complex.sq_norm, Complex.normSq_apply, hri1.2.1] at hle
              simpa [sq] using hle
            have hb : norm2 ((Φ' (i + 1) ((y'.1 : ℂ), (y'.2 : ℂ))).1.re, (Φ' (i + 1) ((y'.1 : ℂ), (y'.2 : ℂ))).2.re) ≤
                Real.exp (-(5 / 10000 : ℝ) * D_band) := by
              have hle := hri1'.2.2.1; unfold cNorm cNormSq at hle; unfold norm2 normSq2
              rw [Complex.sq_norm, Complex.normSq_apply, hri1'.1, Complex.sq_norm, Complex.normSq_apply, hri1'.2.1] at hle
              simpa [sq] using hle
            linarith
          have hdui_cN : cNorm ((dui : ℂ), (dvi : ℂ)) ≤ 2 * Real.exp (-(5 / 10000 : ℝ) * D_band) := by
            rwa [show cNorm ((dui : ℂ), (dvi : ℂ)) = norm2 (dui, dvi) by unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]]
          have hdui_r2 : ((dui : ℂ), (dvi : ℂ)) ∈ cBall (2 * ((F.sec k_s).stepBound (orb i)) ^ 2)⁻¹ := by
            rw [mem_cBall_iff (by positivity)]
            have h2e : 2 * Real.exp (-(5 / 10000 : ℝ) * D_band) < (2 * Real.exp ((2 / 10000 : ℝ) * D_band))⁻¹ := by
              have h4 : (4 : ℝ) < Real.exp ((3 / 10000 : ℝ) * D_band) := by
                have := Real.add_one_lt_exp (show (3 / 10000 : ℝ) * D_band ≠ 0 by linarith only [hDb])
                linarith only [this, hDb]
              rw [lt_inv_comm₀ (by positivity) (by positivity)]
              have hrew : (2 * Real.exp (-(5 / 10000 : ℝ) * D_band))⁻¹ = (1 / 2 : ℝ) * Real.exp ((5 / 10000 : ℝ) * D_band) := by
                rw [mul_inv, show -(5 / 10000 : ℝ) * D_band = -((5 / 10000 : ℝ) * D_band) by ring, Real.exp_neg, inv_inv, one_div]
              rw [hrew]
              calc 2 * Real.exp ((2 / 10000 : ℝ) * D_band)
                  = (1 / 2 : ℝ) * (4 * Real.exp ((2 / 10000 : ℝ) * D_band)) := by ring
                _ < (1 / 2 : ℝ) * (Real.exp ((3 / 10000 : ℝ) * D_band) * Real.exp ((2 / 10000 : ℝ) * D_band)) :=
                    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h4 (Real.exp_pos _)) (by norm_num)
                _ = (1 / 2 : ℝ) * Real.exp ((5 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 2; ring
            have hpow : 2 * ((F.sec k_s).stepBound (orb i)) ^ 2 ≤ 2 * Real.exp ((2 / 10000 : ℝ) * D_band) := by
              have h1 := pow_le_pow_left₀ (by linarith only [hB2]) hri.2.2.2.1 2
              rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * ((1 / 10000 : ℝ) * D_band) = (2 / 10000 : ℝ) * D_band by push_cast; ring] at h1
              linarith only [h1]
            exact hdui_cN.trans_lt (h2e.trans_le (inv_anti₀ (by positivity) hpow))
          have hdui_r : ((dui : ℂ), (dvi : ℂ)) ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ :=
            cBall_mono (by positivity) (inv_anti₀ (by linarith only [hB2]) (by nlinarith only [hB2])) hdui_r2
          let Z1 : ℤ → ℂ × ℂ := fun t => if t = i then SD.germInv (orb i) ((dui : ℂ), (dvi : ℂ)) else ((dui : ℂ), (dvi : ℂ))
          have hbr1 := real_branch_consistency_seg SD hB0 hB_step hB_avoid (a := i) (b_end := i + 1) (s₀ := i + 1)
            (by omega) le_rfl horb horb' (hnotB' (i + 1)) (Z := Z1)
            (fun t ht1 ht2 => by
              dsimp only [Z1]; split_ifs
              · exact ⟨((SD.germ_spec (horb i).1).2.2.2.2.2.2.2.1 dui dvi hdui_r).2.2.1,
                  ((SD.germ_spec (horb i).1).2.2.2.2.2.2.2.1 dui dvi hdui_r).2.2.2⟩
              · simp)
            (fun t ht1 ht2 => by
              dsimp only [Z1]; split_ifs with ht
              · subst ht
                have hinv_le : cNorm (SD.germInv (orb i) ((dui : ℂ), (dvi : ℂ))) < ((F.sec k_s).stepBound (orb i))⁻¹ := by
                  have h1 := ((SD.cNorm_germ_le (horb i).1).2 _ hdui_r).2
                  have h2 : 2 * (F.sec k_s).stepBound (orb i) * cNorm ((dui : ℂ), (dvi : ℂ)) ≤
                      4 * Real.exp (-(4 / 10000 : ℝ) * D_band) := by
                    calc 2 * (F.sec k_s).stepBound (orb i) * cNorm ((dui : ℂ), (dvi : ℂ))
                        ≤ 2 * Real.exp ((1 / 10000 : ℝ) * D_band) * (2 * Real.exp (-(5 / 10000 : ℝ) * D_band)) :=
                          mul_le_mul (mul_le_mul_of_nonneg_left hri.2.2.2.1 zero_le_two) hdui_cN (cNorm_nonneg _) (by positivity)
                      _ = 4 * Real.exp (-(4 / 10000 : ℝ) * D_band) := by
                          calc _ = 4 * (Real.exp ((1 / 10000 : ℝ) * D_band) * Real.exp (-(5 / 10000 : ℝ) * D_band)) := by ring
                            _ = 4 * Real.exp (-(4 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 2; ring
                  have h4e : 4 * Real.exp (-(4 / 10000 : ℝ) * D_band) < Real.exp (-(1 / 10000 : ℝ) * D_band) := by
                    have h4 : (4 : ℝ) < Real.exp ((3 / 10000 : ℝ) * D_band) := by
                      have := Real.add_one_lt_exp (show (3 / 10000 : ℝ) * D_band ≠ 0 by linarith only [hDb])
                      linarith only [this, hDb]
                    calc 4 * Real.exp (-(4 / 10000 : ℝ) * D_band)
                        < Real.exp ((3 / 10000 : ℝ) * D_band) * Real.exp (-(4 / 10000 : ℝ) * D_band) :=
                          mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
                      _ = Real.exp (-(1 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 1; ring
                  exact (h1.trans h2).trans_lt (h4e.trans_le (by
                    rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]
                    exact inv_anti₀ (by linarith only [hB2]) hri.2.2.2.1))
                have hsq := pow_lt_pow_left₀ hinv_le (cNorm_nonneg _) two_ne_zero
                have him := (SD.germ_spec (horb i).1).2.2.2.2.2.2.2.1 dui dvi hdui_r
                rw [cNorm_sq] at hsq; unfold cNormSq at hsq
                rw [Complex.sq_norm, Complex.normSq_apply, him.2.2.1, Complex.sq_norm, Complex.normSq_apply, him.2.2.2] at hsq
                linarith only [hsq]
              · have ht1' : t = i + 1 := by omega
                subst ht1'
                have hB2' := (SD.germ_spec (horb (i + 1)).1).1
                have h2e : 2 * Real.exp (-(5 / 10000 : ℝ) * D_band) < Real.exp (-(1 / 10000 : ℝ) * D_band) := by
                  have h4 : (2 : ℝ) < Real.exp ((4 / 10000 : ℝ) * D_band) := by
                    have := Real.add_one_lt_exp (show (4 / 10000 : ℝ) * D_band ≠ 0 by linarith only [hDb])
                    linarith only [this, hDb]
                  calc 2 * Real.exp (-(5 / 10000 : ℝ) * D_band)
                      < Real.exp ((4 / 10000 : ℝ) * D_band) * Real.exp (-(5 / 10000 : ℝ) * D_band) :=
                        mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
                    _ = Real.exp (-(1 / 10000 : ℝ) * D_band) := by rw [← Real.exp_add]; congr 1; ring
                have hlt1 : norm2 (dui, dvi) < ((F.sec k_s).stepBound (orb (i + 1)))⁻¹ :=
                  hdui_le.trans_lt (h2e.trans_le (by
                    rw [show -(1 / 10000 : ℝ) * D_band = -((1 / 10000 : ℝ) * D_band) by ring, Real.exp_neg]
                    exact inv_anti₀ (by linarith only [hB2']) hri1.2.2.2.1))
                have hsq := pow_lt_pow_left₀ hlt1 (norm2_nonneg' _) two_ne_zero
                rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)] at hsq
                unfold normSq2 at hsq; simpa using hsq)
            (fun t ht1 ht2 => by
              have hti : t = i := by omega
              subst hti; dsimp only [Z1]; simp only [show i + 1 ≠ i by omega, ↓reduceIte]
              have hgf := (SD.germ_spec (horb i).1).2.2.2.1 _ ((SD.germ_spec (horb i).1).2.2.2.2.2.2.1 _ hdui_r2).2.2.1
              have hfi := ((SD.germ_spec (horb i).1).2.2.2.2.2.2.1 _ hdui_r2).2.2.2
              rw [← hgf, hfi])
            ⟨hshr, by simp [Z1, show i + 1 ≠ i by omega, dvi], ⟨-mr, by simp [Z1, show i + 1 ≠ i by omega, dui]⟩⟩
          have hsh_i : (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (orb i) := (hbr1 i le_rfl (by omega)).1
          -- Apply `SD.lift_inj` at `i`!
          obtain ⟨hcyl1, hne1, ms1, hout1⟩ := hstep_lift horb hi1 hilt hri.1 hri.2.1 hri.2.2.1 hri.2.2.2.1 (hri.2.2.2.2 hilt)
          obtain ⟨hcyl2, hne2, ms2, hout2⟩ := hstep_lift horb' hi1 hilt hri'.1 hri'.2.1 hri'.2.2.1 hri'.2.2.2.1 (hri'.2.2.2.2 hilt)
          have hinj := SD.lift_inj ((F.sec k_s).sheet (orb i)) ((F.sec k_s).sheet (orb' i))
            (F.phaseLift k_s (orb i) + (Φ i ((y.1 : ℂ), (y.2 : ℂ))).1.re)
            ((F.sec k_s).energy (orb i) + (Φ i ((y.1 : ℂ), (y.2 : ℂ))).2.re)
            (F.phaseLift k_s (orb' i) + (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))).1.re)
            ((F.sec k_s).energy (orb' i) + (Φ' i ((y'.1 : ℂ), (y'.2 : ℂ))).2.re)
            hcyl1 hcyl2 hne1 hne2
            (by rw [hout1, hout2, hsh_i, Complex.ofReal_re, Complex.ofReal_re, henr])
            (by rw [hout1, hout2, Complex.ofReal_re, Complex.ofReal_re]; exact henr)
            ⟨ms2 - ms1 + mr, by rw [hout1, hout2, Complex.ofReal_re, Complex.ofReal_re]; push_cast; linarith⟩
          exact ⟨hsh_i, hinj.2.1, hinj.2.2⟩
      have h0 := hind (-Q).toNat (by omega)
      rwa [show -((-Q).toNat : ℤ) = Q by omega] at h0
  obtain ⟨_, henQ, mQ, hphQ⟩ := hPQ
  rw [hQ, hQ'] at henQ hphQ
  simp only [Complex.ofReal_re] at henQ hphQ
  exact ⟨by linarith, ⟨-mQ, by push_cast; linarith⟩⟩


end

end SmallParameterStandardMap.TwoPeak.R18
