module

public import SmallParameterStandardMap.Rigidity.R11.Step2b1_ProjNormAndDateLift

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2b2a): Compensated Product Factorization & Finite Equivalent Invariant Measure

Constructs `CompensatedMatchLaw γ L₁ L₂ F` from any `F : FixedLabelMatchLaw γ L₁ L₂`:
1. Lifts `F.μ` to all source dates via `dateLift L₁`, compensates the target crossing by
   the normalized source log-speed (`compMap`), and applies `exists_prod_volume_of_rat_add_inv`
   to factor the lifted compensated measure as `dσ(z, o, W) du` with
   `σ.fst = (orientedArea L₁.schedule).withDensity φ`.
2. Proves `σ.map (compDateStep γ L₁) = σ`, `φ q < ⊤` a.e., and `φ ∘ orientedBaseMap =ᵐ φ`.
3. Builds the finite equivalent `compDateStep`-invariant measure
   `σ_fin := σ.withDensity (fun x => (1 + φ x.1)⁻¹)` (`IsFiniteMeasure σ_fin`, `σ_fin ≠ 0`,
   `σ_fin ≪ σ`, `σ ≪ σ_fin`) and proves full-measure support on `σ_fin`.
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

/-! ### 1. Compensated maps and measurability -/

/-- Compensation map `((z, o, u_sel), c₂) ↦ ((z, o, u_norm), codeToFund (codeHeightShift (-u_norm) c₂))`. -/
def compMap (γ : ℝ) (L₁ : RigidityLabel γ)
    (x : CrossingCoord L₁.schedule × CrossingCode) :
    CrossingCoord L₁.schedule × CrossingCode :=
  let u := x.1.2 - logNormStableVel L₁.scale L₁.schedule x.1.1
  ((x.1.1, u), codeToFund γ (codeHeightShift (-u) x.2))

/-- Compensated one-step date shift `(q, W) ↦ (orientedBaseMap q, codeToFund (codeHeightShift (logC1 q) W))`. -/
def compDateStep (γ : ℝ) (L₁ : RigidityLabel γ)
    (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  (orientedBaseMap L₁.scale L₁.schedule x.1,
    codeToFund γ (codeHeightShift (logC1 L₁.scale L₁.schedule x.1) x.2))

lemma measurable_codeHeightShift_uncurry :
    Measurable (fun p : ℝ × CrossingCode => codeHeightShift p.1 p.2) := by
  have hb : Measurable (fun p : ℝ × CrossingCode => p.2.1) := measurable_fst.comp measurable_snd
  have hA : Measurable (fun p : ℝ × CrossingCode => p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ha : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hk : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hz : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hE : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hY : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have he_neg : Measurable (fun p : ℝ × CrossingCode => Real.exp (-p.1)) :=
    Real.continuous_exp.measurable.comp measurable_fst.neg
  have he_pos : Measurable (fun p : ℝ × CrossingCode => Real.exp p.1) :=
    Real.continuous_exp.measurable.comp measurable_fst
  have hE' : Measurable (fun p : ℝ × CrossingCode => Real.exp (-p.1) • p.2.2.2.2.2.2.1) :=
    (he_neg.mul hE.fst).prodMk (he_neg.mul hE.snd)
  have hY' : Measurable (fun p : ℝ × CrossingCode => Real.exp p.1 • p.2.2.2.2.2.2.2) :=
    (he_pos.mul hY.fst).prodMk (he_pos.mul hY.snd)
  exact hb.prodMk (hA.prodMk (ha.prodMk (hk.prodMk (hz.prodMk (hE'.prodMk hY')))))

lemma measurable_compMap (γ : ℝ) (L₁ : RigidityLabel γ) : Measurable (compMap γ L₁) := by
  have hu : Measurable (fun x : CrossingCoord L₁.schedule × CrossingCode =>
      x.1.2 - logNormStableVel L₁.scale L₁.schedule x.1.1) :=
    (measurable_snd.comp measurable_fst).sub
      ((measurable_logNormStableVel L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst))
  exact ((measurable_fst.comp measurable_fst).prodMk hu).prodMk
    ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (hu.neg.prodMk measurable_snd)))

lemma measurable_compDateStep (γ : ℝ) (L₁ : RigidityLabel γ) : Measurable (compDateStep γ L₁) := by
  have hlc : Measurable (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
      logC1 L₁.scale L₁.schedule x.1) :=
    (measurable_logC1 L₁.scale L₁.schedule).comp measurable_fst
  exact ((measurable_orientedBaseMap L₁.scale L₁.schedule).comp measurable_fst).prodMk
    ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (hlc.prodMk measurable_snd)))

/-! ### 2. Structure `CompensatedMatchLaw` -/

/-- Compensated finite-measure system derived from `FixedLabelMatchLaw γ L₁ L₂`:
encapsulates the factored σ-finite measure `σ`, base density `φ`, finite equivalent
`compDateStep`-invariant measure `σ_fin`, product relation with `dateLift`, and support. -/
structure CompensatedMatchLaw (γ : ℝ) (L₁ L₂ : RigidityLabel γ) (F : FixedLabelMatchLaw γ L₁ L₂) where
  σ : Measure (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)
  φ : ((Fin L₁.schedule.period × RadianTorus) × Bool) → ℝ≥0∞
  σ_fin : Measure (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)
  φ_meas : Measurable φ
  φ_lt_top : ∀ᵐ q ∂(orientedArea L₁.schedule), φ q < ⊤
  φ_inv : ∀ᵐ q ∂(orientedArea L₁.schedule), φ (orientedBaseMap L₁.scale L₁.schedule q) = φ q
  σ_sf : SigmaFinite σ
  σ_fst : σ.fst = (orientedArea L₁.schedule).withDensity φ
  product_eq :
    (dateLift L₁ (F.μ.map (Prod.map (codeToCoord L₁) id))).map (compMap γ L₁) =
      (σ.prod (volume : Measure ℝ)).map (fun x => ((x.1.1, x.2), x.1.2))
  σ_inv : σ.map (compDateStep γ L₁) = σ
  σ_fin_def : σ_fin = σ.withDensity (fun x => (1 + φ x.1)⁻¹)
  σ_fin_finite : IsFiniteMeasure σ_fin
  σ_fin_ne_zero : σ_fin ≠ 0
  σ_fin_ac : σ_fin ≪ σ
  σ_ac_fin : σ ≪ σ_fin
  σ_fin_inv : σ_fin.map (compDateStep γ L₁) = σ_fin
  supp_ae : ∀ᵐ x ∂σ_fin,
    x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
    labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ

/-! ### 3. Shared helper lemmas -/

lemma mem_fundDomCoord_of_mem_fundDomCode {γ : ℝ} (L : RigidityLabel γ)
    {p : CrossingCoord L.schedule} (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule)
    (hfd : coordToCode L p ∈ fundDomCode γ) : p ∈ fundDomCoord L := by
  refine ⟨hreg, hfd.1, fun k => ?_⟩
  have hk := hfd.2 k
  have hiter : (codeShiftFwd γ)^[k + 1] (coordToCode L p) =
      coordToCode L (dateShiftCoord L.scale L.schedule ((k + 1 : ℕ) : ℤ) p) :=
    codeShift_coordToCode L hreg ((k + 1 : ℕ) : ℤ)
  rw [hiter] at hk
  have hE := coordE_dateShiftCoord_nat L.multiplier_ne_zero hreg (k + 1)
  dsimp only [coordToCode] at hk
  rwa [hE] at hk

lemma crossing_of_isRegCode_label_2b {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) :
    ∃ (X : LabeledCrossing γ) (χ : ℝ),
      X.label = L ∧ X.encode = c ∧
      IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ := by
  obtain ⟨_, _, henc, χ, hreg⟩ := regular_of_isRegCode_label hlbl hr
  have hb : c.1 = L.schedule.isAlternating := congrArg Prod.fst hlbl
  have hA : c.2.1 = L.scale := congrArg (fun x => x.2.1) hlbl
  have ha : c.2.2.1 = L.multiplier := congrArg (fun x => x.2.2) hlbl
  have hfields : c.2.2.2.1 < L.schedule.period ∧ L.multiplier * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 := by
    unfold IsRegCode at hr
    rcases L.valid_schedule with hs | hs
    · have hb' : c.1 = false := by rw [hb, hs]; rfl
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hr
      rcases hr with ⟨_, _, hbr, hi, _, _⟩
      exact ⟨by simpa [hs] using hi, by rwa [← ha]⟩
    · have hb' : c.1 = true := by rw [hb, hs]; rfl
      simp only [hb', ↓reduceIte] at hr
      rcases hr with ⟨_, _, hbr, hi, _, _⟩
      exact ⟨by simpa [hs] using hi, by rwa [← ha]⟩
  let i₀ : Fin L.schedule.period := ⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩
  let X : LabeledCrossing γ :=
    { label := L, point := (i₀, c.2.2.2.2.1), E := c.2.2.2.2.2.1, Y := c.2.2.2.2.2.2,
      bracket_one := hfields.2 }
  have hX_enc : X.encode = c := by
    have hEq : (L.schedule.isAlternating, L.scale, L.multiplier,
        c.2.2.2.1 % L.schedule.period, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2) = c := by
      rcases c with ⟨b1, A1, a1, k1, z1, E1, Y1⟩
      dsimp only at hb hA ha hfields
      rw [Nat.mod_eq_of_lt hfields.1, hb, hA, ha]
    exact hEq
  have hE_eq : coordE L.scale L.schedule L.multiplier (codeToCoord L c) = X.E := by
    unfold coordToCode at henc
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).1
  have hY_eq : coordY L.scale L.schedule (codeToCoord L c) = X.Y := by
    unfold coordToCode at henc
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).2
  refine ⟨X, χ, rfl, hX_enc, ?_⟩
  change IsScheduleRegular L.scale L.schedule (i₀, c.2.2.2.2.1) X.E X.Y χ
  rw [← hE_eq, ← hY_eq]; exact hreg

lemma isScheduleRegular_heightShift {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r : ℝ) :
    IsScheduleRegular (X.heightShift r).label.scale (X.heightShift r).label.schedule
      (X.heightShift r).point (X.heightShift r).E (X.heightShift r).Y χ := by
  have hlog : ∀ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (c : ℝ) (rate : ℝ),
      c ≠ 0 → (∀ n, matApp (M n) v ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) v)) / (n : ℝ)) atTop (𝓝 rate) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) atTop (𝓝 rate) := by
    intro M v c rate hc hne ht
    have hfun : (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) =
        fun n : ℕ => Real.log |c| / (n : ℝ) + Real.log (norm2 (matApp (M n) v)) / (n : ℝ) := by
      funext n
      rw [matApp_smul, norm2_smul, Real.log_mul (abs_pos.mpr hc).ne' (norm2_pos_of_ne_zero (hne n)).ne', add_div]
    rw [hfun]
    simpa [zero_add] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add ht
  have hdet_mat_ne : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), M.det = 1 → v ≠ 0 → matApp M v ≠ 0 := by
    intro M v hM hv h0
    have h1 := det2_matApp M v (1, 0); have h2 := det2_matApp M v (0, 1)
    rw [hM, one_mul, h0] at h1 h2
    have hz1 : det2 (0 : ℝ × ℝ) (matApp M (1, 0)) = 0 := by unfold det2; simp
    have hz2 : det2 (0 : ℝ × ℝ) (matApp M (0, 1)) = 0 := by unfold det2; simp
    rw [hz1] at h1; rw [hz2] at h2
    simp only [det2, mul_zero, mul_one, zero_sub, sub_zero] at h1 h2
    exact hv (Prod.ext (by change v.1 = 0; linarith) (by change v.2 = 0; linarith))
  have hE_ne : X.E ≠ 0 := fun h0 => by have := hreg.2.1; rw [h0] at this; simp [det2] at this
  have hY_ne : X.Y ≠ 0 := fun h0 => by have := hreg.2.1; rw [h0] at this; simp [det2] at this
  have hfwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
      (scheduleDerivMat X.label.scale X.label.schedule) X.point n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih => simp [cocycleProdGen, Matrix.det_mul, ih, scheduleDerivMat_det]
  have hbwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
      (scheduleInvDerivMat X.label.scale X.label.schedule) X.point n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih =>
      simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one]
      unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
  refine ⟨hreg.1, ?_,
    hlog _ X.E (Real.exp (-r)) χ (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.E (hfwd_det n) hE_ne) hreg.2.2.1,
    hlog _ X.Y (Real.exp r) (-χ) (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.Y (hfwd_det n) hY_ne) hreg.2.2.2.1,
    hlog _ X.E (Real.exp (-r)) (-χ) (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.E (hbwd_det n) hE_ne) hreg.2.2.2.2.1,
    hlog _ X.Y (Real.exp r) χ (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.Y (hbwd_det n) hY_ne) hreg.2.2.2.2.2⟩
  have hdet : det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) = Real.exp (-r) * Real.exp r * det2 X.E X.Y := by
    unfold det2; simp; ring
  change det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) ≠ 0
  rw [hdet]; exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) hreg.2.1

lemma codeToFund_heightShift_comp_2b {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (r₁ r₂ : ℝ) :
    codeToFund γ (codeHeightShift r₁ (codeToFund γ (codeHeightShift r₂ c))) =
      codeToFund γ (codeHeightShift (r₁ + r₂) c) := by
  obtain ⟨X, χ, _, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  rw [← hX_enc, codeHeightShift_encode, codeToFund_heightShift_codeToFund r₁ (isScheduleRegular_heightShift hreg r₂)]
  have hadd : (X.heightShift r₂).heightShift r₁ = X.heightShift (r₁ + r₂) := by
    cases X; unfold LabeledCrossing.heightShift; congr 1
    · rw [smul_smul, ← Real.exp_add]; congr 2; ring
    · rw [smul_smul, ← Real.exp_add]
  rw [hadd, codeHeightShift_encode]

lemma labelCodeOf_codeToFund_heightShift_2b {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (r : ℝ) :
    labelCodeOf (codeToFund γ (codeHeightShift r c)) = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
    IsRegCode γ (codeToFund γ (codeHeightShift r c)) ∧
    codeToFund γ (codeHeightShift r c) ∈ fundDomCode γ := by
  obtain ⟨X, χ, hXL, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  let Y := X.heightShift r
  have hr_h : IsScheduleRegular Y.label.scale Y.label.schedule Y.point Y.E Y.Y χ :=
    isScheduleRegular_heightShift hreg r
  obtain ⟨n, hn⟩ := exists_shiftDate_eq_codeToFund Y hr_h
  have heq : codeToFund γ (codeHeightShift r c) = (Y.shiftDate n).encode := by
    rw [← hX_enc, codeHeightShift_encode, hn]
  have hZ_reg := isScheduleRegular_shiftDate hr_h n
  have hZ_lbl : labelCodeOf (Y.shiftDate n).encode =
      (L.schedule.isAlternating, L.scale, L.multiplier) := by
    rw [labelCodeOf_shiftDate]
    simp [Y, LabeledCrossing.heightShift, LabeledCrossing.encode, labelCodeOf, hXL]
  have hfd : codeToFund γ (codeHeightShift r c) ∈ fundDomCode γ := by
    rw [← hX_enc, codeHeightShift_encode]
    have hYE := coordY_coordE_of_crossingToCoord Y hr_h
    have hcode : Y.encode = coordToCode Y.label (crossingToCoord Y) := by
      change (Y.label.schedule.isAlternating, Y.label.scale, Y.label.multiplier,
        Y.point.1.val, Y.point.2, Y.E, Y.Y) =
        (Y.label.schedule.isAlternating, Y.label.scale, Y.label.multiplier,
          Y.point.1.val, Y.point.2,
          coordE Y.label.scale Y.label.schedule Y.label.multiplier (crossingToCoord Y),
          coordY Y.label.scale Y.label.schedule (crossingToCoord Y))
      rw [hYE.1, hYE.2]
    have hreg_Y : (crossingToCoord Y).1.1 ∈ scheduleRegSet Y.label.scale Y.label.schedule := ⟨_, _, _, hr_h⟩
    rw [hcode, codeToFund_coordToCode Y.label hreg_Y]
    have hmem := toFundDom_mem_fundDomCoord Y.label hreg_Y
    refine ⟨hmem.2.1, fun k => ?_⟩
    have hiter : (codeShiftFwd γ)^[k + 1] (coordToCode Y.label (toFundDom Y.label (crossingToCoord Y))) =
        coordToCode Y.label
          (dateShiftCoord Y.label.scale Y.label.schedule ((k + 1 : ℕ) : ℤ) (toFundDom Y.label (crossingToCoord Y))) :=
      codeShift_coordToCode Y.label hmem.1 ((k + 1 : ℕ) : ℤ)
    rw [hiter]
    have hE := coordE_dateShiftCoord_nat Y.label.multiplier_ne_zero hmem.1 (k + 1)
    dsimp only [coordToCode]
    rw [hE]; exact hmem.2.2 k
  exact ⟨by rw [heq]; exact hZ_lbl, by rw [heq]; exact isRegCode_of_regular _ hZ_reg, hfd⟩

lemma ae_of_product_eq_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ : Measure (α × β)} [SigmaFinite σ] {ν : Measure ((α × ℝ) × β)}
    (hν_eq : ν = (σ.prod (volume : Measure ℝ)).map (fun x : (α × β) × ℝ => ((x.1.1, x.2), x.1.2)))
    {P : α × β → Prop} (hP : ∀ᵐ y ∂ν, P (y.1.1, y.2)) : ∀ᵐ x ∂σ, P x := by
  let perm : (α × β) × ℝ → (α × ℝ) × β := fun x => ((x.1.1, x.2), x.1.2)
  have hperm_m : Measurable perm :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  obtain ⟨N, hSN, hN_m, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hprod0 : (σ.prod (volume : Measure ℝ)) (perm ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hperm_m hN_m, ← hν_eq]; exact hN0
  rw [Measure.prod_apply (hperm_m hN_m)] at hprod0
  have hfib0 : ∀ᵐ x ∂σ, (volume : Measure ℝ) (Prod.mk x ⁻¹' (perm ⁻¹' N)) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hperm_m hN_m))).mp hprod0
  filter_upwards [hfib0] with x hx
  have hne : (Prod.mk x ⁻¹' (perm ⁻¹' N)) ≠ univ := fun hu => by rw [hu] at hx; simp at hx
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u ∉ Prod.mk x ⁻¹' (perm ⁻¹' N) := by
    by_contra hall; push Not at hall
    exact hne (eq_univ_iff_forall.mpr hall)
  by_contra hnot
  exact hu (hSN hnot)

lemma measurePreserving_shiftLogNorm (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (fun p : CrossingCoord d => (p.1, p.2 - logNormStableVel A d p.1))
      (crossingRef d) (crossingRef d) := by
  have hm : Measurable (fun p : CrossingCoord d => (p.1, p.2 - logNormStableVel A d p.1)) :=
    measurable_fst.prodMk (measurable_snd.sub ((measurable_logNormStableVel A d).comp measurable_fst))
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  unfold crossingRef
  rw [Measure.prod_apply (hm hS), Measure.prod_apply hS]
  congr 1; funext q
  have hpre : Prod.mk q ⁻¹' ((fun p : CrossingCoord d => (p.1, p.2 - logNormStableVel A d p.1)) ⁻¹' S) =
      (fun u => u + (-logNormStableVel A d q)) ⁻¹' (Prod.mk q ⁻¹' S) := by
    ext u; simp [sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right]

lemma sigmaFinite_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {f : α → β} {g : β → α}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ x, g (f x) = x) :
    SigmaFinite (μ.map f) :=
  ⟨⟨{
    set := fun n => g ⁻¹' spanningSets μ n
    set_mem := fun _ => trivial
    finite := fun n => by
      rw [Measure.map_apply hf (hg (measurableSet_spanningSets μ n))]
      have hpre : f ⁻¹' (g ⁻¹' spanningSets μ n) = spanningSets μ n := by ext x; simp [hfg]
      rw [hpre]; exact measure_spanningSets_lt_top μ n
    spanning := by
      ext y; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      have h : g y ∈ ⋃ n, spanningSets μ n := by rw [iUnion_spanningSets]; trivial
      exact mem_iUnion.mp h
  }⟩⟩

/-! ### 4. Construction of `CompensatedMatchLaw` from `FixedLabelMatchLaw` -/

/-- Construct the compensated product law and finite equivalent `compDateStep`-invariant measure
from any `FixedLabelMatchLaw γ L₁ L₂`. -/
def FixedLabelMatchLaw.toCompensatedLaw {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    (F : FixedLabelMatchLaw γ L₁ L₂) : CompensatedMatchLaw γ L₁ L₂ F := by
  have hprob : IsProbabilityMeasure F.μ := F.isProb
  let ρ : Measure (CrossingCoord L₁.schedule × CrossingCode) :=
    F.μ.map (Prod.map (codeToCoord L₁) id)
  have hmap_m : Measurable (Prod.map (codeToCoord L₁) (id : CrossingCode → CrossingCode)) :=
    (measurable_codeToCoord L₁).prodMap measurable_id
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hmap_m MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hsupp_F : ∀ᵐ p ∂F.μ,
      labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
      p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ := ae_iff.mpr F.supp
  have hρ_supp : ρ ((fundDomCoord L₁ ×ˢ univ)ᶜ) = 0 := by
    rw [Measure.map_apply hmap_m ((measurableSet_fundDomCoord L₁).prod MeasurableSet.univ).compl]
    have hsub : Prod.map (codeToCoord L₁) id ⁻¹' (fundDomCoord L₁ ×ˢ univ)ᶜ ⊆
        { p : CrossingCode × CrossingCode |
          labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
          labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
          IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
          p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }ᶜ := fun p hp hgood => by
      obtain ⟨_, _, henc, χ, hreg⟩ := regular_of_isRegCode_label hgood.1 hgood.2.2.1
      have hfd := mem_fundDomCoord_of_mem_fundDomCode L₁ ⟨_, _, χ, hreg⟩ (by rw [henc]; exact hgood.2.2.2.2.1)
      exact hp ⟨hfd, trivial⟩
    exact measure_mono_null hsub F.supp
  have hρ_fst_ac : ρ.fst ≪ crossingRef L₁.schedule := by
    have hfst : ρ.fst = F.μ.fst.map (codeToCoord L₁) := by
      ext E hE
      rw [Measure.fst_apply hE, Measure.map_apply hmap_m (measurable_fst hE),
        Measure.map_apply (measurable_codeToCoord L₁) hE, Measure.fst_apply (measurable_codeToCoord L₁ hE)]
      rfl
    rw [hfst]
    exact F.ac₁.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  let Λ : Measure (CrossingCoord L₁.schedule × CrossingCode) := dateLift L₁ ρ
  have hΛ_fst_ac : Λ.fst ≪ crossingRef L₁.schedule := dateLift_fst_ac L₁ hρ_fst_ac
  have hΛ_fst_sf : SigmaFinite Λ.fst := sigmaFinite_dateLift_fst L₁ hρ_supp
  have hΛ_supp : ∀ᵐ x ∂Λ,
      x.1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
      labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ := by
    let GoodΛ : Set (CrossingCoord L₁.schedule × CrossingCode) :=
      { x | x.1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
        labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ }
    have hG_m : MeasurableSet GoodΛ :=
      ((measurable_fst.comp (measurable_fst.comp measurable_fst))
          (measurableSet_scheduleRegSet L₁.scale L₁.schedule)).inter
        (((measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _)).inter
          ((measurable_snd (measurableSet_isRegCode γ)).inter (measurable_snd (measurableSet_fundDomCode γ))))
    rw [ae_iff]; change Λ GoodΛᶜ = 0
    rw [dateLift_apply L₁ ρ hG_m.compl]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    rw [Measure.map_apply hmap_m (((measurable_dateShiftCoord L₁.scale L₁.schedule n).prodMap measurable_id) hG_m.compl)]
    refine measure_mono_null (fun p hp => ?_) F.supp
    intro hgood
    obtain ⟨_, _, _, χ, hreg⟩ := regular_of_isRegCode_label hgood.1 hgood.2.2.1
    exact hp ⟨dateShiftCoord_reg ⟨_, _, χ, hreg⟩ n, hgood.2.1, hgood.2.2.2.1, hgood.2.2.2.2.2⟩
  have hΛ_hinv : ∀ r : ℚ,
      Λ.map (Prod.map (heightShiftCoord (r : ℝ)) (fun c => codeToFund γ (codeHeightShift (r : ℝ) c))) = Λ := fun r => by
    have hh₂ : Measurable (fun c : CrossingCode => codeToFund γ (codeHeightShift (r : ℝ) c)) :=
      (measurable_codeToFund γ).comp (measurable_codeHeightShift (r : ℝ))
    refine dateLift_simHeightShift_inv L₁ hρ_supp hh₂ ?_
    let g_ρ : CrossingCoord L₁.schedule × CrossingCode → CrossingCoord L₁.schedule × CrossingCode :=
      fun x => (toFundDom L₁ (heightShiftCoord (r : ℝ) x.1), codeToFund γ (codeHeightShift (r : ℝ) x.2))
    let g_F : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
      fun p => (codeToFund γ (codeHeightShift (r : ℝ) p.1), codeToFund γ (codeHeightShift (r : ℝ) p.2))
    have hg_ρ_m : Measurable g_ρ :=
      ((measurable_toFundDom L₁).comp
        ((measurable_fst.prodMk (measurable_snd.add measurable_const)).comp measurable_fst)).prodMk (hh₂.comp measurable_snd)
    have hg_F_m : Measurable g_F :=
      (((measurable_codeToFund γ).comp (measurable_codeHeightShift (r : ℝ))).comp measurable_fst).prodMk (hh₂.comp measurable_snd)
    rw [Measure.map_map hg_ρ_m hmap_m]
    have hae_eq : g_ρ ∘ Prod.map (codeToCoord L₁) id =ᵐ[F.μ] Prod.map (codeToCoord L₁) id ∘ g_F := by
      filter_upwards [hsupp_F] with p hp
      obtain ⟨_, _, henc, χ, hreg⟩ := regular_of_isRegCode_label hp.1 hp.2.2.1
      have hreg_p : (codeToCoord L₁ p.1).1.1 ∈ scheduleRegSet L₁.scale L₁.schedule := ⟨_, _, χ, hreg⟩
      dsimp only [Function.comp_apply, Prod.map, g_ρ, g_F, id]
      congr 1
      conv_rhs => rw [← henc]
      rw [codeHeightShift_coordToCode L₁ (r : ℝ),
        codeToFund_coordToCode L₁ (p := heightShiftCoord (r : ℝ) (codeToCoord L₁ p.1)) hreg_p,
        codeToCoord_coordToCode L₁]
    rw [Measure.map_congr hae_eq, ← Measure.map_map hmap_m hg_F_m, F.height_inv r]
  let ν : Measure (CrossingCoord L₁.schedule × CrossingCode) := Λ.map (compMap γ L₁)
  let S_log : CrossingCoord L₁.schedule → CrossingCoord L₁.schedule :=
    fun p => (p.1, p.2 - logNormStableVel L₁.scale L₁.schedule p.1)
  let S_log_inv : CrossingCoord L₁.schedule → CrossingCoord L₁.schedule :=
    fun p => (p.1, p.2 + logNormStableVel L₁.scale L₁.schedule p.1)
  have hS_m : Measurable S_log :=
    measurable_fst.prodMk (measurable_snd.sub ((measurable_logNormStableVel L₁.scale L₁.schedule).comp measurable_fst))
  have hSi_m : Measurable S_log_inv :=
    measurable_fst.prodMk (measurable_snd.add ((measurable_logNormStableVel L₁.scale L₁.schedule).comp measurable_fst))
  have hν_fst_eq : ν.fst = Λ.fst.map S_log := by
    ext E hE
    rw [Measure.fst_apply hE, Measure.map_apply (measurable_compMap γ L₁) (measurable_fst hE),
      Measure.map_apply hS_m hE, Measure.fst_apply (hS_m hE)]
    rfl
  have hν_fst_sf : SigmaFinite ν.fst := by
    rw [hν_fst_eq]
    exact sigmaFinite_map_equiv hS_m hSi_m (fun p => by ext <;> simp [S_log, S_log_inv])
  have hν_fst_ac : ν.fst ≪ crossingRef L₁.schedule := by
    rw [hν_fst_eq, ← (measurePreserving_shiftLogNorm L₁.scale L₁.schedule).map_eq]
    exact hΛ_fst_ac.map hS_m
  have hν_rat_inv : ∀ r : ℚ, ν.map (fun x => ((x.1.1, x.1.2 + (r : ℝ)), x.2)) = ν := fun r => by
    let Tr : CrossingCoord L₁.schedule × CrossingCode → CrossingCoord L₁.schedule × CrossingCode :=
      fun x => ((x.1.1, x.1.2 + (r : ℝ)), x.2)
    have hTr_m : Measurable Tr :=
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_const)).prodMk measurable_snd
    let Hr : CrossingCoord L₁.schedule × CrossingCode → CrossingCoord L₁.schedule × CrossingCode :=
      Prod.map (heightShiftCoord (r : ℝ)) (fun c => codeToFund γ (codeHeightShift (r : ℝ) c))
    have hHr_m : Measurable Hr :=
      (measurable_fst.prodMk (measurable_snd.add measurable_const)).prodMap
        ((measurable_codeToFund γ).comp (measurable_codeHeightShift (r : ℝ)))
    rw [Measure.map_map hTr_m (measurable_compMap γ L₁)]
    have hae : Tr ∘ compMap γ L₁ =ᵐ[Λ] compMap γ L₁ ∘ Hr := by
      filter_upwards [hΛ_supp] with x hx
      dsimp only [Function.comp_apply, Tr, Hr, compMap, Prod.map, heightShiftCoord]
      refine Prod.ext (Prod.ext rfl (by ring)) ?_
      rw [codeToFund_heightShift_comp_2b L₂ hx.2.1 hx.2.2.1]
      apply congrArg (codeToFund γ)
      apply congrArg (fun t => codeHeightShift t x.2)
      ring
    rw [Measure.map_congr hae, ← Measure.map_map (measurable_compMap γ L₁) hHr_m, hΛ_hinv r]
  have hfact := exists_prod_volume_of_rat_add_inv (μ_base := orientedArea L₁.schedule)
    (ν := ν) hν_fst_ac hν_rat_inv
  let σ := Classical.choose hfact
  have hfact1 := Classical.choose_spec hfact
  let φ := Classical.choose hfact1
  have hfact2 := Classical.choose_spec hfact1
  have hφ_m : Measurable φ := hfact2.1
  have hσ_sf : SigmaFinite σ := hfact2.2.1
  have hσ_fst : σ.fst = (orientedArea L₁.schedule).withDensity φ := hfact2.2.2.1
  have hν_eq : ν = (σ.prod (volume : Measure ℝ)).map (fun x => ((x.1.1, x.2), x.1.2)) := hfact2.2.2.2
  have hΛ_dinv : Λ.map (Prod.map (dateStepCoord L₁.scale L₁.schedule) id) = Λ :=
    dateLift_dateStep_inv L₁ hρ_supp
  let perm : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ →
      CrossingCoord L₁.schedule × CrossingCode := fun x => ((x.1.1, x.2), x.1.2)
  let perm_inv : CrossingCoord L₁.schedule × CrossingCode →
      (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ := fun x => ((x.1.1, x.2), x.1.2)
  have hperm_m : Measurable perm :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hpermi_m : Measurable perm_inv :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hσv_eq : ν.map perm_inv = σ.prod (volume : Measure ℝ) := by
    rw [hν_eq, Measure.map_map hpermi_m hperm_m]; exact Measure.map_id
  have hσ_inv : σ.map (compDateStep γ L₁) = σ := by
    let Tu : CrossingCoord L₁.schedule × CrossingCode → CrossingCoord L₁.schedule × CrossingCode :=
      fun x => ((orientedBaseMap L₁.scale L₁.schedule x.1.1,
          x.1.2 - logC1 L₁.scale L₁.schedule x.1.1),
        codeToFund γ (codeHeightShift (logC1 L₁.scale L₁.schedule x.1.1) x.2))
    have hTu_m : Measurable Tu := by
      have hlc : Measurable (fun x : CrossingCoord L₁.schedule × CrossingCode =>
          logC1 L₁.scale L₁.schedule x.1.1) :=
        (measurable_logC1 L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst)
      exact (((measurable_orientedBaseMap L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).sub hlc)).prodMk
        ((measurable_codeToFund γ).comp (measurable_codeHeightShift_uncurry.comp (hlc.prodMk measurable_snd)))
    have hν_Tu : ν.map Tu = ν := by
      rw [Measure.map_map hTu_m (measurable_compMap γ L₁)]
      have hae : Tu ∘ compMap γ L₁ =ᵐ[Λ]
          compMap γ L₁ ∘ Prod.map (dateStepCoord L₁.scale L₁.schedule) id := by
        filter_upwards [hΛ_supp] with x hx
        dsimp only [Function.comp_apply, Tu, compMap, Prod.map, dateStepCoord, id]
        refine Prod.ext (Prod.ext rfl (by unfold logC1; ring)) ?_
        rw [codeToFund_heightShift_comp_2b L₂ hx.2.1 hx.2.2.1]
        apply congrArg (codeToFund γ)
        apply congrArg (fun t => codeHeightShift t x.2)
        unfold logC1; ring
      rw [Measure.map_congr hae, ← Measure.map_map (measurable_compMap γ L₁)
        ((measurable_dateStepCoord L₁.scale L₁.schedule).prodMap measurable_id), hΛ_dinv]
    let Tc_u : ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) →
        ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) :=
      fun x => (compDateStep γ L₁ x.1, x.2 - logC1 L₁.scale L₁.schedule x.1.1)
    have hTcu_m : Measurable Tc_u :=
      ((measurable_compDateStep γ L₁).comp measurable_fst).prodMk
        (measurable_snd.sub ((measurable_logC1 L₁.scale L₁.schedule).comp (measurable_fst.comp measurable_fst)))
    have hσv_inv : (σ.prod (volume : Measure ℝ)).map Tc_u = σ.prod (volume : Measure ℝ) := by
      rw [← hσv_eq, Measure.map_map hTcu_m hpermi_m]
      have hcomp : Tc_u ∘ perm_inv = perm_inv ∘ Tu := funext fun _ => rfl
      rw [hcomp, ← Measure.map_map hpermi_m hTu_m, hν_Tu]
    ext A hA
    have hI : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
    have hvolI : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    have h1 := congrArg (fun m : Measure _ => m (A ×ˢ Icc (0 : ℝ) 1)) hσv_inv
    rw [Measure.prod_prod, hvolI, mul_one, Measure.map_apply hTcu_m (hA.prod hI),
      Measure.prod_apply (hTcu_m (hA.prod hI))] at h1
    have hfib : ∀ x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' (Tc_u ⁻¹' (A ×ˢ Icc (0 : ℝ) 1))) =
        (compDateStep γ L₁ ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
      by_cases hx : compDateStep γ L₁ x ∈ A
      · rw [indicator_of_mem (show x ∈ compDateStep γ L₁ ⁻¹' A from hx)]
        have hpre : Prod.mk x ⁻¹' (Tc_u ⁻¹' (A ×ˢ Icc (0 : ℝ) 1)) =
            (fun u => u + (-logC1 L₁.scale L₁.schedule x.1)) ⁻¹' Icc (0 : ℝ) 1 := by
          ext u; simp [Tc_u, hx, sub_eq_add_neg]
        rw [hpre, measure_preimage_add_right, hvolI]
      · rw [indicator_of_notMem (show x ∉ compDateStep γ L₁ ⁻¹' A from hx)]
        have hpre : Prod.mk x ⁻¹' (Tc_u ⁻¹' (A ×ˢ Icc (0 : ℝ) 1)) = ∅ := by
          ext u; simp [Tc_u, hx]
        rw [hpre, measure_empty]
    simp_rw [hfib] at h1
    rw [lintegral_indicator_const (measurable_compDateStep γ L₁ hA), one_mul] at h1
    rw [Measure.map_apply (measurable_compDateStep γ L₁) hA]; exact h1
  have hφ_lt_top : ∀ᵐ q ∂(orientedArea L₁.schedule), φ q < ⊤ := by
    have hν_fst_prod : ν.fst = ((orientedArea L₁.schedule).withDensity φ).prod (volume : Measure ℝ) := by
      rw [← hσ_fst]
      ext E hE
      rw [Measure.fst_apply hE, hν_eq, Measure.map_apply hperm_m (measurable_fst hE)]
      have h1 : (σ.prod (volume : Measure ℝ)) (perm ⁻¹' (Prod.fst ⁻¹' E)) =
          ((σ.prod (volume : Measure ℝ)).map (Prod.map Prod.fst id)) E := by
        rw [Measure.map_apply (measurable_fst.prodMap measurable_id) hE]; rfl
      rw [h1, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]; rfl
    have hspan_fin : ∀ n : ℕ, ∫⁻ q, φ q * (volume : Measure ℝ) (Prod.mk q ⁻¹' spanningSets ν.fst n)
        ∂(orientedArea L₁.schedule) < ⊤ := fun n => by
      have hlt := measure_spanningSets_lt_top ν.fst n
      have hprod_eq := Measure.prod_apply (μ := (orientedArea L₁.schedule).withDensity φ)
        (ν := (volume : Measure ℝ)) (measurableSet_spanningSets ν.fst n)
      rw [← hν_fst_prod] at hprod_eq
      rw [hprod_eq, lintegral_withDensity_eq_lintegral_mul _ hφ_m
        (measurable_measure_prodMk_left (measurableSet_spanningSets ν.fst n))] at hlt
      exact hlt
    have hae_n : ∀ n : ℕ, ∀ᵐ q ∂(orientedArea L₁.schedule),
        φ q * (volume : Measure ℝ) (Prod.mk q ⁻¹' spanningSets ν.fst n) < ⊤ := fun n =>
      ae_lt_top (hφ_m.mul (measurable_measure_prodMk_left (measurableSet_spanningSets ν.fst n))) (hspan_fin n).ne
    filter_upwards [ae_all_iff.mpr hae_n] with q hq
    have hex_n : ∃ n : ℕ, 0 < (volume : Measure ℝ) (Prod.mk q ⁻¹' spanningSets ν.fst n) := by
      by_contra hno; push Not at hno
      have hzero : (volume : Measure ℝ) (⋃ n : ℕ, Prod.mk q ⁻¹' spanningSets ν.fst n) = 0 :=
        measure_iUnion_null fun n => le_antisymm (hno n) bot_le
      have huniv : (⋃ n : ℕ, Prod.mk q ⁻¹' spanningSets ν.fst n) = univ := by
        ext u; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        have hmem : (q, u) ∈ ⋃ n, spanningSets ν.fst n := by rw [iUnion_spanningSets]; trivial
        exact mem_iUnion.mp hmem
      rw [huniv] at hzero; exact absurd hzero (by simp)
    obtain ⟨n, hn⟩ := hex_n
    by_contra htop
    have hq_top : φ q = ⊤ := top_le_iff.mp (not_lt.mp htop)
    have hlt := hq n
    rw [hq_top, ENNReal.top_mul hn.ne'] at hlt; exact lt_irrefl ⊤ hlt
  have hσ_supp : ∀ᵐ x ∂σ,
      x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
      labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ := by
    refine ae_of_product_eq_ae hν_eq ?_
    have hpre : ∀ᵐ x ∂Λ,
        (compMap γ L₁ x).1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
        labelCodeOf (compMap γ L₁ x).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ (compMap γ L₁ x).2 ∧ (compMap γ L₁ x).2 ∈ fundDomCode γ := by
      filter_upwards [hΛ_supp] with x hx
      refine ⟨hx.1, labelCodeOf_codeToFund_heightShift_2b L₂ hx.2.1 hx.2.2.1 _⟩
    have hm_set : MeasurableSet { y : CrossingCoord L₁.schedule × CrossingCode |
        y.1.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
        labelCodeOf y.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
        IsRegCode γ y.2 ∧ y.2 ∈ fundDomCode γ } :=
      ((measurable_fst.comp (measurable_fst.comp measurable_fst))
          (measurableSet_scheduleRegSet L₁.scale L₁.schedule)).inter
        (((measurable_labelCodeOf.comp measurable_snd) (measurableSet_singleton _)).inter
          ((measurable_snd (measurableSet_isRegCode γ)).inter (measurable_snd (measurableSet_fundDomCode γ))))
    exact (ae_map_iff (measurable_compMap γ L₁).aemeasurable hm_set).mpr hpre
  have hφ_inv : ∀ᵐ q ∂(orientedArea L₁.schedule), φ (orientedBaseMap L₁.scale L₁.schedule q) = φ q := by
    let f := orientedBaseMap L₁.scale L₁.schedule
    let fi : (Fin L₁.schedule.period × RadianTorus) × Bool → (Fin L₁.schedule.period × RadianTorus) × Bool :=
      fun q => (dateStepInvCoord L₁.scale L₁.schedule (q, 0)).1
    have hf_m : Measurable f := measurable_orientedBaseMap L₁.scale L₁.schedule
    have hfi_m : Measurable fi :=
      measurable_fst.comp ((measurable_dateStepInvCoord L₁.scale L₁.schedule).comp (measurable_id.prodMk measurable_const))
    have hf_mp : MeasurePreserving f (orientedArea L₁.schedule) (orientedArea L₁.schedule) :=
      measurePreserving_orientedBaseMap L₁.scale L₁.schedule
    let R : Set ((Fin L₁.schedule.period × RadianTorus) × Bool) := scheduleRegSet L₁.scale L₁.schedule ×ˢ univ
    have hR_m : MeasurableSet R := (measurableSet_scheduleRegSet L₁.scale L₁.schedule).prod MeasurableSet.univ
    have hR_inv : ∀ q, q ∈ R ↔ f q ∈ R := fun q => by
      constructor
      · intro hq; obtain ⟨E, Y, χ, hr⟩ := hq.1; exact ⟨⟨_, _, χ, isScheduleRegular_scheduleMap hr⟩, trivial⟩
      · intro hfq; obtain ⟨E, Y, χ, hr⟩ := hfq.1
        have hback := isScheduleRegular_scheduleInvMap hr
        have hpt : scheduleInvMap L₁.scale L₁.schedule (f q).1 = q.1 :=
          R08.scheduleInvMap_scheduleMap L₁.scale L₁.schedule q.1
        rw [hpt] at hback; exact ⟨⟨_, _, χ, hback⟩, trivial⟩
    have hσfst_inv : σ.fst.map f = σ.fst := by
      ext E hE
      rw [Measure.map_apply hf_m hE, Measure.fst_apply (hf_m hE), Measure.fst_apply hE]
      have h1 := congrArg (fun m : Measure _ => m (Prod.fst ⁻¹' E)) hσ_inv
      rw [Measure.map_apply (measurable_compDateStep γ L₁) (measurable_fst hE)] at h1; exact h1
    have hσfst_Rc : σ.fst Rᶜ = 0 := by
      rw [Measure.fst_apply hR_m.compl]
      have hsub : Prod.fst ⁻¹' Rᶜ ⊆ { x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode |
          ¬ (x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
            labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
            IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ) } := fun x hx hgood => hx ⟨hgood.1, trivial⟩
      exact measure_mono_null hsub (ae_iff.mp hσ_supp)
    have hφ_Rc : ∫⁻ q in Rᶜ, φ q ∂(orientedArea L₁.schedule) = 0 := by
      rw [← withDensity_apply _ hR_m.compl, ← hσ_fst]; exact hσfst_Rc
    have hφf_Rc : ∫⁻ q in Rᶜ, φ (f q) ∂(orientedArea L₁.schedule) = 0 := by
      have hpre : f ⁻¹' Rᶜ = Rᶜ := by ext q; simp [hR_inv q]
      rw [← hpre, ← setLIntegral_map hR_m.compl hφ_m hf_m, hf_mp.map_eq]; exact hφ_Rc
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hφ_m.comp hf_m) hφ_m fun S hS _ => ?_
    have hdis : Disjoint (S ∩ R) (S ∩ Rᶜ) := disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hsplit1 : ∫⁻ q in S, φ (f q) ∂(orientedArea L₁.schedule) =
        ∫⁻ q in S ∩ R, φ (f q) ∂(orientedArea L₁.schedule) := by
      have hun : S = (S ∩ R) ∪ (S ∩ Rᶜ) := (inter_union_compl S R).symm
      conv_lhs => rw [hun]
      rw [Measure.restrict_union hdis (hS.inter hR_m.compl),
        lintegral_add_measure]
      have h0 : ∫⁻ q in S ∩ Rᶜ, φ (f q) ∂(orientedArea L₁.schedule) = 0 :=
        le_antisymm (le_trans (lintegral_mono_set inter_subset_right) hφf_Rc.le) bot_le
      rw [h0, add_zero]
    have hsplit2 : ∫⁻ q in S, φ q ∂(orientedArea L₁.schedule) =
        ∫⁻ q in S ∩ R, φ q ∂(orientedArea L₁.schedule) := by
      have hun : S = (S ∩ R) ∪ (S ∩ Rᶜ) := (inter_union_compl S R).symm
      conv_lhs => rw [hun]
      rw [Measure.restrict_union hdis (hS.inter hR_m.compl),
        lintegral_add_measure]
      have h0 : ∫⁻ q in S ∩ Rᶜ, φ q ∂(orientedArea L₁.schedule) = 0 :=
        le_antisymm (le_trans (lintegral_mono_set inter_subset_right) hφ_Rc.le) bot_le
      rw [h0, add_zero]
    rw [hsplit1, hsplit2]
    let S' : Set ((Fin L₁.schedule.period × RadianTorus) × Bool) := fi ⁻¹' (S ∩ R) ∩ R
    have hS'_m : MeasurableSet S' := (hfi_m (hS.inter hR_m)).inter hR_m
    have hpre_S' : f ⁻¹' S' = S ∩ R := by
      ext q; constructor
      · intro ⟨hfi_mem, hfqR⟩
        have hqR : q ∈ R := (hR_inv q).mpr hfqR
        have hfi_f : fi (f q) = q := by
          have h1 : (dateStepInvCoord L₁.scale L₁.schedule (dateStepCoord L₁.scale L₁.schedule (q, 0))).1 = q :=
            congrArg Prod.fst (dateStepInvCoord_dateStepCoord (p := (q, 0)) hqR.1)
          simpa [fi, f, dateStepCoord, dateStepInvCoord] using h1
        change fi (f q) ∈ S ∩ R at hfi_mem
        rwa [hfi_f] at hfi_mem
      · intro ⟨hqS, hqR⟩
        have hfqR : f q ∈ R := (hR_inv q).mp hqR
        have hfi_f : fi (f q) = q := by
          have h1 : (dateStepInvCoord L₁.scale L₁.schedule (dateStepCoord L₁.scale L₁.schedule (q, 0))).1 = q :=
            congrArg Prod.fst (dateStepInvCoord_dateStepCoord (p := (q, 0)) hqR.1)
          simpa [fi, f, dateStepCoord, dateStepInvCoord] using h1
        exact ⟨by show fi (f q) ∈ S ∩ R; rw [hfi_f]; exact ⟨hqS, hqR⟩, hfqR⟩
    calc ∫⁻ q in S ∩ R, φ (f q) ∂(orientedArea L₁.schedule)
        = ∫⁻ q in f ⁻¹' S', φ (f q) ∂(orientedArea L₁.schedule) := by rw [hpre_S']
      _ = ∫⁻ q in S', φ q ∂((orientedArea L₁.schedule).map f) := (setLIntegral_map hS'_m hφ_m hf_m).symm
      _ = ∫⁻ q in S', φ q ∂(orientedArea L₁.schedule) := by rw [hf_mp.map_eq]
      _ = σ.fst S' := by rw [hσ_fst, withDensity_apply _ hS'_m]
      _ = σ.fst (f ⁻¹' S') := by rw [← Measure.map_apply hf_m hS'_m, hσfst_inv]
      _ = ∫⁻ q in S ∩ R, φ q ∂(orientedArea L₁.schedule) := by rw [hpre_S', hσ_fst, withDensity_apply _ (hS.inter hR_m)]
  let w : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ≥0∞ :=
    fun x => (1 + φ x.1)⁻¹
  have hw_m : Measurable w := (measurable_const.add (hφ_m.comp measurable_fst)).inv
  let σ_fin : Measure (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    σ.withDensity w
  have hσ_fin_finite : IsFiniteMeasure σ_fin := ⟨by
    change σ.withDensity w univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ x, (1 + φ x.1)⁻¹ ∂σ = ∫⁻ q, (1 + φ q)⁻¹ ∂σ.fst :=
      (lintegral_map (measurable_const.add hφ_m).inv measurable_fst).symm
    have h2 : ∫⁻ q, (1 + φ q)⁻¹ ∂((orientedArea L₁.schedule).withDensity φ) =
        ∫⁻ q, φ q * (1 + φ q)⁻¹ ∂(orientedArea L₁.schedule) :=
      lintegral_withDensity_eq_lintegral_mul _ hφ_m (measurable_const.add hφ_m).inv
    rw [h1, hσ_fst, h2]
    have hle : ∫⁻ q, φ q * (1 + φ q)⁻¹ ∂(orientedArea L₁.schedule) ≤
        ∫⁻ _q, (1 : ℝ≥0∞) ∂(orientedArea L₁.schedule) := by
      refine lintegral_mono fun q => ?_
      by_cases htop : φ q = ⊤
      · simp [htop]
      · calc φ q * (1 + φ q)⁻¹ ≤ (1 + φ q) * (1 + φ q)⁻¹ := by gcongr; exact le_add_self
          _ = 1 := ENNReal.mul_inv_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, htop⟩)
    refine lt_of_le_of_lt hle ?_
    simp [measure_lt_top (orientedArea L₁.schedule) univ]⟩
  have hσ_fin_ac : σ_fin ≪ σ := withDensity_absolutelyContinuous σ w
  have hσ_ac_fin : σ ≪ σ_fin := by
    intro E hE0
    have hE_fin : ∫⁻ x in E, w x ∂σ = 0 := by
      obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
      have h0 : ∫⁻ x in E', w x ∂σ = 0 := by rw [← withDensity_apply _ hE'_m]; exact hE'_0
      exact le_antisymm (le_trans (lintegral_mono_set hEE') h0.le) bot_le
    have hw_pos : ∀ᵐ x ∂σ, w x ≠ 0 := by
      have hfst_lt : ∀ᵐ q ∂σ.fst, φ q < ⊤ := by rw [hσ_fst]; exact (withDensity_absolutelyContinuous _ _) hφ_lt_top
      have hpre : ∀ᵐ x ∂σ, φ x.1 < ⊤ :=
        (ae_map_iff measurable_fst.aemeasurable (measurableSet_lt hφ_m measurable_const)).mp hfst_lt
      filter_upwards [hpre] with x hx
      exact ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx.ne⟩)
    have hE_ae : ∀ᵐ x ∂(σ.restrict E), w x = 0 := (lintegral_eq_zero_iff hw_m).mp hE_fin
    have hw_pos_E : ∀ᵐ x ∂(σ.restrict E), w x ≠ 0 := ae_restrict_of_ae hw_pos
    have hfalse : ∀ᵐ _x ∂(σ.restrict E), False := by
      filter_upwards [hE_ae, hw_pos_E] with x h0 hne; exact hne h0
    rw [ae_iff] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  have hσ_fin_ne_zero : σ_fin ≠ 0 := by
    intro h0
    have hσ0 : σ = 0 := by ext S _; exact hσ_ac_fin (by rw [h0]; rfl)
    have hν0 : ν = 0 := by rw [hν_eq, hσ0]; simp
    have hΛ0 : Λ = 0 := by
      ext S _
      have := congrArg (fun m : Measure _ => m univ) hν0
      rw [Measure.map_apply (measurable_compMap γ L₁) MeasurableSet.univ, preimage_univ] at this
      exact le_antisymm (le_trans (measure_mono (subset_univ _)) this.le) bot_le
    have hρ0 : ρ univ = 0 := by
      rw [← dateLift_restrict_fundDom L₁ hρ_supp]
      change (Λ.restrict (fundDomCoord L₁ ×ˢ univ)) univ = 0
      rw [hΛ0]; simp
    have hρ1 : ρ univ = 1 := measure_univ
    rw [hρ0] at hρ1; exact zero_ne_one hρ1
  have hσ_fin_inv : σ_fin.map (compDateStep γ L₁) = σ_fin := by
    have hφ_comp_ae : ∀ᵐ x ∂σ, φ (compDateStep γ L₁ x).1 = φ x.1 := by
      have hfst_inv : ∀ᵐ q ∂σ.fst, φ (orientedBaseMap L₁.scale L₁.schedule q) = φ q := by
        rw [hσ_fst]; exact (withDensity_absolutelyContinuous _ _) hφ_inv
      have hm_eq : MeasurableSet { q | φ (orientedBaseMap L₁.scale L₁.schedule q) = φ q } :=
        measurableSet_eq_fun (hφ_m.comp (measurable_orientedBaseMap L₁.scale L₁.schedule)) hφ_m
      exact (ae_map_iff measurable_fst.aemeasurable hm_eq).mp hfst_inv
    ext S hS
    rw [Measure.map_apply (measurable_compDateStep γ L₁) hS, withDensity_apply _ (measurable_compDateStep γ L₁ hS),
      withDensity_apply _ hS]
    have hcongr : ∫⁻ x in compDateStep γ L₁ ⁻¹' S, w x ∂σ =
        ∫⁻ x in compDateStep γ L₁ ⁻¹' S, w (compDateStep γ L₁ x) ∂σ := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hφ_comp_ae] with x hx; simp only [w, hx]
    rw [hcongr, ← setLIntegral_map hS hw_m (measurable_compDateStep γ L₁), hσ_inv]
  exact
    { σ := σ, φ := φ, σ_fin := σ_fin,
      φ_meas := hφ_m, φ_lt_top := hφ_lt_top, φ_inv := hφ_inv,
      σ_sf := hσ_sf, σ_fst := hσ_fst, product_eq := hν_eq,
      σ_inv := hσ_inv, σ_fin_def := rfl, σ_fin_finite := hσ_fin_finite,
      σ_fin_ne_zero := hσ_fin_ne_zero, σ_fin_ac := hσ_fin_ac, σ_ac_fin := hσ_ac_fin,
      σ_fin_inv := hσ_fin_inv, supp_ae := hσ_fin_ac hσ_supp }

end SmallParameterStandardMap.Rigidity.R11
