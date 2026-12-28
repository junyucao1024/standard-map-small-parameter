module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1c2b1_RawPolyAndPastBins

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1c2b2): Outer and Inner Measurable Bins for Stage 2c1 Exhaustion

Constructs the countable measurable outer/inner bin decomposition of `C.σ_fin`:
1. `continuous_norm2_scheduleVecPast`, `isScheduleRegular_smul_b2`, `IsFullGood`,
   `exists_fullGood_set`, and `extract_fullGood_coords`.
2. `OuterIdx`, `OuterBinData` (indexed by `idx : OuterIdx` so sheet/exponent projections are definitional),
   and `mkOuterBinData`.
3. `InnerGoodPair`, `InnerBinSet`, `measurableSet_innerGoodPair`, `measurableSet_innerBin`
   (Carathéodory joint measurability + Tonelli), and `exists_innerBin_mem`.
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

/-! ### 1. Continuity of past vectors, regularity rescaling, and full-measure good set -/

lemma continuous_norm2_scheduleVecPast (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (l : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => norm2 (scheduleVecPast A d i₀ p.1 p.2 l)) := by
  let K_b : ℤ → ℝ := scheduleKickBwd A d i₀
  have hswap : Continuous (swap2 : ℝ × ℝ → ℝ × ℝ) := continuous_snd.prodMk continuous_fst
  have horb : ∀ m : ℕ, Continuous (fun z : ℝ × ℝ => sineOrbit K_b z m) := fun m => by
    induction m with
    | zero => exact continuous_id
    | succ m ihm =>
      change Continuous (fun z => sineStepR K_b (m : ℤ) (sineOrbit K_b z m))
      unfold sineStepR
      exact (((continuous_const.mul ihm.fst).add
        (continuous_const.mul (Real.continuous_sin.comp ihm.fst))).sub ihm.snd).prodMk ihm.fst
  have hcM : Continuous (fun z : ℝ × ℝ => sineDerivProd K_b z l) := by
    induction l with
    | zero => simpa [sineDerivProd] using continuous_const
    | succ m ih =>
      have hstep : Continuous (fun z : ℝ × ℝ => sineDerivMat K_b (m : ℤ) (sineOrbit K_b z m)) := by
        refine continuous_matrix fun a b => ?_
        fin_cases a <;> fin_cases b
        · exact continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (horb m).fst))
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
      exact hstep.mul ih
  have hcm : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      matApp (sineDerivProd K_b (swap2 p.1) l) (swap2 p.2)) := by
    have hM : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sineDerivProd K_b (swap2 p.1) l) :=
      hcM.comp (hswap.comp continuous_fst)
    have hv : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => swap2 p.2) := hswap.comp continuous_snd
    exact (((continuous_apply 0 |>.comp (continuous_apply 0 |>.comp hM)).mul hv.fst).add
      ((continuous_apply 1 |>.comp (continuous_apply 0 |>.comp hM)).mul hv.snd)).prodMk
      (((continuous_apply 0 |>.comp (continuous_apply 1 |>.comp hM)).mul hv.fst).add
      ((continuous_apply 1 |>.comp (continuous_apply 1 |>.comp hM)).mul hv.snd))
  have hn2 : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  refine (hn2.comp hcm).congr fun p => ?_
  change norm2 (matApp (sineDerivProd K_b (swap2 p.1) l) (swap2 p.2)) = norm2 (scheduleVecPast A d i₀ p.1 p.2 l)
  rw [← swap2_scheduleVecPast A d i₀ p.1 p.2 l]
  unfold norm2 normSq2 swap2; simp only [add_comm]

lemma isScheduleRegular_smul_b2 {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ c₁ c₂ : ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    IsScheduleRegular A d z (c₁ • E) (c₂ • Y) χ := by
  have hlog : ∀ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (c L : ℝ),
      c ≠ 0 → (∀ n, norm2 (matApp (M n) v) ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) v)) / (n : ℝ)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) atTop (𝓝 L) := fun M v c L hc hne ht => by
    have heq : (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) =
        fun n : ℕ => Real.log |c| / (n : ℝ) + Real.log (norm2 (matApp (M n) v)) / (n : ℝ) := funext fun n => by
      rw [matApp_smul, norm2_smul, Real.log_mul (abs_ne_zero.mpr hc) (hne n), add_div]
    rw [heq]
    simpa [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log |c|)).add ht
  have hE_ne : E ≠ 0 := fun h0 => by apply hreg.2.1; rw [h0]; simp [det2]
  have hY_ne : Y ≠ 0 := fun h0 => by apply hreg.2.1; rw [h0]; simp [det2]
  have hdet_mat_ne : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), M.det = 1 → v ≠ 0 → norm2 (matApp M v) ≠ 0 := by
    intro M v hMd hv h0
    have hmv : matApp M v = 0 := by
      unfold norm2 normSq2 at h0; have hsq := Real.sqrt_eq_zero'.mp h0
      exact Prod.ext
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg (matApp M v).1, sq_nonneg (matApp M v).2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg (matApp M v).1, sq_nonneg (matApp M v).2]))
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (by rw [hMd]; exact isUnit_one)
    apply hv
    have h1 : matApp M⁻¹ (matApp M v) = v := by
      have hmul : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ × ℝ), matApp P (matApp Q w) = matApp (P * Q) w :=
        fun P Q w => by ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul, hinv]; simp [matApp]
    rw [← h1, hmv]; ext <;> simp [matApp]
  have hfwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih => simp [cocycleProdGen, Matrix.det_mul, scheduleDerivMat_det, ih]
  have hbwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih => simp [cocycleProdGen, Matrix.det_mul, scheduleInvDerivMat_det, ih]
  refine ⟨hreg.1, ?_,
    hlog _ E c₁ χ hc₁ (fun n => hdet_mat_ne _ E (hfwd_det n) hE_ne) hreg.2.2.1,
    hlog _ Y c₂ (-χ) hc₂ (fun n => hdet_mat_ne _ Y (hfwd_det n) hY_ne) hreg.2.2.2.1,
    hlog _ E c₁ (-χ) hc₁ (fun n => hdet_mat_ne _ E (hbwd_det n) hE_ne) hreg.2.2.2.2.1,
    hlog _ Y c₂ χ hc₂ (fun n => hdet_mat_ne _ Y (hbwd_det n) hY_ne) hreg.2.2.2.2.2⟩
  have hdet : det2 (c₁ • E) (c₂ • Y) = (c₁ * c₂) * det2 E Y := by
    unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hdet]; exact mul_ne_zero (mul_ne_zero hc₁ hc₂) hreg.2.1

/-- Full-measure regularity, `calC`-poly4, and `R09` linear-test predicate on compensated space. -/
def IsFullGood {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} (_C : CompensatedMatchLaw γ L₁ L₂ F)
    (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) : Prop :=
  (x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule ∧
    labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ x.2 ∧ x.2 ∈ fundDomCode γ) ∧
  (∃ (X₁ X₂ : LabeledCrossing γ) (χ₁ χ₂ : ℝ)
      (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
      (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂),
      X₁.label = L₁ ∧ X₂.label = L₂ ∧
      X₁.encode = normCrossingCode L₁ x.1 ∧ X₂.encode = x.2 ∧
      (∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode)) ∧
      ∃ (P : Polynomial ℝ) (δ : ℝ),
        P.natDegree ≤ 4 ∧ 0 < δ ∧
        calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
          calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0 ∧
        ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
          calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
            calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t) ∧
  (∃ (i₂ : Fin L₂.schedule.period), x.2.2.2.2.1 = i₂.val ∧
    ∀ (z₂_lift : ℝ × ℝ) (χ₂ : ℝ),
      radianLiftProj z₂_lift = x.2.2.2.2.2.1 →
      IsScheduleRegular L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂ →
      (B_orth L₂.multiplier).det * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 →
      ∀ (C₂ : CanonicalStableCurve L₂.scale L₂.schedule i₂.val z₂_lift
          x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (B_orth L₂.multiplier).det),
      ∀ (a₁ b₁ : ℝ) (S : Set ℝ) (V : ℝ → ℝ × ℝ) (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        a₁ < b₁ → MeasurableSet S → S ⊆ Ioo a₁ b₁ → 0 < volume S →
        AnalyticOnNhd ℝ V (Ioo a₁ b₁) →
        (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun t => J t i j) (Ioo a₁ b₁)) →
        (∀ᵐ t ∂(volume.restrict S),
          ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
            (B_orth L₂.multiplier).det * det2 E_t (deriv (C₂.Γ 0) t) = 1 ∧
            IsScheduleRegular L₂.scale L₂.schedule (i₂, radianLiftProj (C₂.Γ 0 t)) E_t (deriv (C₂.Γ 0) t) χ_t ∧
            scheduleSignedSecant L₂.scale L₂.schedule i₂.val (C₂.Γ 0 t) E_t (V t) 0 =
              det2 E_t (matApp (J t) E_t)) →
        ∀ t ∈ Ioo a₁ b₁, V t = (0, 0) ∧ J t 0 1 = 0 ∧ J t 1 0 = 0 ∧ J t 0 0 = J t 1 1)

lemma exists_fullGood_set {γ : ℝ} (hγ : 1 < γ) {L₁ L₂ : RigidityLabel γ}
    (hA₂_not : L₂.scale ∉ D_exc_R08 γ hγ)
    {F : FixedLabelMatchLaw γ L₁ L₂} (C : CompensatedMatchLaw γ L₁ L₂ F) :
    ∃ G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode),
      MeasurableSet G_full ∧ C.σ_fin G_fullᶜ = 0 ∧ ∀ x ∈ G_full, IsFullGood C x := by
  have hae : ∀ᵐ x ∂C.σ_fin, IsFullGood C x :=
    C.supp_ae.and (C.calCDiff_poly4_ae.and (target_R09_test_ae hγ hA₂_not C))
  obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  exact ⟨Nᶜ, hN_m.compl, by rwa [compl_compl], fun x hx => not_not.mp fun hbad => hx (hN_sub hbad)⟩

/-- Extract clean coordinate equalities for any `x` satisfying `IsFullGood C x` on fixed sheets `(i₁, i₂)`. -/
lemma extract_fullGood_coords {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    {i₁ : Fin L₁.schedule.period} {i₂ : Fin L₂.schedule.period}
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hg : IsFullGood C x) (hi₁ : x.1.1.1 = i₁) (hi₂ : x.2.2.2.2.1 = i₂.val) :
    let E₁ := normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1
    let Y₁ := normStableVel L₁.scale L₁.schedule x.1
    (B_orth L₁.multiplier).det * det2 E₁ Y₁ = 1 ∧
    (B_orth L₂.multiplier).det * det2 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 = 1 ∧
    ∃ (χ₁_x χ₂_x : ℝ),
      IsScheduleRegular L₁.scale L₁.schedule (i₁, x.1.1.2) E₁ Y₁ χ₁_x ∧
      IsScheduleRegular L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 χ₂_x := by
  intro E₁ Y₁
  obtain ⟨X₁, X₂, χ₁_x, χ₂_x, hreg₁, hreg₂, hL₁, hL₂, henc₁, henc₂, _, _⟩ := hg.2.1
  have h1 : ∀ (L : RigidityLabel γ) (X : LabeledCrossing γ) (χ : ℝ)
      (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
      (hL : X.label = L) {i : Fin L.schedule.period} {z : RadianTorus} {E Y : ℝ × ℝ}
      (henc : X.encode = (L.schedule.isAlternating, L.scale, L.multiplier, i.val, z, E, Y)),
      (B_orth L.multiplier).det * det2 E Y = 1 ∧
      IsScheduleRegular L.scale L.schedule (i, z) E Y χ := by
    intro L X χ hreg hL i z E Y henc
    subst hL
    have h4 := congrArg (fun c : CrossingCode => c.2.2.2) henc
    have hi_eq : X.point.1 = i := Fin.ext (congrArg Prod.fst h4)
    have hz_eq : X.point.2 = z := congrArg (fun u => u.2.1) h4
    have hE_eq : X.E = E := congrArg (fun u => u.2.2.1) h4
    have hY_eq : X.Y = Y := congrArg (fun u => u.2.2.2) h4
    have hpt : X.point = (i, z) := Prod.ext hi_eq hz_eq
    rw [hpt, hE_eq, hY_eq] at hreg
    have hbr := X.bracket_one
    rw [hE_eq, hY_eq] at hbr
    exact ⟨by rw [det_B_orth]; exact hbr, hreg⟩
  have henc₁' : X₁.encode = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier, i₁.val, x.1.1.2, E₁, Y₁) := by
    rw [henc₁]; unfold normCrossingCode coordToCode; dsimp only; rw [hi₁]; rfl
  have henc₂' : X₂.encode = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier, i₂.val,
      x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2) := by
    rw [henc₂]
    have hlbl := hg.1.2.1
    have h1a : x.2.1 = L₂.schedule.isAlternating := congrArg Prod.fst hlbl
    have h2a : x.2.2.1 = L₂.scale := congrArg (fun u => u.2.1) hlbl
    have h3a : x.2.2.2.1 = L₂.multiplier := congrArg (fun u => u.2.2) hlbl
    ext <;> simp only [h1a, h2a, h3a, hi₂]
  obtain ⟨hbr₁, hr₁⟩ := h1 L₁ X₁ χ₁_x hreg₁ hL₁ henc₁'
  obtain ⟨hbr₂, hr₂⟩ := h1 L₂ X₂ χ₂_x hreg₂ hL₂ henc₂'
  exact ⟨hbr₁, hbr₂, χ₁_x, χ₂_x, hr₁, hr₂⟩

/-- Identify `(mkCurveB X hreg).Γ`, `curveC`, and `curveShearSeries` with any `C` sharing the same
label and encoded coordinates, and transport `regular_at_t_of_isRegCode_stableShiftRaw` cleanly. -/
lemma mkCurveB_eq_and_regular_at_t_of_encode {γ : ℝ} {L : RigidityLabel γ} {X : LabeledCrossing γ}
    {χ : ℝ} (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (hL : X.label = L) {i : Fin L.schedule.period} {z : RadianTorus} {E Y : ℝ × ℝ}
    (henc : X.encode = (L.schedule.isAlternating, L.scale, L.multiplier, i.val, z, E, Y))
    (C : CanonicalStableCurve L.scale L.schedule i.val (torusCanonLift z) E Y (B_orth L.multiplier).det) :
    (∀ k t, (mkCurveB X hreg).Γ k t = C.Γ k t) ∧
    (∀ t, curveShearSeriesRaw L X.encode t = curveShearSeries (B_orth L.multiplier) C t) ∧
    (∀ t, IsRegCode γ (stableShiftRaw γ t X.encode) →
      let e_t : ℝ × ℝ := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
      L.multiplier * det2 e_t (deriv (C.Γ 0) t) = 1 ∧
      (∃ χ_t : ℝ, IsScheduleRegular L.scale L.schedule (i, radianLiftProj (C.Γ 0 t)) e_t (deriv (C.Γ 0) t) χ_t) ∧
      orthShear γ X.encode t = curveC (B_orth L.multiplier) C t) := by
  cases X with | mk L' pt' E' Y' hbr' =>
  dsimp only at hL henc hreg ⊢
  cases hL
  have h4 := congrArg (fun c : CrossingCode => c.2.2.2) henc
  have hpt : pt' = (i, z) := Prod.ext (Fin.ext (congrArg Prod.fst h4)) (congrArg (fun u => u.2.1) h4)
  have hE : E' = E := congrArg (fun u => u.2.2.1) h4
  have hY : Y' = Y := congrArg (fun u => u.2.2.2) h4
  cases hpt; cases hE; cases hY
  have hB_ne : (B_orth L.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L.multiplier_ne_zero
  have hbrB : (B_orth L.multiplier).det * det2 E Y = 1 := by rw [det_B_orth]; exact hbr'
  have hΓ : ∀ k t, (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg).Γ k t = C.Γ k t :=
    canonicalCurve_unique (z := (i, z)) L.scale_pos hB_ne (radianLiftProj_torusCanonLift z) hreg hbrB
      (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg) C
  refine ⟨hΓ, fun t => ?_, fun t hr => ?_⟩
  · have h1 := curveShearSeriesRaw_eq hreg (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg) t
    rw [h1]; unfold curveShearSeries; congr 1; funext j
    have hs : curveShearStep (B_orth L.multiplier) (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg) j =
        curveShearStep (B_orth L.multiplier) C j := funext fun u => by
      unfold curveShearStep curveCompSeq
      rw [show (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg).Γ (j : ℤ) = C.Γ (j : ℤ) from funext (hΓ (j : ℤ)),
        show (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg).Γ ((j : ℤ) + 1) = C.Γ ((j : ℤ) + 1) from funext (hΓ ((j : ℤ) + 1))]
    rw [hs]
  · have hrt := regular_at_t_of_isRegCode_stableShiftRaw hreg (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg) hr
    have hΓ0 : (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg).Γ 0 = C.Γ 0 := funext (hΓ 0)
    have hc : curveC (B_orth L.multiplier) (mkCurveB ⟨L, (i, z), E, Y, hbr'⟩ hreg) t =
        curveC (B_orth L.multiplier) C t := by unfold curveC curveCompSeq; rw [hΓ0]
    exact ⟨by rw [← hΓ0]; exact hrt.2.1, by rw [← hΓ0]; exact hrt.2.2.1, hrt.2.2.2.trans hc⟩

/-! ### 2. Countable outer bin index, outer bin set, and holomorphic bounds -/

/-- Countable outer bin index fixing sheets, orientation, source chart, and tight forward bins. -/
abbrev OuterIdx (d₁ d₂ : SineSchedule) :=
  Fin d₁.period × Bool × Fin 4 × Fin d₂.period ×
  { q : ℚ // 0 < q } × ℕ × { q : ℚ // 0 < q } × ℕ

/-- Forward exponential bin condition at rate `(1001/1000 * χ, -999/1000 * χ)`. -/
def FwdExpWide (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (χ K_f : ℝ) (z E Y : ℝ × ℝ) : Prop :=
  ∀ l : ℕ,
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z l) E) ≤ K_f * Real.exp ((1001 / 1000) * χ * (l : ℝ)) ∧
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z l) Y) ≤ K_f * Real.exp (-(999 / 1000) * χ * (l : ℝ))

/-- Tight forward exponential bin condition at rate `(10005/10000 * χ, -9995/10000 * χ)`. -/
def FwdExpTight (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (χ K_f : ℝ) (z E Y : ℝ × ℝ) : Prop :=
  ∀ l : ℕ,
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z l) E) ≤ K_f * Real.exp ((10005 / 10000) * χ * (l : ℝ)) ∧
    norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z l) Y) ≤ K_f * Real.exp (-(9995 / 10000) * χ * (l : ℝ))

lemma fwdExpWide_of_tight {A χ K_f : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z E Y : ℝ × ℝ}
    (hχ : 0 < χ) (hKf : 1 ≤ K_f) (ht : FwdExpTight A d i₀ χ K_f z E Y) :
    FwdExpWide A d i₀ χ K_f z E Y := fun l =>
  ⟨(ht l).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hχ, Nat.cast_nonneg (α := ℝ) l])) (by linarith)),
   (ht l).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hχ, Nat.cast_nonneg (α := ℝ) l])) (by linarith))⟩

/-- Measurable outer bin set `OuterBinSet G_full idx`. -/
def OuterBinSet {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    (G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode))
    (idx : OuterIdx L₁.schedule L₂.schedule) :
    Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
  let i₁ := idx.1; let o₁ := idx.2.1; let k₁ := idx.2.2.1; let i₂ := idx.2.2.2.1
  let χ₁ : ℝ := (idx.2.2.2.2.1.1 : ℝ); let K_f1 : ℝ := (idx.2.2.2.2.2.1 : ℝ) + 1
  let χ₂ : ℝ := (idx.2.2.2.2.2.2.1.1 : ℝ); let K_f2 : ℝ := (idx.2.2.2.2.2.2.2 : ℝ) + 1
  G_full ∩
    { x | x.1.1.1 = i₁ } ∩ { x | x.1.2 = o₁ } ∩
    { x | sourceChart L₁.scale L₁.schedule x.1 = k₁ } ∩
    { x | x.2.2.2.2.1 = i₂.val } ∩
    { x | FwdExpTight L₁.scale L₁.schedule i₁ χ₁ K_f1 (torusCanonLift x.1.1.2)
      (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) (normStableVel L₁.scale L₁.schedule x.1) } ∩
    { x | FwdExpTight L₂.scale L₂.schedule i₂ χ₂ K_f2 (torusCanonLift x.2.2.2.2.2.1)
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 }

lemma measurableSet_outerBinSet {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hG_m : MeasurableSet G_full) (idx : OuterIdx L₁.schedule L₂.schedule) :
    MeasurableSet (OuterBinSet G_full idx) := by
  let X := ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode
  have hz₁_m : Measurable (fun x : X => torusCanonLift x.1.1.2) :=
    measurable_torusCanonLift.comp (measurable_id (α := X)).fst.fst.snd
  have hE₁_m : Measurable (fun x : X => normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) :=
    (measurable_normExpandVel L₁.scale L₁.schedule L₁.multiplier).comp measurable_fst
  have hY₁_m : Measurable (fun x : X => normStableVel L₁.scale L₁.schedule x.1) :=
    (measurable_normStableVel L₁.scale L₁.schedule).comp measurable_fst
  have hx4_m : Measurable (fun x : X => x.2.2.2.2.2) := (measurable_id (α := X)).snd.snd.snd.snd.snd
  have hz₂_m : Measurable (fun x : X => torusCanonLift x.2.2.2.2.2.1) := measurable_torusCanonLift.comp hx4_m.fst
  have hE₂_m : Measurable (fun x : X => x.2.2.2.2.2.2.1) := hx4_m.snd.fst
  have hY₂_m : Measurable (fun x : X => x.2.2.2.2.2.2.2) := hx4_m.snd.snd
  have hm1 : MeasurableSet { x : X | x.1.1.1 = idx.1 } :=
    (measurable_id (α := X)).fst.fst.fst (measurableSet_singleton idx.1)
  have hm2 : MeasurableSet { x : X | x.1.2 = idx.2.1 } :=
    (measurable_id (α := X)).fst.snd (measurableSet_singleton idx.2.1)
  have hm3 : MeasurableSet { x : X | sourceChart L₁.scale L₁.schedule x.1 = idx.2.2.1 } :=
    ((measurable_sourceChart L₁.scale L₁.schedule).comp measurable_fst) (measurableSet_singleton idx.2.2.1)
  have hm4 : MeasurableSet { x : X | x.2.2.2.2.1 = idx.2.2.2.1.val } :=
    ((measurable_id (α := X)).snd.snd.snd.snd.fst) (measurableSet_singleton idx.2.2.2.1.val)
  exact (((((hG_m.inter hm1).inter hm2).inter hm3).inter hm4).inter
    (measurableSet_fwdExpBin L₁.scale L₁.schedule idx.1 _ _ hz₁_m hE₁_m hY₁_m)).inter
    (measurableSet_fwdExpBin L₂.scale L₂.schedule idx.2.2.2.1 _ _ hz₂_m hE₂_m hY₂_m)

/-- Bundled holomorphic disk & Lipschitz bounds for a fixed `idx : OuterIdx L₁.schedule L₂.schedule`. -/
structure OuterBinBounds {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (idx : OuterIdx L₁.schedule L₂.schedule) where
  B_max : ℝ
  C_Y1 : ℝ
  C_w01 : ℝ
  hBmax : 0 ≤ B_max
  hCY1 : 0 ≤ C_Y1
  hCw01 : 0 ≤ C_w01
  r_0 : ℝ
  L_γ₁ : ℝ
  L_G₁ : ℝ
  L_γ₂ : ℝ
  L_G₂ : ℝ
  hr0_pos : 0 < r_0
  hr0_half : r_0 ≤ 1 / 2
  h4Br0 : 4 * (B_max + 1) * r_0 ≤ 1
  hLγ₁ : 0 ≤ L_γ₁
  hLG₁ : 0 ≤ L_G₁
  hLγ₂ : 0 ≤ L_γ₂
  hLG₂ : 0 ≤ L_G₂
  hsrc_bin : ∀ (z₀ E Y : ℝ × ℝ) (χ : ℝ),
    IsScheduleRegular L₁.scale L₁.schedule (idx.1, radianLiftProj z₀) E Y χ →
    (B_orth L₁.multiplier).det * det2 E Y = 1 →
    projCoord idx.2.2.1 Y = 1 →
    ∀ (C₁ : CanonicalStableCurve L₁.scale L₁.schedule idx.1.val z₀ E Y (B_orth L₁.multiplier).det),
    FwdExpWide L₁.scale L₁.schedule idx.1 (idx.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.1 : ℝ) + 1) z₀ E Y →
    let w2_0 : ℝ × ℝ := ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).1) 0,
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).2) 0)
    let b : ℝ := -projCoord idx.2.2.1 w2_0
    |b| ≤ B_max ∧
    ∀ (z₀' E' Y' : ℝ × ℝ) (χ' : ℝ),
      IsScheduleRegular L₁.scale L₁.schedule (idx.1, radianLiftProj z₀') E' Y' χ' →
      (B_orth L₁.multiplier).det * det2 E' Y' = 1 →
      projCoord idx.2.2.1 Y' = 1 →
      ∀ (C₁' : CanonicalStableCurve L₁.scale L₁.schedule idx.1.val z₀' E' Y' (B_orth L₁.multiplier).det),
      FwdExpWide L₁.scale L₁.schedule idx.1 (idx.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.1 : ℝ) + 1) z₀' E' Y' →
      let w2'_0 : ℝ × ℝ := ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁'.Γ 0 s).1) 0,
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁'.Γ 0 s).2) 0)
      let b' : ℝ := -projCoord idx.2.2.1 w2'_0
      norm2 (Y' - Y) ≤ C_Y1 * norm2 (z₀' - z₀) ∧
      norm2 ((w2'_0 + (b' - b) • Y') - w2_0) ≤ C_w01 * norm2 (z₀' - z₀)
  hholo₁ : ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
      (hreg : IsScheduleRegular L₁.scale L₁.schedule (idx.1, radianLiftProj z_lift) E Y χ)
      (hbr : (B_orth L₁.multiplier).det * det2 E Y = 1)
      (C₁ : CanonicalStableCurve L₁.scale L₁.schedule idx.1.val z_lift E Y (B_orth L₁.multiplier).det),
      FwdExpWide L₁.scale L₁.schedule idx.1 (idx.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.1 : ℝ) + 1) z_lift E Y →
      ∀ (b : ℝ), |b| ≤ B_max →
      let D := mkRegularOrbitData L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero) rfl hreg hbr
      DifferentiableOn ℂ (fun ζ => D.Γ_C 0 (projParam b ζ)) (ball (0 : ℂ) r_0) ∧
      DifferentiableOn ℂ (projShearSeriesC (B_orth L₁.multiplier) D b) (ball (0 : ℂ) r_0) ∧
      (∀ s ∈ Ioo (-r_0) r_0,
        D.Γ_C 0 (projParam b (s : ℂ)) = toC2 (C₁.Γ 0 (projParamR b s)) ∧
        projShearSeriesC (B_orth L₁.multiplier) D b (s : ℂ) =
          (((1 - b * s) ^ 4 * curveShearSeries (B_orth L₁.multiplier) C₁ (projParamR b s) : ℝ) : ℂ))
  hholo₁_lip : ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
      (hreg : IsScheduleRegular L₁.scale L₁.schedule (idx.1, radianLiftProj z_lift) E Y χ)
      (hbr : (B_orth L₁.multiplier).det * det2 E Y = 1)
      (C₁ : CanonicalStableCurve L₁.scale L₁.schedule idx.1.val z_lift E Y (B_orth L₁.multiplier).det),
      FwdExpWide L₁.scale L₁.schedule idx.1 (idx.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.1 : ℝ) + 1) z_lift E Y →
      ∀ (b : ℝ), |b| ≤ B_max →
      ∀ (z_lift' E' Y' : ℝ × ℝ) (χ' : ℝ)
        (hreg' : IsScheduleRegular L₁.scale L₁.schedule (idx.1, radianLiftProj z_lift') E' Y' χ')
        (hbr' : (B_orth L₁.multiplier).det * det2 E' Y' = 1)
        (C₁' : CanonicalStableCurve L₁.scale L₁.schedule idx.1.val z_lift' E' Y' (B_orth L₁.multiplier).det),
        FwdExpWide L₁.scale L₁.schedule idx.1 (idx.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.1 : ℝ) + 1) z_lift' E' Y' →
        ∀ (b' : ℝ), |b'| ≤ B_max →
        ∀ (Δ_scale : ℝ), 0 < Δ_scale →
        norm2 (z_lift' - z_lift) ≤ Δ_scale →
        norm2 (Y' - Y) ≤ C_Y1 * Δ_scale →
        norm2 ((((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁'.Γ 0 s).1) 0,
            (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁'.Γ 0 s).2) 0) + (b' - b) • Y') -
          ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).1) 0,
            (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).2) 0)) ≤ C_w01 * Δ_scale →
        let D := mkRegularOrbitData L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero) rfl hreg hbr
        let D' := mkRegularOrbitData L₁.scale_pos (by rw [det_B_orth]; exact L₁.multiplier_ne_zero) rfl hreg' hbr'
        ∀ ζ ∈ ball (0 : ℂ) r_0,
          ‖D'.Γ_C 0 (projParam b' ζ) - D.Γ_C 0 (projParam b ζ)‖ ≤ L_γ₁ * Δ_scale ∧
          ‖projShearSeriesC (B_orth L₁.multiplier) D' b' ζ - projShearSeriesC (B_orth L₁.multiplier) D b ζ‖ ≤ L_G₁ * Δ_scale
  hholo₂ : ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
      (hreg : IsScheduleRegular L₂.scale L₂.schedule (idx.2.2.2.1, radianLiftProj z_lift) E Y χ)
      (hbr : (B_orth L₂.multiplier).det * det2 E Y = 1)
      (C₂ : CanonicalStableCurve L₂.scale L₂.schedule idx.2.2.2.1.val z_lift E Y (B_orth L₂.multiplier).det),
      FwdExpWide L₂.scale L₂.schedule idx.2.2.2.1 (idx.2.2.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.2.2 : ℝ) + 1) z_lift E Y →
      ∀ (b : ℝ), |b| ≤ B_max →
      let D := mkRegularOrbitData L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero) rfl hreg hbr
      DifferentiableOn ℂ (fun ζ => D.Γ_C 0 (projParam b ζ)) (ball (0 : ℂ) r_0) ∧
      DifferentiableOn ℂ (projShearSeriesC (B_orth L₂.multiplier) D b) (ball (0 : ℂ) r_0) ∧
      (∀ s ∈ Ioo (-r_0) r_0,
        D.Γ_C 0 (projParam b (s : ℂ)) = toC2 (C₂.Γ 0 (projParamR b s)) ∧
        projShearSeriesC (B_orth L₂.multiplier) D b (s : ℂ) =
          (((1 - b * s) ^ 4 * curveShearSeries (B_orth L₂.multiplier) C₂ (projParamR b s) : ℝ) : ℂ))
  hholo₂_lip : ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
      (hreg : IsScheduleRegular L₂.scale L₂.schedule (idx.2.2.2.1, radianLiftProj z_lift) E Y χ)
      (hbr : (B_orth L₂.multiplier).det * det2 E Y = 1)
      (C₂ : CanonicalStableCurve L₂.scale L₂.schedule idx.2.2.2.1.val z_lift E Y (B_orth L₂.multiplier).det),
      FwdExpWide L₂.scale L₂.schedule idx.2.2.2.1 (idx.2.2.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.2.2 : ℝ) + 1) z_lift E Y →
      ∀ (b : ℝ), |b| ≤ B_max →
      ∀ (z_lift' E' Y' : ℝ × ℝ) (χ' : ℝ)
        (hreg' : IsScheduleRegular L₂.scale L₂.schedule (idx.2.2.2.1, radianLiftProj z_lift') E' Y' χ')
        (hbr' : (B_orth L₂.multiplier).det * det2 E' Y' = 1)
        (C₂' : CanonicalStableCurve L₂.scale L₂.schedule idx.2.2.2.1.val z_lift' E' Y' (B_orth L₂.multiplier).det),
        FwdExpWide L₂.scale L₂.schedule idx.2.2.2.1 (idx.2.2.2.2.2.2.1.1 : ℝ) ((idx.2.2.2.2.2.2.2 : ℝ) + 1) z_lift' E' Y' →
        ∀ (b' : ℝ), |b'| ≤ B_max →
        ∀ (Δ_scale : ℝ), 0 < Δ_scale →
        norm2 (z_lift' - z_lift) ≤ Δ_scale →
        norm2 (Y' - Y) ≤ 1 * Δ_scale →
        norm2 ((((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂'.Γ 0 s).1) 0,
            (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂'.Γ 0 s).2) 0) + (b' - b) • Y') -
          ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).1) 0,
            (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).2) 0)) ≤ (1 / 2 + B_max) * Δ_scale →
        let D := mkRegularOrbitData L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero) rfl hreg hbr
        let D' := mkRegularOrbitData L₂.scale_pos (by rw [det_B_orth]; exact L₂.multiplier_ne_zero) rfl hreg' hbr'
        ∀ ζ ∈ ball (0 : ℂ) r_0,
          ‖D'.Γ_C 0 (projParam b' ζ) - D.Γ_C 0 (projParam b ζ)‖ ≤ L_γ₂ * Δ_scale ∧
          ‖projShearSeriesC (B_orth L₂.multiplier) D' b' ζ - projShearSeriesC (B_orth L₂.multiplier) D b ζ‖ ≤ L_G₂ * Δ_scale

def mkOuterBinBounds {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (idx : OuterIdx L₁.schedule L₂.schedule) :
    OuterBinBounds L₁ L₂ idx :=
  let hχ₁ : (0 : ℝ) < (idx.2.2.2.2.1.1 : ℝ) := Rat.cast_pos.mpr idx.2.2.2.2.1.2
  let hKf1 : (1 : ℝ) ≤ (idx.2.2.2.2.2.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) idx.2.2.2.2.2.1]
  let hχ₂ : (0 : ℝ) < (idx.2.2.2.2.2.2.1.1 : ℝ) := Rat.cast_pos.mpr idx.2.2.2.2.2.2.1.2
  let hKf2 : (1 : ℝ) ≤ (idx.2.2.2.2.2.2.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) idx.2.2.2.2.2.2.2]
  let hsrc := source_proj_vel_and_w2_lip_of_bin (A_hi := max 1 L₁.scale) (a := L₁.multiplier) idx.1 idx.2.2.1
    L₁.scale_pos (le_max_right _ _) (le_max_left _ _) L₁.multiplier_ne_zero hχ₁ hKf1
  let B_max := hsrc.choose
  let C_Y1 := hsrc.choose_spec.choose
  let C_w01 := hsrc.choose_spec.choose_spec.choose
  let hBmax := hsrc.choose_spec.choose_spec.choose_spec.1
  let hCY1 := hsrc.choose_spec.choose_spec.choose_spec.2.1
  let hCw01 := hsrc.choose_spec.choose_spec.choose_spec.2.2.1
  let hh1 := proj_curve_and_shear_holo_lip (A_hi := max 1 L₁.scale) (a := L₁.multiplier) idx.1
    L₁.scale_pos (le_max_right _ _) (le_max_left _ _) L₁.multiplier_ne_zero hχ₁ hKf1 hBmax hCY1 hCw01
  let hh1_p := hh1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let hh2 := proj_curve_and_shear_holo_lip (A_hi := max 1 L₂.scale) (a := L₂.multiplier) idx.2.2.2.1
    L₂.scale_pos (le_max_right _ _) (le_max_left _ _) L₂.multiplier_ne_zero hχ₂ hKf2 hBmax
    zero_le_one (by linarith only [hBmax] : (0 : ℝ) ≤ 1 / 2 + B_max)
  let hh2_p := hh2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  { B_max := B_max, C_Y1 := C_Y1, C_w01 := C_w01
    hBmax := hBmax, hCY1 := hCY1, hCw01 := hCw01
    r_0 := min hh1.choose hh2.choose
    L_γ₁ := hh1.choose_spec.choose_spec.choose_spec.choose
    L_G₁ := hh1.choose_spec.choose_spec.choose_spec.choose_spec.choose
    L_γ₂ := hh2.choose_spec.choose_spec.choose_spec.choose
    L_G₂ := hh2.choose_spec.choose_spec.choose_spec.choose_spec.choose
    hr0_pos := lt_min hh1_p.1 hh2_p.1
    hr0_half := (min_le_left _ _).trans hh1_p.2.1
    h4Br0 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith only [hBmax])).trans hh1_p.2.2.1
    hLγ₁ := hh1_p.2.2.2.2.2.1, hLG₁ := hh1_p.2.2.2.2.2.2.1
    hLγ₂ := hh2_p.2.2.2.2.2.1, hLG₂ := hh2_p.2.2.2.2.2.2.1
    hsrc_bin := hsrc.choose_spec.choose_spec.choose_spec.2.2.2
    hholo₁ := fun z E Y χ hreg hbr C₁ hEY b hb => by
      have h := hh1_p.2.2.2.2.2.2.2.1 z E Y χ hreg hbr C₁ hEY b hb
      exact ⟨h.1.mono (ball_subset_ball (min_le_left _ _)), h.2.1.mono (ball_subset_ball (min_le_left _ _)),
        fun s hs => h.2.2.2 s (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs)⟩
    hholo₁_lip := fun z E Y χ hreg hbr C₁ hEY b hb z' E' Y' χ' hreg' hbr' C₁' hEY' b' hb' Δ hΔ hz hY hw ζ hζ =>
      hh1_p.2.2.2.2.2.2.2.2 z E Y χ hreg hbr C₁ hEY b hb z' E' Y' χ' hreg' hbr' C₁' hEY' b' hb' Δ hΔ hz hY hw ζ
        (ball_subset_ball (min_le_left _ _) hζ)
    hholo₂ := fun z E Y χ hreg hbr C₂ hEY b hb => by
      have h := hh2_p.2.2.2.2.2.2.2.1 z E Y χ hreg hbr C₂ hEY b hb
      exact ⟨h.1.mono (ball_subset_ball (min_le_right _ _)), h.2.1.mono (ball_subset_ball (min_le_right _ _)),
        fun s hs => h.2.2.2 s (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hs)⟩
    hholo₂_lip := fun z E Y χ hreg hbr C₂ hEY b hb z' E' Y' χ' hreg' hbr' C₂' hEY' b' hb' Δ hΔ hz hY hw ζ hζ =>
      hh2_p.2.2.2.2.2.2.2.2 z E Y χ hreg hbr C₂ hEY b hb z' E' Y' χ' hreg' hbr' C₂' hEY' b' hb' Δ hΔ hz hY hw ζ
        (ball_subset_ball (min_le_right _ _) hζ) }

/-! ### 3. Inner bin definition, measurability (Carathéodory + Tonelli), and coverage -/

private lemma measurableSet_pastExpBound {Ω : Type*} [MeasurableSpace Ω]
    (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (K_p rate : ℝ)
    {z_f v_f : Ω → ℝ × ℝ} (hz : Measurable z_f) (hv : Measurable v_f) :
    MeasurableSet { ω : Ω | ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ (z_f ω) (v_f ω) l) ≤ K_p * Real.exp (rate * (l : ℝ)) } := by
  have heq : { ω : Ω | ∀ l : ℕ, norm2 (scheduleVecPast A d i₀ (z_f ω) (v_f ω) l) ≤ K_p * Real.exp (rate * (l : ℝ)) } =
      ⋂ l : ℕ, { ω : Ω | norm2 (scheduleVecPast A d i₀ (z_f ω) (v_f ω) l) ≤ K_p * Real.exp (rate * (l : ℝ)) } := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun l =>
    measurableSet_le ((continuous_norm2_scheduleVecPast A d i₀ l).measurable.comp (hz.prodMk hv)) measurable_const

/-- Explicit jointly Borel-measurable good-parameter set `InnerGoodPair` for an inner bin. -/
def InnerGoodPair {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    (G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode))
    (idx : OuterIdx L₁.schedule L₂.schedule) (r_1 K_p : ℝ) :
    Set ((((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ) :=
  { p |
    let x := p.1; let s := p.2
    let b := projParamB L₁.scale L₁.schedule x.1
    let t := projParamR b s
    let α := (1 - b * s) ^ 2
    let c₁ := normCrossingCode L₁ x.1
    let γ_s := curve0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val) (torusCanonLift x.1.1.2)
      (normStableVel L₁.scale L₁.schedule x.1) t
    let y₁_s := α⁻¹ • vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val) (torusCanonLift x.1.1.2)
      (normStableVel L₁.scale L₁.schedule x.1) t
    let e₁_s := α • (stableShiftRaw γ t c₁).2.2.2.2.2.1
    let η_s := curve0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val) (torusCanonLift x.2.2.2.2.2.1)
      x.2.2.2.2.2.2.2 t
    let y₂_s := α⁻¹ • vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val) (torusCanonLift x.2.2.2.2.2.1)
      x.2.2.2.2.2.2.2 t
    let e₂_s := α • (stableShiftRaw γ t x.2).2.2.2.2.2.1
    let G₁_t := if x ∈ G_full then curveShearSeriesRaw L₁ c₁ t else 0
    let G₂_t := if x ∈ G_full then curveShearSeriesRaw L₂ x.2 t else 0
    s ∈ Ioo (-r_1) r_1 ∧
    IsRegCode γ (stableShiftRaw γ t c₁) ∧
    IsRegCode γ (stableShiftRaw γ t x.2) ∧
    (∀ l : ℕ, norm2 (scheduleVecPast L₁.scale L₁.schedule idx.1.val γ_s e₁_s l) ≤
      K_p * Real.exp (-(999 / 1000) * (idx.2.2.2.2.1.1 : ℝ) * (l : ℝ))) ∧
    (∀ l : ℕ, norm2 (scheduleVecPast L₁.scale L₁.schedule idx.1.val γ_s y₁_s l) ≤
      K_p * Real.exp ((1001 / 1000) * (idx.2.2.2.2.1.1 : ℝ) * (l : ℝ))) ∧
    (∀ l : ℕ, norm2 (scheduleVecPast L₂.scale L₂.schedule idx.2.2.2.1.val η_s e₂_s l) ≤
      K_p * Real.exp (-(999 / 1000) * (idx.2.2.2.2.2.2.1.1 : ℝ) * (l : ℝ))) ∧
    (∀ l : ℕ, norm2 (scheduleVecPast L₂.scale L₂.schedule idx.2.2.2.1.val η_s y₂_s l) ≤
      K_p * Real.exp ((1001 / 1000) * (idx.2.2.2.2.2.2.1.1 : ℝ) * (l : ℝ))) ∧
    orthShearDiff γ (c₁, x.2) t + G₂_t - G₁_t = (poly4Of L₁ L₂ x).eval t }

/-- Explicit Borel-measurable inner bin `InnerBinSet G_full idx r_0 k_r k_η m_p`. -/
def InnerBinSet {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    (G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode))
    (idx : OuterIdx L₁.schedule L₂.schedule) (r_0 : ℝ) (k_r k_η m_p : ℕ) :
    Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
  let r_1 : ℝ := r_0 / (5 * ((k_r : ℝ) + 1))
  let η_y : ℝ := 1 / ((k_η : ℝ) + 1)
  let K_p : ℝ := (m_p : ℝ) + 1
  OuterBinSet G_full idx ∩
    { x | ∀ q : ℚ, (q : ℝ) ∈ Ioo (-r_1) r_1 →
      let b := projParamB L₁.scale L₁.schedule x.1
      let α := (1 - b * (q : ℝ)) ^ 2
      let t := projParamR b (q : ℝ)
      η_y ≤ norm2 (α⁻¹ • vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val)
        (torusCanonLift x.1.1.2) (normStableVel L₁.scale L₁.schedule x.1) t) ∧
      η_y ≤ norm2 (α⁻¹ • vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val)
        (torusCanonLift x.2.2.2.2.2.1) x.2.2.2.2.2.2.2 t) } ∩
    { x | volume (Ioo (-r_1) r_1 \ { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p }) ≤
      ENNReal.ofReal (r_1 / 15) }

lemma measurableSet_innerGoodPair {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    {G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hG_m : MeasurableSet G_full) (hG_sub : ∀ x ∈ G_full, IsFullGood C x)
    (idx : OuterIdx L₁.schedule L₂.schedule) (r_1 K_p : ℝ) :
    MeasurableSet (InnerGoodPair G_full idx r_1 K_p) := by
  let X := ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode
  have hb_m : Measurable (fun p : X × ℝ => projParamB L₁.scale L₁.schedule p.1.1) :=
    (measurable_projParamB L₁.scale L₁.schedule).comp (measurable_id (α := X × ℝ)).fst.fst
  have ht_m : Measurable (fun p : X × ℝ => projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2) :=
    measurable_snd.div (measurable_const.sub (hb_m.mul measurable_snd))
  have hα_m : Measurable (fun p : X × ℝ => (1 - projParamB L₁.scale L₁.schedule p.1.1 * p.2) ^ 2) :=
    (measurable_const.sub (hb_m.mul measurable_snd)).pow_const 2
  have hc₁_m : Measurable (fun p : X × ℝ => normCrossingCode L₁ p.1.1) :=
    (measurable_normCrossingCode L₁).comp (measurable_id (α := X × ℝ)).fst.fst
  have hc₂_m : Measurable (fun p : X × ℝ => p.1.2) := (measurable_id (α := X × ℝ)).fst.snd
  have hz₁_m : Measurable (fun p : X × ℝ => torusCanonLift p.1.1.1.2) :=
    measurable_torusCanonLift.comp (measurable_id (α := X × ℝ)).fst.fst.fst.snd
  have hY₁_m : Measurable (fun p : X × ℝ => normStableVel L₁.scale L₁.schedule p.1.1) :=
    (measurable_normStableVel L₁.scale L₁.schedule).comp (measurable_id (α := X × ℝ)).fst.fst
  have hx4_m : Measurable (fun p : X × ℝ => p.1.2.2.2.2.2) :=
    (measurable_id (α := X × ℝ)).fst.snd.snd.snd.snd.snd
  have hz₂_m : Measurable (fun p : X × ℝ => torusCanonLift p.1.2.2.2.2.2.1) :=
    measurable_torusCanonLift.comp hx4_m.fst
  have hY₂_m : Measurable (fun p : X × ℝ => p.1.2.2.2.2.2.2.2) := hx4_m.snd.snd
  have hsh₁_m : Measurable (fun p : X × ℝ =>
      stableShiftRaw γ (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2) (normCrossingCode L₁ p.1.1)) :=
    (measurable_stableShiftRaw γ).comp (ht_m.prodMk hc₁_m)
  have hsh₂_m : Measurable (fun p : X × ℝ =>
      stableShiftRaw γ (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2) p.1.2) :=
    (measurable_stableShiftRaw γ).comp (ht_m.prodMk hc₂_m)
  have harg₁_m : Measurable (fun p : X × ℝ =>
      (L₁.scale, torusCanonLift p.1.1.1.2, normStableVel L₁.scale L₁.schedule p.1.1,
        projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2)) :=
    measurable_const.prodMk (hz₁_m.prodMk (hY₁_m.prodMk ht_m))
  have harg₂_m : Measurable (fun p : X × ℝ =>
      (L₂.scale, torusCanonLift p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2.2,
        projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2)) :=
    measurable_const.prodMk (hz₂_m.prodMk (hY₂_m.prodMk ht_m))
  have hγ_m : Measurable (fun p : X × ℝ =>
      curve0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val) (torusCanonLift p.1.1.1.2)
        (normStableVel L₁.scale L₁.schedule p.1.1) (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2)) := by
    convert (measurable_curve0Raw_1d2 L₁.schedule idx.1).comp harg₁_m using 1; funext p; rfl
  have hv₁_m : Measurable (fun p : X × ℝ =>
      vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val) (torusCanonLift p.1.1.1.2)
        (normStableVel L₁.scale L₁.schedule p.1.1) (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2)) := by
    convert (measurable_vel0Raw_1d2 L₁.schedule idx.1).comp harg₁_m using 1; funext p; rfl
  have hη_m : Measurable (fun p : X × ℝ =>
      curve0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val) (torusCanonLift p.1.2.2.2.2.2.1)
        p.1.2.2.2.2.2.2.2 (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2)) := by
    convert (measurable_curve0Raw_1d2 L₂.schedule idx.2.2.2.1).comp harg₂_m using 1; funext p; rfl
  have hv₂_m : Measurable (fun p : X × ℝ =>
      vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val) (torusCanonLift p.1.2.2.2.2.2.1)
        p.1.2.2.2.2.2.2.2 (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2)) := by
    convert (measurable_vel0Raw_1d2 L₂.schedule idx.2.2.2.1).comp harg₂_m using 1; funext p; rfl
  have hG₁_joint : Measurable (fun q : X × ℝ =>
      if q.1 ∈ G_full then curveShearSeriesRaw L₁ (normCrossingCode L₁ q.1.1) q.2 else 0) := by
    let F₁ : X → ℝ → ℝ := fun x t => if x ∈ G_full then curveShearSeriesRaw L₁ (normCrossingCode L₁ x.1) t else 0
    have hF₁ : Measurable (Function.uncurry F₁) := by
      refine measurable_uncurry_of_caratheodory
        (fun t => Measurable.ite hG_m ((measurable_curveShearSeriesRaw L₁ t).comp
          ((measurable_normCrossingCode L₁).comp measurable_fst)) measurable_const) (fun x => ?_)
      dsimp only [F₁]
      by_cases hx : x ∈ G_full
      · simp only [hx, ↓reduceIte]
        obtain ⟨X₁, _, χ₁_x, _, hreg₁, _, hL₁, _, henc₁, _⟩ := (hG_sub x hx).2.1
        have heq : (fun t => curveShearSeriesRaw L₁ (normCrossingCode L₁ x.1) t) =
            curveShearSeries (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) := funext fun t => by
          rw [← henc₁, ← hL₁]; exact curveShearSeriesRaw_eq hreg₁ (mkCurveB X₁ hreg₁) t
        rw [heq]; exact continuousOn_univ.mp (analyticOnNhd_curveShearSeries_mkCurveB X₁ hreg₁).continuousOn
      · simp only [hx, ↓reduceIte]; exact continuous_const
    exact hF₁
  have hG₂_joint : Measurable (fun q : X × ℝ =>
      if q.1 ∈ G_full then curveShearSeriesRaw L₂ q.1.2 q.2 else 0) := by
    let F₂ : X → ℝ → ℝ := fun x t => if x ∈ G_full then curveShearSeriesRaw L₂ x.2 t else 0
    have hF₂ : Measurable (Function.uncurry F₂) := by
      refine measurable_uncurry_of_caratheodory
        (fun t => Measurable.ite hG_m ((measurable_curveShearSeriesRaw L₂ t).comp measurable_snd) measurable_const)
        (fun x => ?_)
      dsimp only [F₂]
      by_cases hx : x ∈ G_full
      · simp only [hx, ↓reduceIte]
        obtain ⟨_, X₂, _, χ₂_x, _, hreg₂, _, hL₂, _, henc₂, _⟩ := (hG_sub x hx).2.1
        have heq : (fun t => curveShearSeriesRaw L₂ x.2 t) =
            curveShearSeries (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) := funext fun t => by
          rw [← henc₂, ← hL₂]; exact curveShearSeriesRaw_eq hreg₂ (mkCurveB X₂ hreg₂) t
        rw [heq]; exact continuousOn_univ.mp (analyticOnNhd_curveShearSeries_mkCurveB X₂ hreg₂).continuousOn
      · simp only [hx, ↓reduceIte]; exact continuous_const
    exact hF₂
  have hm_Ioo : MeasurableSet { p : X × ℝ | p.2 ∈ Ioo (-r_1) r_1 } := measurable_snd measurableSet_Ioo
  have hm_r1 : MeasurableSet { p : X × ℝ | IsRegCode γ (stableShiftRaw γ (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2) (normCrossingCode L₁ p.1.1)) } :=
    hsh₁_m (measurableSet_isRegCode γ)
  have hm_r2 : MeasurableSet { p : X × ℝ | IsRegCode γ (stableShiftRaw γ (projParamR (projParamB L₁.scale L₁.schedule p.1.1) p.2) p.1.2) } :=
    hsh₂_m (measurableSet_isRegCode γ)
  have hm_p1 := measurableSet_pastExpBound L₁.scale L₁.schedule idx.1.val K_p (-(999 / 1000) * (idx.2.2.2.2.1.1 : ℝ))
    hγ_m (hα_m.smul hsh₁_m.snd.snd.snd.snd.snd.fst)
  have hm_p2 := measurableSet_pastExpBound L₁.scale L₁.schedule idx.1.val K_p ((1001 / 1000) * (idx.2.2.2.2.1.1 : ℝ))
    hγ_m (hα_m.inv.smul hv₁_m)
  have hm_p3 := measurableSet_pastExpBound L₂.scale L₂.schedule idx.2.2.2.1.val K_p (-(999 / 1000) * (idx.2.2.2.2.2.2.1.1 : ℝ))
    hη_m (hα_m.smul hsh₂_m.snd.snd.snd.snd.snd.fst)
  have hm_p4 := measurableSet_pastExpBound L₂.scale L₂.schedule idx.2.2.2.1.val K_p ((1001 / 1000) * (idx.2.2.2.2.2.2.1.1 : ℝ))
    hη_m (hα_m.inv.smul hv₂_m)
  have hm_eq := measurableSet_eq_fun
    ((((measurable_orthShearDiff γ).comp ((hc₁_m.prodMk hc₂_m).prodMk ht_m)).add
      (hG₂_joint.comp (measurable_fst.prodMk ht_m))).sub (hG₁_joint.comp (measurable_fst.prodMk ht_m)))
    ((measurable_poly4Of_eval L₁ L₂).comp (measurable_fst.prodMk ht_m))
  have hall_m := ((((((hm_Ioo.inter hm_r1).inter hm_r2).inter hm_p1).inter hm_p2).inter hm_p3).inter hm_p4).inter hm_eq
  convert hall_m using 1
  ext p
  simp only [InnerGoodPair, mem_inter_iff, and_assoc]
  rfl

lemma measurableSet_innerBin {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    {G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hG_m : MeasurableSet G_full) (hG_sub : ∀ x ∈ G_full, IsFullGood C x)
    (idx : OuterIdx L₁.schedule L₂.schedule) (r_0 : ℝ) (k_r k_η m_p : ℕ) :
    MeasurableSet (InnerBinSet G_full idx r_0 k_r k_η m_p) := by
  let X := ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode
  let r_1 : ℝ := r_0 / (5 * ((k_r : ℝ) + 1))
  let η_y : ℝ := 1 / ((k_η : ℝ) + 1)
  let K_p : ℝ := (m_p : ℝ) + 1
  have hn2_m : Measurable norm2 :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hm_vel : MeasurableSet { x : X | ∀ q : ℚ, (q : ℝ) ∈ Ioo (-r_1) r_1 →
      let b := projParamB L₁.scale L₁.schedule x.1
      let α := (1 - b * (q : ℝ)) ^ 2
      let t := projParamR b (q : ℝ)
      η_y ≤ norm2 (α⁻¹ • vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val)
        (torusCanonLift x.1.1.2) (normStableVel L₁.scale L₁.schedule x.1) t) ∧
      η_y ≤ norm2 (α⁻¹ • vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val)
        (torusCanonLift x.2.2.2.2.2.1) x.2.2.2.2.2.2.2 t) } := by
    have heq : { x : X | ∀ q : ℚ, (q : ℝ) ∈ Ioo (-r_1) r_1 →
          let b := projParamB L₁.scale L₁.schedule x.1
          let α := (1 - b * (q : ℝ)) ^ 2
          let t := projParamR b (q : ℝ)
          η_y ≤ norm2 (α⁻¹ • vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val)
            (torusCanonLift x.1.1.2) (normStableVel L₁.scale L₁.schedule x.1) t) ∧
          η_y ≤ norm2 (α⁻¹ • vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val)
            (torusCanonLift x.2.2.2.2.2.1) x.2.2.2.2.2.2.2 t) } =
        ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ∈ Ioo (-r_1) r_1),
        ({ x : X | η_y ≤ norm2 (((1 - projParamB L₁.scale L₁.schedule x.1 * (q : ℝ)) ^ 2)⁻¹ •
          vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val)
            (torusCanonLift x.1.1.2) (normStableVel L₁.scale L₁.schedule x.1)
            (projParamR (projParamB L₁.scale L₁.schedule x.1) (q : ℝ))) } ∩
         { x : X | η_y ≤ norm2 (((1 - projParamB L₁.scale L₁.schedule x.1 * (q : ℝ)) ^ 2)⁻¹ •
          vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val)
            (torusCanonLift x.2.2.2.2.2.1) x.2.2.2.2.2.2.2
            (projParamR (projParamB L₁.scale L₁.schedule x.1) (q : ℝ))) }) := by
      ext x; simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
    rw [heq]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    have hb_m : Measurable (fun x : X => projParamB L₁.scale L₁.schedule x.1) :=
      (measurable_projParamB L₁.scale L₁.schedule).comp measurable_fst
    have hαi_m : Measurable (fun x : X => ((1 - projParamB L₁.scale L₁.schedule x.1 * (q : ℝ)) ^ 2)⁻¹) :=
      ((measurable_const.sub (hb_m.mul measurable_const)).pow_const 2).inv
    have ht_m : Measurable (fun x : X => projParamR (projParamB L₁.scale L₁.schedule x.1) (q : ℝ)) :=
      measurable_const.div (measurable_const.sub (hb_m.mul measurable_const))
    have hz₁_m : Measurable (fun x : X => torusCanonLift x.1.1.2) :=
      measurable_torusCanonLift.comp (measurable_id (α := X)).fst.fst.snd
    have hY₁_m : Measurable (fun x : X => normStableVel L₁.scale L₁.schedule x.1) :=
      (measurable_normStableVel L₁.scale L₁.schedule).comp measurable_fst
    have hx4_m : Measurable (fun x : X => x.2.2.2.2.2) := (measurable_id (α := X)).snd.snd.snd.snd.snd
    have hz₂_m : Measurable (fun x : X => torusCanonLift x.2.2.2.2.2.1) := measurable_torusCanonLift.comp hx4_m.fst
    have hY₂_m : Measurable (fun x : X => x.2.2.2.2.2.2.2) := hx4_m.snd.snd
    have hv₁_m : Measurable (fun x : X =>
        vel0Raw (scheduleKickSeq L₁.scale L₁.schedule idx.1.val) (torusCanonLift x.1.1.2)
          (normStableVel L₁.scale L₁.schedule x.1) (projParamR (projParamB L₁.scale L₁.schedule x.1) (q : ℝ))) := by
      convert (measurable_vel0Raw_1d2 L₁.schedule idx.1).comp
        (measurable_const.prodMk (hz₁_m.prodMk (hY₁_m.prodMk ht_m))) using 1; funext x; rfl
    have hv₂_m : Measurable (fun x : X =>
        vel0Raw (scheduleKickSeq L₂.scale L₂.schedule idx.2.2.2.1.val) (torusCanonLift x.2.2.2.2.2.1)
          x.2.2.2.2.2.2.2 (projParamR (projParamB L₁.scale L₁.schedule x.1) (q : ℝ))) := by
      convert (measurable_vel0Raw_1d2 L₂.schedule idx.2.2.2.1).comp
        (measurable_const.prodMk (hz₂_m.prodMk (hY₂_m.prodMk ht_m))) using 1; funext x; rfl
    exact (measurableSet_le measurable_const (hn2_m.comp (hαi_m.smul hv₁_m))).inter
      (measurableSet_le measurable_const (hn2_m.comp (hαi_m.smul hv₂_m)))
  have hm_vol : MeasurableSet { x : X | volume (Ioo (-r_1) r_1 \ { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p }) ≤
      ENNReal.ofReal (r_1 / 15) } := by
    have hGP_m := measurableSet_innerGoodPair hG_m hG_sub idx r_1 K_p
    have hind_m : Measurable (fun p : X × ℝ => (InnerGoodPair G_full idx r_1 K_p)ᶜ.indicator (1 : X × ℝ → ℝ≥0∞) p) :=
      measurable_const.indicator hGP_m.compl
    have hint_m : Measurable (fun x : X =>
        ∫⁻ s in Ioo (-r_1) r_1, (InnerGoodPair G_full idx r_1 K_p)ᶜ.indicator (1 : X × ℝ → ℝ≥0∞) (x, s) ∂volume) :=
      hind_m.lintegral_prod_right' (ν := volume.restrict (Ioo (-r_1) r_1))
    have heq_f : (fun x : X => volume (Ioo (-r_1) r_1 \ { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p })) =
        fun x : X => ∫⁻ s in Ioo (-r_1) r_1,
          (InnerGoodPair G_full idx r_1 K_p)ᶜ.indicator (1 : X × ℝ → ℝ≥0∞) (x, s) ∂volume := funext fun x => by
      have hsec_m : MeasurableSet { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p } :=
        hGP_m.preimage (measurable_const.prodMk measurable_id)
      have hind_eq : (fun s : ℝ => (InnerGoodPair G_full idx r_1 K_p)ᶜ.indicator (1 : X × ℝ → ℝ≥0∞) (x, s)) =
          ({ s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p }ᶜ).indicator (1 : ℝ → ℝ≥0∞) := by
        funext s; by_cases h : (x, s) ∈ InnerGoodPair G_full idx r_1 K_p <;> simp [indicator, h]
      rw [hind_eq, lintegral_indicator_one hsec_m.compl, Measure.restrict_apply hsec_m.compl]
      congr 1; ext s; simp [and_comm]
    have hset : { x : X | volume (Ioo (-r_1) r_1 \ { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 K_p }) ≤
          ENNReal.ofReal (r_1 / 15) } =
        { x : X | (∫⁻ s in Ioo (-r_1) r_1,
          (InnerGoodPair G_full idx r_1 K_p)ᶜ.indicator (1 : X × ℝ → ℝ≥0∞) (x, s) ∂volume) ≤
          ENNReal.ofReal (r_1 / 15) } := by
      ext x; simp only [mem_ofPred_eq]; rw [congrFun heq_f x]
    rw [hset]; exact measurableSet_le hint_m measurable_const
  exact ((measurableSet_outerBinSet hG_m idx).inter hm_vel).inter hm_vol

lemma exists_innerBin_mem {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {F : FixedLabelMatchLaw γ L₁ L₂} {C : CompensatedMatchLaw γ L₁ L₂ F}
    {G_full : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)}
    (hG_m : MeasurableSet G_full) (hG_sub : ∀ x ∈ G_full, IsFullGood C x)
    {idx : OuterIdx L₁.schedule L₂.schedule} (O : OuterBinBounds L₁ L₂ idx)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ OuterBinSet G_full idx) :
    ∃ (k_r k_η m_p : ℕ), x ∈ InnerBinSet G_full idx O.r_0 k_r k_η m_p := by
  let i₁ := idx.1; let k₁ := idx.2.2.1; let i₂ := idx.2.2.2.1
  let χ₁ : ℝ := (idx.2.2.2.2.1.1 : ℝ); let K_f1 : ℝ := (idx.2.2.2.2.2.1 : ℝ) + 1
  let χ₂ : ℝ := (idx.2.2.2.2.2.2.1.1 : ℝ); let K_f2 : ℝ := (idx.2.2.2.2.2.2.2 : ℝ) + 1
  have hχ₁ : 0 < χ₁ := Rat.cast_pos.mpr idx.2.2.2.2.1.2
  have hKf1 : 1 ≤ K_f1 := by dsimp [K_f1]; linarith [Nat.cast_nonneg (α := ℝ) idx.2.2.2.2.2.1]
  have hχ₂ : 0 < χ₂ := Rat.cast_pos.mpr idx.2.2.2.2.2.2.1.2
  have hKf2 : 1 ≤ K_f2 := by dsimp [K_f2]; linarith [Nat.cast_nonneg (α := ℝ) idx.2.2.2.2.2.2.2]
  have ⟨⟨⟨⟨⟨⟨hxG, hi₁⟩, _⟩, hk₁⟩, hi₂⟩, hfwd₁⟩, hfwd₂⟩ := hx
  have hg := hG_sub x hxG
  obtain ⟨hbr₁, hbr₂, χ₁_x, χ₂_x, hreg₁_x, hreg₂_x⟩ := extract_fullGood_coords hg hi₁ hi₂
  have hB₁_ne : (B_orth L₁.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L₁.multiplier_ne_zero
  have hB₂_ne : (B_orth L₂.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L₂.multiplier_ne_zero
  let C₁ := mkCanonicalCurve (z := (i₁, x.1.1.2)) L₁.scale_pos hB₁_ne (radianLiftProj_torusCanonLift _) hreg₁_x hbr₁
  let C₂ := mkCanonicalCurve (z := (i₂, x.2.2.2.2.2.1)) L₂.scale_pos hB₂_ne (radianLiftProj_torusCanonLift _) hreg₂_x hbr₂
  let D₁ := mkRegularOrbitData (z := (i₁, x.1.1.2)) L₁.scale_pos hB₁_ne (radianLiftProj_torusCanonLift _) hreg₁_x hbr₁
  let D₂ := mkRegularOrbitData (z := (i₂, x.2.2.2.2.2.1)) L₂.scale_pos hB₂_ne (radianLiftProj_torusCanonLift _) hreg₂_x hbr₂
  have hC₁_eq : C₁.Γ 0 = D₁.Γ 0 := funext fun t =>
    canonicalCurve_unique (z := (i₁, x.1.1.2)) L₁.scale_pos hB₁_ne (radianLiftProj_torusCanonLift _) hreg₁_x hbr₁ C₁
      (mkCanonicalCurve (z := (i₁, x.1.1.2)) L₁.scale_pos hB₁_ne (radianLiftProj_torusCanonLift _) hreg₁_x hbr₁) 0 t
  have hC₂_eq : C₂.Γ 0 = D₂.Γ 0 := funext fun t =>
    canonicalCurve_unique (z := (i₂, x.2.2.2.2.2.1)) L₂.scale_pos hB₂_ne (radianLiftProj_torusCanonLift _) hreg₂_x hbr₂ C₂
      (mkCanonicalCurve (z := (i₂, x.2.2.2.2.2.1)) L₂.scale_pos hB₂_ne (radianLiftProj_torusCanonLift _) hreg₂_x hbr₂) 0 t
  have hb₁_eq : projParamB L₁.scale L₁.schedule x.1 =
      -projCoord k₁ ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).1) 0,
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).2) 0) :=
    projParamB_eq_neg_projCoord_w2 L₁.scale_pos L₁.multiplier_ne_zero hi₁ hk₁ hreg₁_x hbr₁ C₁
  have hb₁_le : |projParamB L₁.scale L₁.schedule x.1| ≤ O.B_max := by
    rw [hb₁_eq]
    have hY1c : projCoord k₁ (normStableVel L₁.scale L₁.schedule x.1) = 1 := by
      dsimp only [k₁]; rw [← hk₁]; exact projCoord_normStableVel L₁.scale L₁.schedule x.1
    have hreg₁' : IsScheduleRegular L₁.scale L₁.schedule (i₁, radianLiftProj (torusCanonLift x.1.1.2))
        (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1) (normStableVel L₁.scale L₁.schedule x.1) χ₁_x := by
      rw [radianLiftProj_torusCanonLift]; exact hreg₁_x
    exact (O.hsrc_bin (torusCanonLift x.1.1.2) _ _ χ₁_x hreg₁' hbr₁ hY1c C₁ (fwdExpWide_of_tight hχ₁ hKf1 hfwd₁)).1
  obtain ⟨X₁, X₂, χ₁', χ₂', hreg₁', hreg₂', hL₁, hL₂, henc₁, henc₂, hcreg, P, δ, hP_deg, hδ, h0_calC, hae_calC⟩ := hg.2.1
  have hpoly_eq : poly4Of L₁ L₂ x = P :=
    poly4Of_eq_of_calCDiff_ae hreg₁' hreg₂' hL₁ hL₂ henc₁ henc₂ hcreg hP_deg hδ h0_calC hae_calC
  -- Step 1: choose `k_r` with `2 * r_1 < δ`
  obtain ⟨k_r, hk_r⟩ := exists_nat_gt (2 * O.r_0 / (5 * δ))
  let r_1 : ℝ := O.r_0 / (5 * ((k_r : ℝ) + 1))
  have hr₁_pos : 0 < r_1 := div_pos O.hr0_pos (by positivity)
  have hr₁_lt_r04 : r_1 < O.r_0 / 4 := by
    dsimp only [r_1]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [O.hr0_pos, Nat.cast_nonneg (α := ℝ) k_r]
  have h2r₁_lt_δ : 2 * r_1 < δ := by
    have h1 : 2 * O.r_0 / (5 * δ) < (k_r : ℝ) + 1 := lt_trans hk_r (by linarith)
    rw [div_lt_iff₀ (by positivity)] at h1
    dsimp only [r_1]; rw [show 2 * (O.r_0 / (5 * ((k_r : ℝ) + 1))) = 2 * O.r_0 / (5 * ((k_r : ℝ) + 1)) by ring,
      div_lt_iff₀ (by positivity)]
    linarith
  let b := projParamB L₁.scale L₁.schedule x.1
  have hbr₁_lt : |b| * r_1 < 1 / 2 := by
    have h1 : |b| * r_1 ≤ O.B_max * (O.r_0 / 4) := mul_le_mul hb₁_le hr₁_lt_r04.le hr₁_pos.le O.hBmax
    nlinarith [O.h4Br0, O.hr0_pos, O.hBmax]
  -- Step 2: choose `k_η` via compact minimum on `Icc (-r_1) r_1`
  have hden_pos : ∀ s ∈ Icc (-r_1) r_1, 0 < 1 - b * s := fun s hs => by
    have habs : |b * s| < 1 / 2 := by
      rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg _)) hbr₁_lt
    linarith [(abs_lt.mp habs).2]
  let v1_n : ℝ → ℝ := fun s => norm2 (((1 - b * s) ^ 2)⁻¹ • deriv (C₁.Γ 0) (projParamR b s))
  let v2_n : ℝ → ℝ := fun s => norm2 (((1 - b * s) ^ 2)⁻¹ • deriv (C₂.Γ 0) (projParamR b s))
  have hv_cont : ContinuousOn (fun s => min (v1_n s) (v2_n s)) (Icc (-r_1) r_1) := by
    have hn2_c : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hφ_c : ContinuousOn (projParamR b) (Icc (-r_1) r_1) :=
      continuousOn_id.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun s hs => (hden_pos s hs).ne'
    have hαi_c : ContinuousOn (fun s => ((1 - b * s) ^ 2)⁻¹) (Icc (-r_1) r_1) :=
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2).inv₀
        fun s hs => pow_ne_zero 2 (hden_pos s hs).ne'
    have hd1_c : Continuous (deriv (C₁.Γ 0)) := continuousOn_univ.mp (C₁.analytic 0).deriv.continuousOn
    have hd2_c : Continuous (deriv (C₂.Γ 0)) := continuousOn_univ.mp (C₂.analytic 0).deriv.continuousOn
    exact (hn2_c.comp_continuousOn (hαi_c.smul (hd1_c.comp_continuousOn hφ_c))).inf
      (hn2_c.comp_continuousOn (hαi_c.smul (hd2_c.comp_continuousOn hφ_c)))
  obtain ⟨s_min, hs_min, hmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩ hv_cont
  have hmin_pos : 0 < min (v1_n s_min) (v2_n s_min) := by
    have hαi_pos : 0 < ((1 - b * s_min) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hden_pos s_min hs_min))
    have hd1_ne : deriv (C₁.Γ 0) (projParamR b s_min) ≠ 0 := by rw [hC₁_eq]; exact D₁.deriv_Γ_ne_zero _
    have hd2_ne : deriv (C₂.Γ 0) (projParamR b s_min) ≠ 0 := by rw [hC₂_eq]; exact D₂.deriv_Γ_ne_zero _
    refine lt_min ?_ ?_
    · rw [show v1_n s_min = |((1 - b * s_min) ^ 2)⁻¹| * norm2 (deriv (C₁.Γ 0) (projParamR b s_min)) from norm2_smul _ _]
      exact mul_pos (abs_pos.mpr hαi_pos.ne') (Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hd1_ne))
    · rw [show v2_n s_min = |((1 - b * s_min) ^ 2)⁻¹| * norm2 (deriv (C₂.Γ 0) (projParamR b s_min)) from norm2_smul _ _]
      exact mul_pos (abs_pos.mpr hαi_pos.ne') (Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hd2_ne))
  obtain ⟨k_η, hk_η⟩ := exists_nat_gt (min (v1_n s_min) (v2_n s_min))⁻¹
  have hη_le : 1 / ((k_η : ℝ) + 1) ≤ min (v1_n s_min) (v2_n s_min) := by
    have h1 : (min (v1_n s_min) (v2_n s_min))⁻¹ < (k_η : ℝ) + 1 := lt_trans hk_η (by linarith)
    rw [one_div, ← inv_inv (min (v1_n s_min) (v2_n s_min))]
    exact inv_anti₀ (inv_pos.mpr hmin_pos) h1.le
  -- Step 3: choose `m_p` via monotone convergence on `Ioo (-r_1) r_1`
  have hae_s : ∀ᵐ s ∂(volume.restrict (Ioo (-r_1) r_1)),
      ∃ m : ℕ, (x, s) ∈ InnerGoodPair G_full idx r_1 ((m : ℝ) + 1) := by
    have hsub_2r : Ioo (-2 * r_1) (2 * r_1) ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (by linarith) (by linarith)
    have hgood_t : ∀ᵐ t ∂(volume.restrict (Ioo (-2 * r_1) (2 * r_1))),
        IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧
        IsRegCode γ (stableShiftRaw γ t X₂.encode) ∧
        calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂') t -
          calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁') t = P.eval t := by
      filter_upwards [ae_restrict_of_ae hcreg, ae_restrict_of_ae_restrict_of_subset hsub_2r hae_calC] with t ⟨h1, h2⟩ h3
      exact ⟨h1, h2, h3⟩
    have hpull := ae_pullback_projParamR hr₁_pos hbr₁_lt hgood_t
    have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (-r_1) r_1) measurableSet_Ioo
    have hχ₁_lo : (999 / 1000) * χ₁ < χ₁_x := by
      have hge := regular_exponent_ge_of_decay (χ₀ := (9995 / 9990) * χ₁) hKf1 (radianLiftProj_torusCanonLift _)
        hreg₁_x (fun l => by have := (hfwd₁ l).2; convert this using 3; ring)
      linarith [hχ₁]
    have hχ₁_hi : χ₁_x < (1001 / 1000) * χ₁ := by
      have hle := regular_exponent_le_of_growth (χ₀ := (10005 / 10010) * χ₁) hKf1 (radianLiftProj_torusCanonLift _)
        hreg₁_x (fun l => by have := (hfwd₁ l).1; convert this using 3; ring)
      linarith [hχ₁]
    have hχ₂_lo : (999 / 1000) * χ₂ < χ₂_x := by
      have hge := regular_exponent_ge_of_decay (χ₀ := (9995 / 9990) * χ₂) hKf2 (radianLiftProj_torusCanonLift _)
        hreg₂_x (fun l => by have := (hfwd₂ l).2; convert this using 3; ring)
      linarith [hχ₂]
    have hχ₂_hi : χ₂_x < (1001 / 1000) * χ₂ := by
      have hle := regular_exponent_le_of_growth (χ₀ := (10005 / 10010) * χ₂) hKf2 (radianLiftProj_torusCanonLift _)
        hreg₂_x (fun l => by have := (hfwd₂ l).1; convert this using 3; ring)
      linarith [hχ₂]
    have henc₁' : X₁.encode = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier, i₁.val, x.1.1.2,
        normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1, normStableVel L₁.scale L₁.schedule x.1) := by
      rw [henc₁]; unfold normCrossingCode coordToCode; dsimp only; rw [hi₁]; rfl
    have henc₂' : X₂.encode = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier, i₂.val,
        x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2) := by
      rw [henc₂]
      have hlbl := hg.1.2.1
      have h1a : x.2.1 = L₂.schedule.isAlternating := congrArg Prod.fst hlbl
      have h2a : x.2.2.1 = L₂.scale := congrArg (fun u => u.2.1) hlbl
      have h3a : x.2.2.2.1 = L₂.multiplier := congrArg (fun u => u.2.2) hlbl
      have h4a : x.2.2.2.2.1 = i₂.val := hi₂
      ext <;> simp only [h1a, h2a, h3a, h4a]
    have htr₁ := mkCurveB_eq_and_regular_at_t_of_encode hreg₁' hL₁ henc₁' C₁
    have htr₂ := mkCurveB_eq_and_regular_at_t_of_encode hreg₂' hL₂ henc₂' C₂
    filter_upwards [hpull, hmem] with s ⟨hr1, hr2, hcalC⟩ hsI
    let t := projParamR b s
    let α := (1 - b * s) ^ 2
    have hα_pos : 0 < α := sq_pos_of_pos (hden_pos s (Ioo_subset_Icc_self hsI))
    have h1t := htr₁.2.2 t hr1
    have h2t := htr₂.2.2 t hr2
    obtain ⟨χ₁_s, hreg₁_s'⟩ := h1t.2.1
    obtain ⟨χ₂_s, hreg₂_s'⟩ := h2t.2.1
    have hbr₁_t : (B_orth L₁.multiplier).det * det2 (stableShiftRaw γ t X₁.encode).2.2.2.2.2.1
        (deriv (C₁.Γ 0) t) = 1 := (congrArg (· * _) (det_B_orth L₁.multiplier)).trans h1t.1
    have hbr₂_t : (B_orth L₂.multiplier).det * det2 (stableShiftRaw γ t X₂.encode).2.2.2.2.2.1
        (deriv (C₂.Γ 0) t) = 1 := (congrArg (· * _) (det_B_orth L₂.multiplier)).trans h2t.1
    have hχ₁_eq : χ₁_s = χ₁_x :=
      regular_arg_exponent_eq L₁.scale_pos hB₁_ne
        (by rw [radianLiftProj_torusCanonLift]; exact hreg₁_x) hbr₁ C₁ hreg₁_s' hbr₁_t
    have hχ₂_eq : χ₂_s = χ₂_x :=
      regular_arg_exponent_eq L₂.scale_pos hB₂_ne
        (by rw [radianLiftProj_torusCanonLift]; exact hreg₂_x) hbr₂ C₂ hreg₂_s' hbr₂_t
    have hreg₁_sc := isScheduleRegular_smul_b2 hreg₁_s' hα_pos.ne' (inv_ne_zero hα_pos.ne')
    have hreg₂_sc := isScheduleRegular_smul_b2 hreg₂_s' hα_pos.ne' (inv_ne_zero hα_pos.ne')
    obtain ⟨m₁, hm₁⟩ := exists_past_exp_bound_of_regular (hχ₁_eq ▸ hχ₁_lo) (hχ₁_eq ▸ hχ₁_hi) hreg₁_sc
    obtain ⟨m₂, hm₂⟩ := exists_past_exp_bound_of_regular (hχ₂_eq ▸ hχ₂_lo) (hχ₂_eq ▸ hχ₂_hi) hreg₂_sc
    refine ⟨max m₁ m₂, hsI, by rwa [← henc₁], by rwa [← henc₂], ?_, ?_, ?_, ?_, ?_⟩
    · intro l; dsimp only
      have hcurv : curve0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
          (normStableVel L₁.scale L₁.schedule x.1) t = C₁.Γ 0 t := by rw [hC₁_eq]; exact curve0Raw_eq_Γ D₁ t
      have hm := (hm₁ l).1; rw [henc₁] at hm
      rw [hcurv]
      exact hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (le_max_left m₁ m₂) 1) (Real.exp_nonneg _))
    · intro l; dsimp only
      have hcurv : curve0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
          (normStableVel L₁.scale L₁.schedule x.1) t = C₁.Γ 0 t := by rw [hC₁_eq]; exact curve0Raw_eq_Γ D₁ t
      have hvel : vel0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
          (normStableVel L₁.scale L₁.schedule x.1) t = deriv (C₁.Γ 0) t := by rw [hC₁_eq]; exact vel0Raw_eq_deriv_Γ D₁ t
      rw [hcurv, hvel]
      exact (hm₁ l).2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (le_max_left m₁ m₂) 1) (Real.exp_nonneg _))
    · intro l; dsimp only
      have hcurv : curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
          x.2.2.2.2.2.2.2 t = C₂.Γ 0 t := by rw [hC₂_eq]; exact curve0Raw_eq_Γ D₂ t
      have hm := (hm₂ l).1; rw [henc₂] at hm
      rw [hcurv]
      exact hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (le_max_right m₁ m₂) 1) (Real.exp_nonneg _))
    · intro l; dsimp only
      have hcurv : curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
          x.2.2.2.2.2.2.2 t = C₂.Γ 0 t := by rw [hC₂_eq]; exact curve0Raw_eq_Γ D₂ t
      have hvel : vel0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
          x.2.2.2.2.2.2.2 t = deriv (C₂.Γ 0) t := by rw [hC₂_eq]; exact vel0Raw_eq_deriv_Γ D₂ t
      rw [hcurv, hvel]
      exact (hm₂ l).2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (le_max_right m₁ m₂) 1) (Real.exp_nonneg _))
    · dsimp only; simp only [hxG, ↓reduceIte]
      rw [hpoly_eq, ← henc₁, ← henc₂]
      unfold orthShearDiff
      rw [h1t.2.2, h2t.2.2, htr₁.2.1 t, htr₂.2.1 t]
      have hc1 : calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁') t =
          curveC (B_orth L₁.multiplier) C₁ t + curveShearSeries (B_orth L₁.multiplier) C₁ t := by
        have hG1 : curveShearSeries (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁') t =
            curveShearSeries (B_orth L₁.multiplier) C₁ t := by
          rw [← htr₁.2.1 t, ← hL₁]; exact (curveShearSeriesRaw_eq hreg₁' (mkCurveB X₁ hreg₁') t).symm
        have hcc1 : curveC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁') t =
            curveC (B_orth L₁.multiplier) C₁ t := by
          have h0 := (regular_at_t_of_isRegCode_stableShiftRaw hreg₁' (mkCurveB X₁ hreg₁') hr1).2.2.2
          exact h0.symm.trans h1t.2.2
        unfold calC; rw [hcc1, hG1]
      have hc2 : calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂') t =
          curveC (B_orth L₂.multiplier) C₂ t + curveShearSeries (B_orth L₂.multiplier) C₂ t := by
        have hG2 : curveShearSeries (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂') t =
            curveShearSeries (B_orth L₂.multiplier) C₂ t := by
          rw [← htr₂.2.1 t, ← hL₂]; exact (curveShearSeriesRaw_eq hreg₂' (mkCurveB X₂ hreg₂') t).symm
        have hcc2 : curveC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂') t =
            curveC (B_orth L₂.multiplier) C₂ t := by
          have h0 := (regular_at_t_of_isRegCode_stableShiftRaw hreg₂' (mkCurveB X₂ hreg₂') hr2).2.2.2
          exact h0.symm.trans h2t.2.2
        unfold calC; rw [hcc2, hG2]
      rw [hc1, hc2] at hcalC; linarith only [hcalC]
  -- Continuity of Lebesgue measure from above on `B m := Ioo (-r_1) r_1 \ A m`
  let B : ℕ → Set ℝ := fun m => Ioo (-r_1) r_1 \ { s : ℝ | (x, s) ∈ InnerGoodPair G_full idx r_1 ((m : ℝ) + 1) }
  have hB_anti : Antitone B := fun m n hmn s ⟨hsI, hns⟩ => ⟨hsI, fun hms => hns <| by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hms
    have hle : ((m : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨h1, h2, h3,
      fun l => (h4 l).trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)),
      fun l => (h5 l).trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)),
      fun l => (h6 l).trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)),
      fun l => (h7 l).trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)), h8⟩⟩
  have hB_fin : volume (B 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have hB_iInter_0 : volume (⋂ m : ℕ, B m) = 0 := by
    have hsub : (⋂ m : ℕ, B m) ⊆ { s : ℝ | ¬ ∃ m : ℕ, (x, s) ∈ InnerGoodPair G_full idx r_1 ((m : ℝ) + 1) } ∩ Ioo (-r_1) r_1 :=
      fun s hs => ⟨fun ⟨m, hm⟩ => (mem_iInter.mp hs m).2 hm, (mem_iInter.mp hs 0).1⟩
    have hnull : volume ({ s : ℝ | ¬ ∃ m : ℕ, (x, s) ∈ InnerGoodPair G_full idx r_1 ((m : ℝ) + 1) } ∩ Ioo (-r_1) r_1) = 0 := by
      have h0 : (volume.restrict (Ioo (-r_1) r_1)) { s : ℝ | ¬ ∃ m : ℕ, (x, s) ∈ InnerGoodPair G_full idx r_1 ((m : ℝ) + 1) } = 0 :=
        ae_iff.mp hae_s
      rwa [Measure.restrict_apply' measurableSet_Ioo] at h0
    exact measure_mono_null hsub hnull
  have hB_meas : ∀ m : ℕ, NullMeasurableSet (B m) volume := fun m =>
    (measurableSet_Ioo.diff
      ((measurableSet_innerGoodPair hG_m hG_sub idx r_1 ((m : ℝ) + 1)).preimage
        (measurable_const.prodMk measurable_id))).nullMeasurableSet
  have htend : Tendsto (fun m : ℕ => volume (B m)) atTop (𝓝 0) := by
    rw [← hB_iInter_0]
    exact tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, hB_fin⟩
  have hpos_r15 : (0 : ℝ≥0∞) < ENNReal.ofReal (r_1 / 15) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨m_p, hm_p⟩ := (htend.eventually (gt_mem_nhds hpos_r15)).exists
  refine ⟨k_r, k_η, m_p, ⟨hx, fun q hq => ?_⟩, hm_p.le⟩
  have hle_q := hη_le.trans (hmin_le (Ioo_subset_Icc_self hq))
  have hv1_eq : vel0Raw (scheduleKickSeq L₁.scale L₁.schedule i₁.val) (torusCanonLift x.1.1.2)
      (normStableVel L₁.scale L₁.schedule x.1) (projParamR b (q : ℝ)) = deriv (C₁.Γ 0) (projParamR b (q : ℝ)) := by
    rw [hC₁_eq]; exact vel0Raw_eq_deriv_Γ D₁ _
  have hv2_eq : vel0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val) (torusCanonLift x.2.2.2.2.2.1)
      x.2.2.2.2.2.2.2 (projParamR b (q : ℝ)) = deriv (C₂.Γ 0) (projParamR b (q : ℝ)) := by
    rw [hC₂_eq]; exact vel0Raw_eq_deriv_Γ D₂ _
  dsimp only
  rw [hv1_eq, hv2_eq]
  exact ⟨hle_q.trans (min_le_left _ _), hle_q.trans (min_le_right _ _)⟩

end SmallParameterStandardMap.Rigidity.R11
