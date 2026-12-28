module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a1_GermSpaceAndLagrange
public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a2a_CanonPullbackBase

@[expose] public section

/-!
# `R18` Step 7b2a3a1: Measurable Local Real Forward Germ, Jacobian & Banach Inverse

Constructs Borel-measurable real local step maps without any boundary-strip or `SD.emb` exclusions:
1. `holoStepDom`, `stepMapMeas`, `measurable_stepMapMeas`: zeroing `stepMapReal` outside the open
   union of `goodCarrier` step balls gives a Borel-measurable lifted step map.
2. `germFwdReal`, `measurable_germFwdReal`, `germFwdReal_eq_germFwd`: exact agreement with
   `(SD.germFwd z u).re` on `cBall (stepBound z)⁻¹`.
3. `germDerivReal`, `measurable_germDerivReal`, `germDerivReal_eq_fderiv`: forward-difference
   Jacobian agreeing with `(cLinMat (fderiv ℂ (SD.germFwd z) u)).map Complex.re`.
4. `germInvStep`, `germInvReal`, `measurable_germInvReal`, `germInvReal_eq_germInv`: Banach
   `1/2`-contraction recovery of `(SD.germInv z w).re` on `norm2 w ≤ (1024 * (stepBound z) ^ 4)⁻¹`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Explicit `2 × 2` real adjugate matrix (equals `M⁻¹` whenever `M.det = 1`). -/
def sl2Adj (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma sl2Adj_mul_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    sl2Adj M * M = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Adj, Matrix.mul_apply, Fin.sum_univ_two] <;> rw [Matrix.det_fin_two] at h <;> linarith

private lemma eucOpNorm_sl2Adj_le_two {M : Matrix (Fin 2) (Fin 2) ℝ} :
    eucOpNorm (sl2Adj M) ≤ 2 * eucOpNorm M := by
  have h1 : sl2OpNorm (sl2Adj M) ≤ 2 * sl2OpNorm M := by
    refine sl2OpNorm_le_of_bound (mul_nonneg zero_le_two (sl2OpNorm_nonneg M)) fun v => ?_
    have hmsq : ∀ i j : Fin 2, M i j ^ 2 ≤ sl2OpNorm M ^ 2 := fun i j => by
      simpa using sq_le_sq.mpr (by rw [abs_of_nonneg (sl2OpNorm_nonneg M)]; exact ArmBlockCtx.abs_entry_le_eucOpNorm M i j)
    have hsq : normSq2 (matApp (sl2Adj M) v) ≤ (2 * sl2OpNorm M * sl2Norm2 v) ^ 2 := by
      have hcs1 : (M 1 1 * v.1 - M 0 1 * v.2) ^ 2 ≤ (M 1 1 ^ 2 + M 0 1 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
        nlinarith [sq_nonneg (M 1 1 * v.2 + M 0 1 * v.1)]
      have hcs2 : (-M 1 0 * v.1 + M 0 0 * v.2) ^ 2 ≤ (M 1 0 ^ 2 + M 0 0 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
        nlinarith [sq_nonneg (M 1 0 * v.2 + M 0 0 * v.1)]
      have hsum : M 1 1 ^ 2 + M 0 1 ^ 2 + (M 1 0 ^ 2 + M 0 0 ^ 2) ≤ 4 * sl2OpNorm M ^ 2 := by
        linarith [hmsq 1 1, hmsq 0 1, hmsq 1 0, hmsq 0 0]
      have hvsq : sl2Norm2 v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))
      have hlhs : normSq2 (matApp (sl2Adj M) v) =
          (M 1 1 * v.1 - M 0 1 * v.2) ^ 2 + (-M 1 0 * v.1 + M 0 0 * v.2) ^ 2 := by
        dsimp only [normSq2, matApp, sl2Adj, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [hlhs, mul_pow, hvsq]; nlinarith [show 0 ≤ v.1 ^ 2 + v.2 ^ 2 by positivity]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (sl2OpNorm_nonneg M)) (sl2Norm2_nonneg v)))
  simpa only [eucOpNorm, sl2OpNorm] using h1

private lemma continuousOn_stepMapReal_stepBall {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) :
    ContinuousOn (stepMapReal F k_s ((F.sec k_s).sheet z)) (stepBall F k_s z) := by
  let x₀ : ℝ := F.phaseLift k_s z
  let w₀ : ℝ := (F.sec k_s).energy z
  let sh₀ : Bool := (F.sec k_s).sheet z
  let base := F.sectionLiftStep k_s sh₀ ((x₀ : ℂ), (w₀ : ℂ))
  have hc_germ : ContinuousOn (fun q : ℝ × ℝ =>
      ((SD.germFwd z ((q.1 : ℂ), (q.2 : ℂ))).1.re + base.1.re,
       (SD.germFwd z ((q.1 : ℂ), (q.2 : ℂ))).2.re + base.2.re))
      { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2 } := by
    have hmaps : MapsTo (fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ)))
        { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2 }
        (cBall ((F.sec k_s).stepBound z)⁻¹) := fun q hq => by
      change ‖(q.1 : ℂ)‖ ^ 2 + ‖(q.2 : ℂ)‖ ^ 2 < _
      simpa only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hq
    have hcomp : ContinuousOn (fun q : ℝ × ℝ => SD.germFwd z ((q.1 : ℂ), (q.2 : ℂ)))
        { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2 } :=
      (SD.germ_spec hz).2.1.continuousOn.comp
        ((Complex.continuous_ofReal.comp continuous_fst).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)).continuousOn hmaps
    exact ((Complex.continuous_re.comp_continuousOn (continuous_fst.comp_continuousOn hcomp)).add continuousOn_const).prodMk
      ((Complex.continuous_re.comp_continuousOn (continuous_snd.comp_continuousOn hcomp)).add continuousOn_const)
  have htr : ContinuousOn (fun p : ℝ × ℝ => (p.1 - x₀, p.2 - w₀)) (stepBall F k_s z) :=
    ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)).continuousOn
  refine (hc_germ.comp htr fun p hp => hp).congr fun p hp => ?_
  have hp_c : (((p.1 - x₀ : ℝ) : ℂ), ((p.2 - w₀ : ℝ) : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
    change ‖((p.1 - x₀ : ℝ) : ℂ)‖ ^ 2 + ‖((p.2 - w₀ : ℝ) : ℂ)‖ ^ 2 < _
    simpa only [stepBall, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hp
  have hg := (SD.germ_spec hz).2.2.2.1 _ hp_c
  rw [show (x₀ : ℂ) + ((p.1 - x₀ : ℝ) : ℂ) = (p.1 : ℂ) by push_cast; ring,
    show (w₀ : ℂ) + ((p.2 - w₀ : ℝ) : ℂ) = (p.2 : ℂ) by push_cast; ring] at hg
  dsimp only [Function.comp_apply, stepMapReal]; rw [hg]; ext <;> simp [base, x₀, w₀, sh₀]

/-- Open union of all `goodCarrier` step balls on sheet `sh`. -/
def holoStepDom {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (sh : Bool) : Set (ℝ × ℝ) :=
  ⋃ z ∈ { w ∈ F.goodCarrier k_s | (F.sec k_s).sheet w = sh }, stepBall F k_s z

/-- Borel-measurable real lifted step map equal to `stepMapReal` on `holoStepDom` and `0` outside. -/
def stepMapMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (sh : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  by classical exact if p ∈ holoStepDom SD sh then stepMapReal F k_s sh p else (0, 0)

lemma measurable_stepMapMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (sh : Bool) :
    Measurable (stepMapMeas SD sh) := by
  classical
  have hopen_ball : ∀ z : Torus, IsOpen (stepBall F k_s z) := fun z =>
    isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const
  have hU_open : IsOpen (holoStepDom SD sh) := isOpen_biUnion fun z _ => hopen_ball z
  have hcont : ContinuousOn (stepMapReal F k_s sh) (holoStepDom SD sh) := by
    intro p hp
    rcases mem_iUnion₂.mp hp with ⟨z, ⟨hzG, hzsh⟩, hpz⟩
    have hc := (continuousOn_stepMapReal_stepBall SD hzG).continuousAt ((hopen_ball z).mem_nhds hpz)
    rw [hzsh] at hc; exact hc.continuousWithinAt
  refine measurable_of_isOpen fun V hV => ?_
  have hpre : stepMapMeas SD sh ⁻¹' V =
      (holoStepDom SD sh ∩ stepMapReal F k_s sh ⁻¹' V) ∪
      (if (0, 0) ∈ V then (holoStepDom SD sh)ᶜ else ∅) := by
    ext p; unfold stepMapMeas; by_cases hp : p ∈ holoStepDom SD sh
    · simp only [mem_preimage, hp, ↓reduceIte, mem_union, mem_inter_iff, true_and]
      split_ifs <;> simp [hp]
    · simp only [mem_preimage, hp, ↓reduceIte, mem_union, mem_inter_iff, false_and, false_or]
      split_ifs with h0 <;> simp [hp, h0]
  rw [hpre]
  have h1 : IsOpen (holoStepDom SD sh ∩ stepMapReal F k_s sh ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]; intro p ⟨hpU, hpV⟩
    have h := (hcont p hpU).eventually_mem (hV.mem_nhds hpV)
    rw [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hpU)] at h
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp h
    exact _root_.mem_nhds_iff.mpr ⟨W ∩ holoStepDom SD sh, fun q ⟨hqW, hqU⟩ => ⟨hqU, hW_sub hqW⟩,
      hW_open.inter hU_open, ⟨hpW, hpU⟩⟩
  refine h1.measurableSet.union ?_
  split_ifs
  · exact hU_open.measurableSet.compl
  · exact MeasurableSet.empty

/-- Measurable real forward germ `(z, u) ↦ stepMapMeas (x₀ + u) - stepMapMeas (x₀)`. -/
def germFwdReal {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (z : Torus) (u : ℝ × ℝ) : ℝ × ℝ :=
  let sh := (F.sec k_s).sheet z
  let x₀ := F.phaseLift k_s z
  let w₀ := (F.sec k_s).energy z
  stepMapMeas SD sh (x₀ + u.1, w₀ + u.2) - stepMapMeas SD sh (x₀, w₀)

lemma measurable_germFwdReal {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) :
    Measurable (fun q : Torus × (ℝ × ℝ) => germFwdReal SD q.1 q.2) := by
  have hsh : Measurable (fun q : Torus × (ℝ × ℝ) => (F.sec k_s).sheet q.1) :=
    (F.sec k_s).measurable_sheet.comp measurable_fst
  have hx : Measurable (fun q : Torus × (ℝ × ℝ) => F.phaseLift k_s q.1) :=
    (F.measurable_phaseLift k_s).comp measurable_fst
  have hw : Measurable (fun q : Torus × (ℝ × ℝ) => (F.sec k_s).energy q.1) :=
    (F.sec k_s).measurable_energy.comp measurable_fst
  have hpt1 : Measurable (fun q : Torus × (ℝ × ℝ) => (F.phaseLift k_s q.1 + q.2.1, (F.sec k_s).energy q.1 + q.2.2)) :=
    (hx.add (measurable_fst.comp measurable_snd)).prodMk (hw.add (measurable_snd.comp measurable_snd))
  have hpt0 : Measurable (fun q : Torus × (ℝ × ℝ) => (F.phaseLift k_s q.1, (F.sec k_s).energy q.1)) :=
    hx.prodMk hw
  have hbool : ∀ {f : Torus × (ℝ × ℝ) → ℝ × ℝ}, Measurable f →
      Measurable (fun q : Torus × (ℝ × ℝ) => stepMapMeas SD ((F.sec k_s).sheet q.1) (f q)) := fun {f} hf => by
    have heq : (fun q : Torus × (ℝ × ℝ) => stepMapMeas SD ((F.sec k_s).sheet q.1) (f q)) =
        fun q => if (F.sec k_s).sheet q.1 then stepMapMeas SD true (f q) else stepMapMeas SD false (f q) :=
      funext fun q => by cases (F.sec k_s).sheet q.1 <;> rfl
    rw [heq]
    exact Measurable.ite (hsh (measurableSet_singleton true))
      ((measurable_stepMapMeas SD true).comp hf) ((measurable_stepMapMeas SD false).comp hf)
  exact (hbool hpt1).sub (hbool hpt0)

lemma germFwdReal_eq_germFwd {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2) :
    germFwdReal SD z u = ((SD.germFwd z ((u.1 : ℂ), (u.2 : ℂ))).1.re, (SD.germFwd z ((u.1 : ℂ), (u.2 : ℂ))).2.re) := by
  have hB2 : 2 ≤ (F.sec k_s).stepBound z := (SD.germ_spec hz).1
  have hmem0 : (F.phaseLift k_s z, (F.sec k_s).energy z) ∈ holoStepDom SD ((F.sec k_s).sheet z) :=
    mem_iUnion₂.mpr ⟨z, ⟨hz, rfl⟩, by simp [stepBall]; positivity⟩
  have hmem1 : (F.phaseLift k_s z + u.1, (F.sec k_s).energy z + u.2) ∈ holoStepDom SD ((F.sec k_s).sheet z) :=
    mem_iUnion₂.mpr ⟨z, ⟨hz, rfl⟩, by simpa [stepBall] using hu⟩
  have hu_c : ((u.1 : ℂ), (u.2 : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
    change ‖(u.1 : ℂ)‖ ^ 2 + ‖(u.2 : ℂ)‖ ^ 2 < _
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  have hg := (SD.germ_spec hz).2.2.2.1 _ hu_c
  dsimp only [germFwdReal, stepMapMeas]
  simp only [hmem1, hmem0, ↓reduceIte, stepMapReal]
  rw [hg]; ext <;> simp

/-- Measurable real Jacobian of `germFwdReal SD z` at `u` via forward difference quotients. -/
def germDerivReal {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (z : Torus) (u : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let c0 := cauchyLim2 (fun N (_ : Unit) =>
    ((N + 1 : ℕ) : ℝ) • (germFwdReal SD z (u.1 + (((N + 1 : ℕ) : ℝ)⁻¹), u.2) - germFwdReal SD z u)) ()
  let c1 := cauchyLim2 (fun N (_ : Unit) =>
    ((N + 1 : ℕ) : ℝ) • (germFwdReal SD z (u.1, u.2 + (((N + 1 : ℕ) : ℝ)⁻¹)) - germFwdReal SD z u)) ()
  !![c0.1, c1.1; c0.2, c1.2]

lemma measurable_germDerivReal {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) :
    Measurable (fun q : Torus × (ℝ × ℝ) => germDerivReal SD q.1 q.2) := by
  have hg := measurable_germFwdReal SD
  have hc0 : Measurable (fun q : Torus × (ℝ × ℝ) => cauchyLim2 (fun N (_ : Unit) =>
      ((N + 1 : ℕ) : ℝ) • (germFwdReal SD q.1 (q.2.1 + (((N + 1 : ℕ) : ℝ)⁻¹), q.2.2) - germFwdReal SD q.1 q.2)) ()) :=
    measurable_cauchyLim2 fun N =>
      (measurable_const (a := ((N + 1 : ℕ) : ℝ))).smul
        ((hg.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add measurable_const).prodMk
          (measurable_snd.comp measurable_snd)))).sub hg)
  have hc1 : Measurable (fun q : Torus × (ℝ × ℝ) => cauchyLim2 (fun N (_ : Unit) =>
      ((N + 1 : ℕ) : ℝ) • (germFwdReal SD q.1 (q.2.1, q.2.2 + (((N + 1 : ℕ) : ℝ)⁻¹)) - germFwdReal SD q.1 q.2)) ()) :=
    measurable_cauchyLim2 fun N =>
      (measurable_const (a := ((N + 1 : ℕ) : ℝ))).smul
        ((hg.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).add measurable_const)))).sub hg)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> dsimp only [germDerivReal, Matrix.of_apply]
  · exact hc0.fst
  · exact hc1.fst
  · exact hc0.snd
  · exact hc1.snd

private lemma hasDerivAt_realLine_c (u v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (((u.1 + t * v.1 : ℝ) : ℂ), ((u.2 + t * v.2 : ℝ) : ℂ)))
      ((v.1 : ℂ), (v.2 : ℂ)) s := by
  have h1 : HasDerivAt (fun t : ℝ => ((u.1 + t * v.1 : ℝ) : ℂ)) (v.1 : ℂ) s := by
    simpa only [Function.comp_def, id_eq, one_mul, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id s).mul_const v.1).const_add u.1)
  have h2 : HasDerivAt (fun t : ℝ => ((u.2 + t * v.2 : ℝ) : ℂ)) (v.2 : ℂ) s := by
    simpa only [Function.comp_def, id_eq, one_mul, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id s).mul_const v.2).const_add u.2)
  exact h1.prodMk h2

lemma germDerivReal_eq_fderiv {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2) :
    germDerivReal SD z u = (cLinMat (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)))).map Complex.re := by
  have hu_c : ((u.1 : ℂ), (u.2 : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
    change ‖(u.1 : ℂ)‖ ^ 2 + ‖(u.2 : ℂ)‖ ^ 2 < _
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  have hda : DifferentiableAt ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) :=
    (SD.germ_spec hz).2.1.differentiableAt ((isOpen_cBall _).mem_nhds hu_c)
  have hcol : ∀ (v : ℝ × ℝ),
      cauchyLim2 (fun N (_ : Unit) =>
        ((N + 1 : ℕ) : ℝ) • (germFwdReal SD z (u + (((N + 1 : ℕ) : ℝ)⁻¹) • v) - germFwdReal SD z u)) () =
        ((fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).1.re,
         (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).2.re) := fun v => by
    refine cauchyLim2_eq_of_tendsto ?_
    let φ : ℝ → ℝ × ℝ := fun s =>
      ((SD.germFwd z (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ))).1.re,
       (SD.germFwd z (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ))).2.re)
    have hcompC : HasDerivAt (fun s : ℝ => SD.germFwd z (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ)))
        (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))) 0 := by
      have h0 : (((u.1 + 0 * v.1 : ℝ) : ℂ), ((u.2 + 0 * v.2 : ℝ) : ℂ)) = ((u.1 : ℂ), (u.2 : ℂ)) := by simp
      have hda' := hda.hasFDerivAt.restrictScalars ℝ
      rw [← h0] at hda'
      exact (hda'.comp_hasDerivAt 0 (hasDerivAt_realLine_c u v 0)).congr_deriv (by rw [h0]; rfl)
    have hφ : HasDerivAt φ
        ((fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).1.re,
         (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).2.re) 0 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcompC)).prodMk
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcompC))
    have hseq : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
        Eventually.of_forall fun N => Set.mem_Ioi.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N)))⟩
    refine (hφ.tendsto_slope_zero_right.comp hseq).congr' ?_
    have hopen : IsOpen { s : ℝ | (u.1 + s * v.1) ^ 2 + (u.2 + s * v.2) ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2 } :=
      isOpen_lt (((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
        ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)) continuous_const
    filter_upwards [(tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (hopen.mem_nhds (by simpa using hu))] with N hN
    dsimp only [Function.comp_apply, slope_def_field, vsub_eq_sub, zero_add, φ]
    rw [inv_inv, germFwdReal_eq_germFwd SD hz hu, germFwdReal_eq_germFwd SD hz (by simpa [mul_comm] using hN)]
    congr 1; ext <;> simp [mul_comm]
  have hc0 := hcol (1, 0)
  have hc1 := hcol (0, 1)
  have h0eq : (fun N (_ : Unit) => ((N + 1 : ℕ) : ℝ) •
      (germFwdReal SD z (u.1 + (((N + 1 : ℕ) : ℝ)⁻¹), u.2) - germFwdReal SD z u)) =
      (fun N (_ : Unit) => ((N + 1 : ℕ) : ℝ) • (germFwdReal SD z (u + (((N + 1 : ℕ) : ℝ)⁻¹) • (1, 0)) - germFwdReal SD z u)) := by
    funext N _; congr 2; exact congrArg (germFwdReal SD z) (Prod.ext (by simp) (by simp))
  have h1eq : (fun N (_ : Unit) => ((N + 1 : ℕ) : ℝ) •
      (germFwdReal SD z (u.1, u.2 + (((N + 1 : ℕ) : ℝ)⁻¹)) - germFwdReal SD z u)) =
      (fun N (_ : Unit) => ((N + 1 : ℕ) : ℝ) • (germFwdReal SD z (u + (((N + 1 : ℕ) : ℝ)⁻¹) • (0, 1)) - germFwdReal SD z u)) := by
    funext N _; congr 2; exact congrArg (germFwdReal SD z) (Prod.ext (by simp) (by simp))
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [germDerivReal, cLinMat, Matrix.map_apply, Matrix.of_apply, h0eq, h1eq, hc0, hc1,
      Complex.ofReal_one, Complex.ofReal_zero] <;> rfl

/-- One-step Banach contraction map inverting `germFwdReal SD z` near `0`. -/
def germInvStep {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (z : Torus) (w u : ℝ × ℝ) : ℝ × ℝ :=
  u - matApp (sl2Adj ((F.sec k_s).returnDeriv z)) (germFwdReal SD z u - w)

/-- Measurable real local inverse of `germFwdReal SD z` via Banach iteration. -/
def germInvReal {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) (z : Torus) (w : ℝ × ℝ) : ℝ × ℝ :=
  cauchyLim2 (fun N (_ : Unit) => (germInvStep SD z w)^[N] (0, 0)) ()

lemma measurable_germInvReal {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) :
    Measurable (fun q : Torus × (ℝ × ℝ) => germInvReal SD q.1 q.2) := by
  have hD : Measurable (fun z : Torus => sl2Adj ((F.sec k_s).returnDeriv z)) := by
    have hM := (F.sec k_s).measurable_returnDeriv
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp only [sl2Adj, Matrix.of_apply]
    · exact measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hM)
    · exact (measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hM)).neg
    · exact (measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hM)).neg
    · exact measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hM)
  have hstep : Measurable (fun q : (Torus × (ℝ × ℝ)) × (ℝ × ℝ) => germInvStep SD q.1.1 q.1.2 q.2) := by
    have hz : Measurable (fun q : (Torus × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.1) := measurable_fst.comp measurable_fst
    have hw : Measurable (fun q : (Torus × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2) := measurable_snd.comp measurable_fst
    have hu : Measurable (fun q : (Torus × (ℝ × ℝ)) × (ℝ × ℝ) => q.2) := measurable_snd
    have hg : Measurable (fun q : (Torus × (ℝ × ℝ)) × (ℝ × ℝ) => germFwdReal SD q.1.1 q.2 - q.1.2) :=
      ((measurable_germFwdReal SD).comp (hz.prodMk hu)).sub hw
    have hDq := hD.comp hz
    have hmat : Measurable (fun q : (Torus × (ℝ × ℝ)) × (ℝ × ℝ) =>
        matApp (sl2Adj ((F.sec k_s).returnDeriv q.1.1)) (germFwdReal SD q.1.1 q.2 - q.1.2)) :=
      (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 0 |>.comp hDq)).mul hg.fst).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 0 |>.comp hDq)).mul hg.snd)).prodMk
      (((measurable_pi_apply 0 |>.comp (measurable_pi_apply 1 |>.comp hDq)).mul hg.fst).add
        ((measurable_pi_apply 1 |>.comp (measurable_pi_apply 1 |>.comp hDq)).mul hg.snd))
    exact hu.sub hmat
  have hit : ∀ N : ℕ, Measurable (fun q : Torus × (ℝ × ℝ) => (germInvStep SD q.1 q.2)^[N] (0, 0)) := fun N => by
    induction N with
    | zero => exact measurable_const
    | succ r ih =>
      convert hstep.comp (measurable_id.prodMk ih) using 1
      exact funext fun q => Function.iterate_succ_apply' (germInvStep SD q.1 q.2) r (0, 0)
  exact measurable_cauchyLim2 hit

private lemma germFwd_fderiv_sub_zero_bound {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) {u : ℝ × ℝ}
    (hu : norm2 u ≤ (128 * ((F.sec k_s).stepBound z) ^ 3)⁻¹) (v : ℝ × ℝ) :
    norm2 (((fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).1.re,
            (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).2.re) -
            matApp ((F.sec k_s).returnDeriv z) v) ≤ (16 * (F.sec k_s).stepBound z)⁻¹ * norm2 v := by
  obtain ⟨hB2, hdf, _, _, _, _, _, _, hnorm_g, hder0_f, _⟩ := SD.germ_spec hz
  set Bz := (F.sec k_s).stepBound z
  have hB_pos : 0 < Bz := by linarith
  let R : ℝ := 64 * Bz ^ 2
  let uc : ℂ × ℂ := ((u.1 : ℂ), (u.2 : ℂ))
  let vc : ℂ × ℂ := ((v.1 : ℂ), (v.2 : ℂ))
  have huc_le : cNorm uc ≤ (128 * Bz ^ 3)⁻¹ := by
    rwa [show cNorm uc = norm2 u by unfold cNorm cNormSq norm2 normSq2 uc; simp [sq_abs]]
  have hmaps : MapsTo (fun s : ℂ => s • uc) (ball (0 : ℂ) R) (cBall Bz⁻¹) := fun s hs => by
    rw [mem_ball, dist_zero_right] at hs
    rw [mem_cBall_iff (inv_pos.mpr hB_pos)]
    have hc : cNorm (s • uc) = ‖s‖ * cNorm uc := by
      unfold cNorm cNormSq
      rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, mul_pow, mul_pow,
        ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [hc]
    calc ‖s‖ * cNorm uc ≤ ‖s‖ * (128 * Bz ^ 3)⁻¹ := mul_le_mul_of_nonneg_left huc_le (norm_nonneg _)
      _ < R * (128 * Bz ^ 3)⁻¹ := mul_lt_mul_of_pos_right hs (by positivity)
      _ = (2 * Bz)⁻¹ := by dsimp only [R]; field_simp [hB_pos.ne']; ring
      _ < Bz⁻¹ := inv_strictAnti₀ hB_pos (by linarith)
  have hdiff_coord : ∀ p : Fin 2, DifferentiableOn ℂ
      (fun s : ℂ => if p = 0 then (fderiv ℂ (SD.germFwd z) (s • uc) vc).1 else (fderiv ℂ (SD.germFwd z) (s • uc) vc).2)
      (ball (0 : ℂ) R) := fun p => by
    have ho := isOpen_cBall Bz⁻¹
    have hfd : DifferentiableOn ℂ (fun w : ℂ × ℂ =>
        if p = 0 then (fderiv ℂ (SD.germFwd z) w vc).1 else (fderiv ℂ (SD.germFwd z) w vc).2) (cBall Bz⁻¹) := by
      have heq : ∀ w ∈ cBall Bz⁻¹,
          (if p = 0 then (fderiv ℂ (SD.germFwd z) w vc).1 else (fderiv ℂ (SD.germFwd z) w vc).2) =
          fderiv ℂ (fun y => if p = 0 then (SD.germFwd z y).1 else (SD.germFwd z y).2) w vc := fun w hw => by
        have ha := hdf.differentiableAt (ho.mem_nhds hw)
        fin_cases p
        · simp only [Fin.zero_eta, ↓reduceIte]
          have hcomp := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp w ha.hasFDerivAt).fderiv
          change ((fderiv ℂ (SD.germFwd z) w) vc).1 = (fderiv ℂ (⇑(ContinuousLinearMap.fst ℂ ℂ ℂ) ∘ SD.germFwd z) w) vc
          rw [hcomp]; rfl
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]
          have hcomp := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp w ha.hasFDerivAt).fderiv
          change ((fderiv ℂ (SD.germFwd z) w) vc).2 = (fderiv ℂ (⇑(ContinuousLinearMap.snd ℂ ℂ ℂ) ∘ SD.germFwd z) w) vc
          rw [hcomp]; rfl
      refine DifferentiableOn.congr ?_ heq
      fin_cases p <;>
        [exact (differentiable_fst.comp_differentiableOn hdf).fderiv_apply_prod ho _;
         exact (differentiable_snd.comp_differentiableOn hdf).fderiv_apply_prod ho _]
    exact hfd.comp (differentiable_id.smul_const uc).differentiableOn hmaps
  have hvc_le : ‖vc‖ ≤ norm2 v := by
    rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le ((Real.sqrt_sq_eq_abs v.1).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v.2))))
      ((Real.sqrt_sq_eq_abs v.2).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg v.1))))
  have hbd_coord : ∀ (p : Fin 2) (s : ℂ), s ∈ ball (0 : ℂ) R →
      ‖if p = 0 then (fderiv ℂ (SD.germFwd z) (s • uc) vc).1 else (fderiv ℂ (SD.germFwd z) (s • uc) vc).2‖ ≤
        Bz * norm2 v := fun p s hs => by
    have hnorm : ‖fderiv ℂ (SD.germFwd z) (s • uc) vc‖ ≤ Bz * norm2 v :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hnorm_g _ (hmaps hs)).1 hvc_le (norm_nonneg _) hB_pos.le)
    split_ifs <;> [exact (le_max_left _ _).trans hnorm; exact (le_max_right _ _).trans hnorm]
  have hdiff_le : ∀ p : Fin 2,
      ‖(if p = 0 then (fderiv ℂ (SD.germFwd z) uc vc).1 else (fderiv ℂ (SD.germFwd z) uc vc).2) -
       (if p = 0 then (fderiv ℂ (SD.germFwd z) (0, 0) vc).1 else (fderiv ℂ (SD.germFwd z) (0, 0) vc).2)‖ ≤
        (32 * Bz)⁻¹ * norm2 v := fun p => by
    let ψ : ℂ → ℂ := fun s => if p = 0 then (fderiv ℂ (SD.germFwd z) (s • uc) vc).1 else (fderiv ℂ (SD.germFwd z) (s • uc) vc).2
    have hderiv_bd : ∀ s ∈ closedBall (0 : ℂ) 1, ‖deriv ψ s‖ ≤ (32 * Bz)⁻¹ * norm2 v := fun s hs => by
      have hsub : closedBall s (32 * Bz ^ 2) ⊆ ball (0 : ℂ) R := fun w hw => by
        rw [mem_ball, dist_zero_right]; rw [mem_closedBall] at hw hs; rw [dist_zero_right] at hs
        have h1 : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by simpa using norm_add_le (w - s) s
        have h2 : ‖w - s‖ ≤ 32 * Bz ^ 2 := by simpa [dist_eq_norm] using hw
        dsimp only [R]; nlinarith
      have hc := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall (hdiff_coord p) (by positivity : 0 < 32 * Bz ^ 2)
        hsub (fun w hw => hbd_coord p w (hsub hw)) 1
      rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hc
      exact hc.trans_eq (by field_simp [hB_pos.ne'])
    have hmv := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => ((hdiff_coord p).differentiableAt (isOpen_ball.mem_nhds
        (by rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hs; dsimp only [R]; nlinarith))))
      hderiv_bd (mem_closedBall_self zero_le_one) (show (1 : ℂ) ∈ closedBall 0 1 by simp)
    simpa [ψ, Prod.zero_eq_mk] using hmv
  have hf0 := hder0_f v.1 v.2
  have hc1 : |(fderiv ℂ (SD.germFwd z) uc vc).1.re - (matApp ((F.sec k_s).returnDeriv z) v).1| ≤ (32 * Bz)⁻¹ * norm2 v := by
    rw [show (matApp ((F.sec k_s).returnDeriv z) v).1 = (fderiv ℂ (SD.germFwd z) (0, 0) vc).1.re by rw [hf0]; rfl,
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa using hdiff_le 0)
  have hc2 : |(fderiv ℂ (SD.germFwd z) uc vc).2.re - (matApp ((F.sec k_s).returnDeriv z) v).2| ≤ (32 * Bz)⁻¹ * norm2 v := by
    rw [show (matApp ((F.sec k_s).returnDeriv z) v).2 = (fderiv ℂ (SD.germFwd z) (0, 0) vc).2.re by rw [hf0]; rfl,
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa using hdiff_le 1)
  have hnn : 0 ≤ (32 * Bz)⁻¹ * norm2 v := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hsq : ((fderiv ℂ (SD.germFwd z) uc vc).1.re - (matApp ((F.sec k_s).returnDeriv z) v).1) ^ 2 +
      ((fderiv ℂ (SD.germFwd z) uc vc).2.re - (matApp ((F.sec k_s).returnDeriv z) v).2) ^ 2 ≤
      ((16 * Bz)⁻¹ * norm2 v) ^ 2 := by
    have h1 : (((fderiv ℂ (SD.germFwd z) uc) vc).1.re - (matApp ((F.sec k_s).returnDeriv z) v).1) ^ 2 ≤ ((32 * Bz)⁻¹ * norm2 v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have h2 : (((fderiv ℂ (SD.germFwd z) uc) vc).2.re - (matApp ((F.sec k_s).returnDeriv z) v).2) ^ 2 ≤ ((32 * Bz)⁻¹ * norm2 v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc2 2
    nlinarith [show ((16 * Bz)⁻¹ * norm2 v) ^ 2 = 4 * ((32 * Bz)⁻¹ * norm2 v) ^ 2 by ring, sq_nonneg ((32 * Bz)⁻¹ * norm2 v)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))

lemma germInvReal_eq_germInv {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) {w : ℝ × ℝ}
    (hw : norm2 w ≤ (1024 * ((F.sec k_s).stepBound z) ^ 4)⁻¹) :
    germInvReal SD z w = ((SD.germInv z ((w.1 : ℂ), (w.2 : ℂ))).1.re, (SD.germInv z ((w.1 : ℂ), (w.2 : ℂ))).2.re) := by
  obtain ⟨hB2, hdf, _, _, _, _, hinv_g, hreal_g, _, _, _⟩ := SD.germ_spec hz
  set Bz := (F.sec k_s).stepBound z
  have hB_pos : 0 < Bz := by linarith
  have hdet1 : ((F.sec k_s).returnDeriv z).det = 1 := (SD.good_germs z hz).2.2.2.2.1
  let r_loc : ℝ := (128 * Bz ^ 3)⁻¹
  have hr_pos : 0 < r_loc := by positivity
  have hr_lt_r2 : r_loc < (2 * Bz ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) (by nlinarith)
  have hr_lt_r : r_loc < Bz⁻¹ := hr_lt_r2.trans (inv_strictAnti₀ hB_pos (by nlinarith))
  have hAdj_norm : eucOpNorm (sl2Adj ((F.sec k_s).returnDeriv z)) ≤ 4 * Bz := by
    have hret : eucOpNorm ((F.sec k_s).returnDeriv z) ≤ 2 * Bz := returnDeriv_opNorm_le_two_stepBound SD hz
    linarith [eucOpNorm_sl2Adj_le_two (M := (F.sec k_s).returnDeriv z)]
  have hnorm_le_sq : ∀ q : ℝ × ℝ, norm2 q ≤ r_loc → q.1 ^ 2 + q.2 ^ 2 < (Bz⁻¹) ^ 2 := fun q hq => by
    have hlt := hq.trans_lt hr_lt_r
    have hnn : 0 ≤ norm2 q := Real.sqrt_nonneg _
    have h0 := Real.sq_sqrt (show 0 ≤ normSq2 q by unfold normSq2; positivity)
    have hsq' : norm2 q ^ 2 < (Bz⁻¹) ^ 2 := by nlinarith
    change normSq2 q < _; rwa [← h0]
  have hlip : ∀ u₁ u₂ : ℝ × ℝ, norm2 u₁ ≤ r_loc → norm2 u₂ ≤ r_loc →
      norm2 (germInvStep SD z w u₂ - germInvStep SD z w u₁) ≤ (1 / 2 : ℝ) * norm2 (u₂ - u₁) := fun u₁ u₂ hu₁ hu₂ => by
    let D := (F.sec k_s).returnDeriv z
    let φ : ℝ → ℝ × ℝ := fun s => germFwdReal SD z (u₁ + s • (u₂ - u₁)) - matApp D (u₁ + s • (u₂ - u₁))
    have hdiff_eq : germInvStep SD z w u₂ - germInvStep SD z w u₁ = -matApp (sl2Adj D) (φ 1 - φ 0) := by
      have hsub_lin : matApp (sl2Adj D) (matApp D (u₂ - u₁)) = u₂ - u₁ := by
        change sl2MatApp (sl2Adj D) (sl2MatApp D (u₂ - u₁)) = u₂ - u₁
        rw [← sl2MatApp_mul, sl2Adj_mul_eq_one hdet1]; ext <;> simp [sl2MatApp]
      have h1 := congrArg Prod.fst hsub_lin
      have h2 := congrArg Prod.snd hsub_lin
      have hp1 : u₁ + (1 : ℝ) • (u₂ - u₁) = u₂ := by ext <;> simp
      have hp0 : u₁ + (0 : ℝ) • (u₂ - u₁) = u₁ := by ext <;> simp
      dsimp only [germInvStep, φ]; rw [hp1, hp0]
      dsimp only [matApp, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
      · linear_combination -h1
      · linear_combination -h2
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, norm2 (u₁ + s • (u₂ - u₁)) ≤ r_loc := fun s hs => by
      rw [show u₁ + s • (u₂ - u₁) = (1 - s) • u₁ + s • u₂ by ext <;> (simp; ring)]
      refine (norm2_add_le_cm _ _).trans ?_
      rw [norm2_smul_cm, norm2_smul_cm, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      nlinarith [hs.1, hs.2]
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (((fderiv ℂ (SD.germFwd z) (((u₁ + s • (u₂ - u₁)).1 : ℂ), ((u₁ + s • (u₂ - u₁)).2 : ℂ))
            (((u₂ - u₁).1 : ℂ), ((u₂ - u₁).2 : ℂ))).1.re,
            (fderiv ℂ (SD.germFwd z) (((u₁ + s • (u₂ - u₁)).1 : ℂ), ((u₁ + s • (u₂ - u₁)).2 : ℂ))
            (((u₂ - u₁).1 : ℂ), ((u₂ - u₁).2 : ℂ))).2.re) - matApp D (u₂ - u₁)) s := fun s hs => by
      have hsq_lt := hnorm_le_sq _ (hseg s hs)
      have huc : (((u₁ + s • (u₂ - u₁)).1 : ℂ), ((u₁ + s • (u₂ - u₁)).2 : ℂ)) ∈ cBall Bz⁻¹ := by
        change ‖((u₁ + s • (u₂ - u₁)).1 : ℂ)‖ ^ 2 + ‖((u₁ + s • (u₂ - u₁)).2 : ℂ)‖ ^ 2 < _
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsq_lt
      have hda := (hdf.differentiableAt ((isOpen_cBall _).mem_nhds huc)).hasFDerivAt.restrictScalars ℝ
      have hline : HasDerivAt (fun t : ℝ => (((u₁ + t • (u₂ - u₁)).1 : ℂ), ((u₁ + t • (u₂ - u₁)).2 : ℂ)))
          (((u₂ - u₁).1 : ℂ), ((u₂ - u₁).2 : ℂ)) s := hasDerivAt_realLine_c u₁ (u₂ - u₁) s
      have hcompC : HasDerivAt (fun t : ℝ => SD.germFwd z (((u₁ + t • (u₂ - u₁)).1 : ℂ), ((u₁ + t • (u₂ - u₁)).2 : ℂ)))
          (fderiv ℂ (SD.germFwd z) (((u₁ + s • (u₂ - u₁)).1 : ℂ), ((u₁ + s • (u₂ - u₁)).2 : ℂ))
            (((u₂ - u₁).1 : ℂ), ((u₂ - u₁).2 : ℂ))) s :=
        (hda.comp_hasDerivAt s hline).congr_deriv rfl
      have hcompR : HasDerivAt (fun t : ℝ =>
          ((SD.germFwd z (((u₁ + t • (u₂ - u₁)).1 : ℂ), ((u₁ + t • (u₂ - u₁)).2 : ℂ))).1.re,
           (SD.germFwd z (((u₁ + t • (u₂ - u₁)).1 : ℂ), ((u₁ + t • (u₂ - u₁)).2 : ℂ))).2.re))
          (((fderiv ℂ (SD.germFwd z) (((u₁ + s • (u₂ - u₁)).1 : ℂ), ((u₁ + s • (u₂ - u₁)).2 : ℂ))
            (((u₂ - u₁).1 : ℂ), ((u₂ - u₁).2 : ℂ))).1.re,
            (fderiv ℂ (SD.germFwd z) (((u₁ + s • (u₂ - u₁)).1 : ℂ), ((u₁ + s • (u₂ - u₁)).2 : ℂ))
            (((u₂ - u₁).1 : ℂ), ((u₂ - u₁).2 : ℂ))).2.re)) s :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hcompC)).prodMk
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hcompC))
      have hlin_d : HasDerivAt (fun t : ℝ => matApp D (u₁ + t • (u₂ - u₁))) (matApp D (u₂ - u₁)) s := by
        have hrow : ∀ a : Fin 2, HasDerivAt
            (fun t : ℝ => D a 0 * (u₁.1 + t * (u₂.1 - u₁.1)) + D a 1 * (u₁.2 + t * (u₂.2 - u₁.2)))
            (D a 0 * (u₂.1 - u₁.1) + D a 1 * (u₂.2 - u₁.2)) s := fun a =>
          (((((hasDerivAt_id s).mul_const (u₂.1 - u₁.1)).const_add u₁.1).const_mul (D a 0)).add
            ((((hasDerivAt_id s).mul_const (u₂.2 - u₁.2)).const_add u₁.2).const_mul (D a 1))).congr_deriv (by ring)
        exact (hrow 0).prodMk (hrow 1)
      have hopen : IsOpen { t : ℝ | (u₁ + t • (u₂ - u₁)).1 ^ 2 + (u₁ + t • (u₂ - u₁)).2 ^ 2 < (Bz⁻¹) ^ 2 } :=
        isOpen_lt (((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
          ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)) continuous_const
      refine (hcompR.sub hlin_d).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hsq_lt] with t ht
      dsimp only [φ, Pi.sub_apply]; rw [germFwdReal_eq_germFwd SD hz ht]
    have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv φ s‖ ≤ (16 * Bz)⁻¹ * norm2 (u₂ - u₁) := fun s hs => by
      rw [(hφ_deriv s hs).deriv]
      have hmax : ∀ q : ℝ × ℝ, ‖q‖ ≤ norm2 q := fun q => by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le ((Real.sqrt_sq_eq_abs q.1).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2))))
          ((Real.sqrt_sq_eq_abs q.2).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1))))
      exact (hmax _).trans (germFwd_fderiv_sub_zero_bound SD hz (hseg s hs) (u₂ - u₁))
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hφ_deriv s hs).differentiableAt) hφ_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [sub_zero, norm_one, mul_one] at hmv
    have hfac_nn : 0 ≤ (16 * Bz)⁻¹ * norm2 (u₂ - u₁) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hφ_n2 : norm2 (φ 1 - φ 0) ≤ Real.sqrt 2 * ((16 * Bz)⁻¹ * norm2 (u₂ - u₁)) := by
      have hsq : normSq2 (φ 1 - φ 0) ≤ 2 * ((16 * Bz)⁻¹ * norm2 (u₂ - u₁)) ^ 2 := by
        unfold normSq2
        have s1 : (φ 1 - φ 0).1 ^ 2 ≤ ((16 * Bz)⁻¹ * norm2 (u₂ - u₁)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans hmv) 2
        have s2 : (φ 1 - φ 0).2 ^ 2 ≤ ((16 * Bz)⁻¹ * norm2 (u₂ - u₁)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans hmv) 2
        linarith
      calc norm2 (φ 1 - φ 0) ≤ Real.sqrt (2 * ((16 * Bz)⁻¹ * norm2 (u₂ - u₁)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * ((16 * Bz)⁻¹ * norm2 (u₂ - u₁)) := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hfac_nn]
    rw [hdiff_eq, show norm2 (-matApp (sl2Adj D) (φ 1 - φ 0)) = norm2 (matApp (sl2Adj D) (φ 1 - φ 0)) by
      unfold norm2 normSq2; simp]
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    calc norm2 (matApp (sl2Adj D) (φ 1 - φ 0))
        ≤ eucOpNorm (sl2Adj D) * norm2 (φ 1 - φ 0) := norm2_matApp_le_eucOpNorm _ _
      _ ≤ (4 * Bz) * (Real.sqrt 2 * ((16 * Bz)⁻¹ * norm2 (u₂ - u₁))) :=
          mul_le_mul hAdj_norm hφ_n2 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (4 * Bz) * (2 * ((16 * Bz)⁻¹ * norm2 (u₂ - u₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 hfac_nn) (by positivity)
      _ = (1 / 2 : ℝ) * norm2 (u₂ - u₁) := by field_simp [hB_pos.ne']; ring
  have hw_cN : cNorm ((w.1 : ℂ), (w.2 : ℂ)) = norm2 w := by unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]
  have hw_r2 : ((w.1 : ℂ), (w.2 : ℂ)) ∈ cBall (2 * Bz ^ 2)⁻¹ := by
    rw [mem_cBall_iff (by positivity), hw_cN]
    exact hw.trans_lt (inv_strictAnti₀ (by positivity) (by nlinarith [sq_nonneg Bz, show 4 ≤ Bz ^ 2 by nlinarith]))
  have hw_r : ((w.1 : ℂ), (w.2 : ℂ)) ∈ cBall Bz⁻¹ :=
    cBall_mono (by positivity) (inv_anti₀ hB_pos (by nlinarith)) hw_r2
  have him_inv := hreal_g w.1 w.2 hw_r
  let u_star : ℝ × ℝ := ((SD.germInv z ((w.1 : ℂ), (w.2 : ℂ))).1.re, (SD.germInv z ((w.1 : ℂ), (w.2 : ℂ))).2.re)
  have hu_star_c : ((u_star.1 : ℂ), (u_star.2 : ℂ)) = SD.germInv z ((w.1 : ℂ), (w.2 : ℂ)) := by
    ext <;> simp [u_star, Complex.ext_iff, him_inv.2.2.1, him_inv.2.2.2]
  have hu_star_norm : norm2 u_star ≤ r_loc := by
    rw [show norm2 u_star = cNorm (SD.germInv z ((w.1 : ℂ), (w.2 : ℂ))) by
      rw [← hu_star_c]; unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]]
    calc cNorm (SD.germInv z ((w.1 : ℂ), (w.2 : ℂ)))
        ≤ 2 * Bz * cNorm ((w.1 : ℂ), (w.2 : ℂ)) := ((SD.cNorm_germ_le hz).2 _ hw_r).2
      _ = 2 * Bz * norm2 w := by rw [hw_cN]
      _ ≤ 2 * Bz * (1024 * Bz ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ r_loc := by dsimp only [r_loc]; field_simp [hB_pos.ne']; nlinarith
  have hu_star_fix : germInvStep SD z w u_star = u_star := by
    have hfwd_eq : germFwdReal SD z u_star = w := by
      rw [germFwdReal_eq_germFwd SD hz (hnorm_le_sq _ hu_star_norm), hu_star_c, (hinv_g _ hw_r2).2.2.2]
      ext <;> simp
    dsimp only [germInvStep]; rw [hfwd_eq, sub_self]; simp [matApp]
  have hstep_stay : ∀ u : ℝ × ℝ, norm2 u ≤ r_loc → norm2 (germInvStep SD z w u) ≤ r_loc := fun u hu => by
    have h0 : norm2 (germInvStep SD z w (0, 0)) ≤ r_loc / 2 := by
      have hg0 : germFwdReal SD z (0, 0) = (0, 0) := by dsimp only [germFwdReal]; ext <;> simp
      dsimp only [germInvStep]; rw [hg0,
        show ((0, 0) : ℝ × ℝ) - matApp (sl2Adj ((F.sec k_s).returnDeriv z)) ((0, 0) - w) =
            matApp (sl2Adj ((F.sec k_s).returnDeriv z)) w by ext <;> (simp [matApp]; ring)]
      calc norm2 (matApp (sl2Adj ((F.sec k_s).returnDeriv z)) w)
          ≤ eucOpNorm (sl2Adj ((F.sec k_s).returnDeriv z)) * norm2 w := norm2_matApp_le_eucOpNorm _ _
        _ ≤ (4 * Bz) * (1024 * Bz ^ 4)⁻¹ := mul_le_mul hAdj_norm hw (Real.sqrt_nonneg _) (by positivity)
        _ = r_loc / 2 := by dsimp only [r_loc]; field_simp [hB_pos.ne']; ring
    rw [show germInvStep SD z w u = germInvStep SD z w (0, 0) + (germInvStep SD z w u - germInvStep SD z w (0, 0)) by abel]
    refine (norm2_add_le_cm _ _).trans ?_
    have hlip0 := hlip (0, 0) u (by simp [norm2, normSq2, hr_pos.le]) hu
    rw [show u - (0, 0) = u by ext <;> simp] at hlip0; linarith
  have hit_inv : ∀ N : ℕ, norm2 ((germInvStep SD z w)^[N] (0, 0)) ≤ r_loc ∧
      norm2 ((germInvStep SD z w)^[N] (0, 0) - u_star) ≤ (1 / 2 : ℝ) ^ N * r_loc := fun N => by
    induction N with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨by simp [norm2, normSq2, hr_pos.le], by simpa [norm2, normSq2] using hu_star_norm⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hstep_stay _ ih.1, ?_⟩
      conv_lhs => rw [← hu_star_fix]
      rw [pow_succ', mul_assoc]
      exact (hlip u_star ((germInvStep SD z w)^[r] (0, 0)) hu_star_norm ih.1).trans
        (mul_le_mul_of_nonneg_left ih.2 (by norm_num))
  refine cauchyLim2_eq_of_tendsto ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * r_loc) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const r_loc
  filter_upwards [hlim0.eventually (Iio_mem_nhds hε)] with N hN
  let d := (germInvStep SD z w)^[N] (0, 0) - u_star
  have hdist : dist ((germInvStep SD z w)^[N] (0, 0)) u_star ≤ norm2 d := by
    change max |d.1| |d.2| ≤ Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
    exact max_le ((Real.sqrt_sq_eq_abs d.1).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d.2))))
      ((Real.sqrt_sq_eq_abs d.2).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg d.1))))
  exact hdist.trans_lt ((hit_inv N).2.trans_lt hN)

end

end SmallParameterStandardMap.TwoPeak.R18
